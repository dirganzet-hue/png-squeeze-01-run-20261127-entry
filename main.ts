// png-squeeze: lossless PNG recompressor for 1280x720 RGBA screenshots.
// Strategy: decode, reduce colour type (palette <=256 colours, grey, tRNS key),
// per-row filter search (fixed / min-sum / fewest-pairs), screen candidates
// with zlib level 6, then write the winner with the best of several zlib
// level-9 streams. Deterministic: fixed work only, no clock, no randomness.
//
// Entry: node /bot/main.ts ; reads /input/<id>/image.png (or
// MAKEFUN_INPUT_DIR), writes /output/<id>/image.png (or MAKEFUN_OUTPUT_DIR).
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { readFileSync, writeFileSync, mkdirSync, readdirSync, rmSync, existsSync } from 'node:fs';
import { join } from 'node:path';

// ---------- CRC-32 ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------- PNG write ----------
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function chunk(type, data, out, at) {
  const v = new DataView(out.buffer, out.byteOffset);
  v.setUint32(at, data.length);
  out[at + 4] = type.charCodeAt(0); out[at + 5] = type.charCodeAt(1);
  out[at + 6] = type.charCodeAt(2); out[at + 7] = type.charCodeAt(3);
  out.set(data, at + 8);
  v.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}
function writePng(width, height, colourType, plte, trns, idat) {
  let size = SIG.length + 12 + 13 + 12 + idat.length + 12;
  if (plte) size += 12 + plte.length;
  if (trns) size += 12 + trns.length;
  const out = new Uint8Array(size);
  out.set(SIG, 0);
  let at = SIG.length;
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, width); v.setUint32(4, height);
  ihdr[8] = 8; ihdr[9] = colourType;
  at = chunk('IHDR', ihdr, out, at);
  if (plte) at = chunk('PLTE', plte, out, at);
  if (trns) at = chunk('tRNS', trns, out, at);
  at = chunk('IDAT', idat, out, at);
  at = chunk('IEND', new Uint8Array(0), out, at);
  return out;
}

// ---------- PNG decode (bit depth 8, non-interlaced) ----------
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}
function decodePng(bytes) {
  // verify signature
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIG[i]) throw new Error('bad PNG signature');
  let at = 8;
  let width = 0, height = 0, colourType = 6;
  let plte = null, trns = null;
  const idatParts = [];
  while (at < bytes.length) {
    const len = (bytes[at] << 24) | (bytes[at + 1] << 16) | (bytes[at + 2] << 8) | bytes[at + 3];
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
      colourType = data[9];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idatParts.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const ch = CHANNELS[colourType];
  let total = 0;
  for (const p of idatParts) total += p.length;
  const idat = new Uint8Array(total);
  let off = 0;
  for (const p of idatParts) { idat.set(p, off); off += p.length; }
  const raw = inflateSync(idat);
  const stride = width * ch;
  const samples = new Uint8Array(width * height * ch);
  let rp = 0;
  for (let y = 0; y < height; y++) {
    const f = raw[rp++];
    const row = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    for (let x = 0; x < stride; x++) {
      const cur = raw[rp++];
      const a = x >= ch ? row[x - ch] : 0;
      const b = prev ? prev[x] : 0;
      const c = prev && x >= ch ? prev[x - ch] : 0;
      let val;
      if (f === 0) val = cur;
      else if (f === 1) val = cur + a;
      else if (f === 2) val = cur + b;
      else if (f === 3) val = cur + ((a + b) >> 1);
      else val = cur + paeth(a, b, c);
      row[x] = val & 0xff;
    }
  }
  // expand to RGBA
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) return { rgba: samples, width, height };
  for (let i = 0, s = 0, d = 0; i < n; i++, s += ch, d += 4) {
    if (colourType === 0) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = trns && g === trns[1] ? 0 : 255;
    } else if (colourType === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = trns && samples[s] === trns[1] && samples[s + 1] === trns[3] && samples[s + 2] === trns[5] ? 0 : 255;
    } else if (colourType === 3) {
      const idx = samples[s] * 3;
      rgba[d] = plte[idx]; rgba[d + 1] = plte[idx + 1]; rgba[d + 2] = plte[idx + 2];
      rgba[d + 3] = trns && samples[s] < trns.length ? trns[samples[s]] : 255;
    } else if (colourType === 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
    }
  }
  return { rgba, width, height };
}

// ---------- filters ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = prev && x >= bpp ? prev[x - bpp] : 0;
    let p;
    if (type === 1) p = a;
    else if (type === 2) p = b;
    else if (type === 3) p = (a + b) >> 1;
    else p = paeth(a, b, c);
    out[x] = (cur[x] - p) & 0xff;
  }
}
function signedAbsSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------- analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({ r: (key >>> 24) & 0xff, g: (key >>> 16) & 0xff, b: (key >>> 8) & 0xff, a: key & 0xff, count, key });
    }
  }
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
// Ordinal (0..C-1) of each pixel's colour, in `colours` array order.
function ordinalMap(rgba, colours) {
  const index = new Map(colours.map((c, i) => [c.key, i]));
  const n = rgba.length >>> 2;
  const ord = new Uint16Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    ord[i] = index.get(key);
  }
  return ord;
}
// Greedy palette order: start from the most frequent colour, then repeatedly
// place the unplaced colour most often adjacent (horizontally x2, vertically)
// to already-placed colours, so neighbouring pixels get numerically close
// indices and the Sub filter yields small bytes.
function adjacentOrder(rgba, colours, width) {
  const C = colours.length;
  const ord = ordinalMap(rgba, colours);
  const height = (rgba.length >>> 2) / width;
  const adj = new Float64Array(C * C);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const i = y * width + x;
      if (x + 1 < width) { const a = ord[i], b = ord[i + 1]; if (a !== b) { adj[a * C + b] += 2; adj[b * C + a] += 2; } }
      if (y + 1 < height) { const a = ord[i], b = ord[i + width]; if (a !== b) { adj[a * C + b] += 1; adj[b * C + a] += 1; } }
    }
  }
  const placed = new Uint8Array(C);
  const score = new Float64Array(C);
  const order = [];
  let first = 0;
  for (let i = 1; i < C; i++) if (colours[i].count > colours[first].count) first = i;
  placed[first] = 1; order.push(first);
  for (let c = 0; c < C; c++) if (c !== first) score[c] = adj[c * C + first] + adj[first * C + c];
  for (let step = 1; step < C; step++) {
    let bestC = -1, bestS = -1;
    for (let c = 0; c < C; c++) {
      if (placed[c]) continue;
      if (score[c] > bestS || (score[c] === bestS && (colours[c].count > colours[bestC].count || (colours[c].count === colours[bestC].count && colours[c].key < colours[bestC].key)))) { bestS = score[c]; bestC = c; }
    }
    placed[bestC] = 1; order.push(bestC);
    for (let c = 0; c < C; c++) if (!placed[c]) score[c] += adj[c * C + bestC] + adj[bestC * C + c];
  }
  return order;
}
function paletteForm(rgba, colours, order, width) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  let entries;
  if (order === 'adjacent') {
    const ord = adjacentOrder(rgba, colours, width);
    const rank = new Map(ord.map((c, i) => [colours[c], i]));
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      return rank.get(x) - rank.get(y);
    });
  } else if (order === 'firstseen') {
    const ord = ordinalMap(rgba, colours);
    const first = new Int32Array(colours.length).fill(-1);
    for (let i = 0; i < ord.length; i++) if (first[ord[i]] === -1) first[ord[i]] = i;
    const rank = new Map(colours.map((c, i) => [c, first[i]]));
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      return rank.get(x) - rank.get(y);
    });
  } else {
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
      return y.count - x.count || x.key - y.key;
    });
  }
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(key);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}
function formsOf(rgba, width) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    forms.push(paletteForm(rgba, colours, 'count', width));
    forms.push(paletteForm(rgba, colours, 'luminance', width));
    forms.push(paletteForm(rgba, colours, 'adjacent', width));
    forms.push(paletteForm(rgba, colours, 'firstseen', width));
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------- filtered data for one form + choice ----------
// choice: number 0..4 = fixed filter, 'minsum' / 'pairs' = per-row heuristic.
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = [];
  for (let t = 0; t < 5; t++) trials.push(new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t]);
      let cost;
      if (choice === 'minsum') cost = signedAbsSum(trials[t]);
      else {
        // fewest distinct adjacent byte pairs
        let n = 0;
        stamp++;
        const row = trials[t];
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
        }
        cost = n;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trials[type], at + 1);
  }
  return raw;
}

const SCREEN = { level: 6, memLevel: 8 };
function chunkOverhead(form) {
  return (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
}
// Per-row brute force: for each row, try all 5 filters and keep the one whose
// zlib level-4 stream (with the previous 32 KiB of filtered data as
// dictionary) is smallest. Expensive but the best filter choice known.
function bruteFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trials.push(row);
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t].subarray(1));
      const opts = before.length === 0
        ? { level: 4, memLevel: 9 }
        : { level: 4, memLevel: 9, dictionary: before };
      const len = deflateSync(trials[t], opts).length;
      if (len < best) { best = len; type = t; }
    }
    raw.set(trials[type], at);
  }
  return raw;
}

// ---------- optimal-parsing deflate (zopfli-style, written from the DEFLATE spec) ----------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// length code (257..285) and extra value for a match length 3..258
const LEN_CODE = new Uint8Array(259);
const LEN_EVAL = new Uint16Array(259);
for (let len = 3; len <= 258; len++) {
  let c = 28;
  while (c > 0 && LEN_BASE[c] > len) c--;
  LEN_CODE[len] = c;
  LEN_EVAL[len] = len - LEN_BASE[c];
}
// dist code (0..29) and extra value for a distance 1..32768
const DIST_CODE = new Uint8Array(32769);
const DIST_EVAL = new Uint16Array(32769);
for (let d = 1; d <= 32768; d++) {
  let c = 29;
  while (c > 0 && DIST_BASE[c] > d) c--;
  DIST_CODE[d] = c;
  DIST_EVAL[d] = d - DIST_BASE[c];
}
// fixed Huffman lengths
const FIXED_LIT = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST = new Uint8Array(30).fill(5);

// ---- length-limited Huffman lengths from frequencies (zlib gen_bitlen) ----
// Builds an unlimited Huffman tree (binary heap), caps depths at maxLen
// counting overflow, then redistributes bl_count exactly as zlib does so the
// Kraft sum holds; finally the most frequent symbols get the shortest lengths.
function huffmanLengths(freq, maxLen) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  let used = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) used++;
  if (used === 0) return lens;
  if (used === 1) {
    for (let i = 0; i < n; i++) if (freq[i] > 0) { lens[i] = 1; break; }
    return lens;
  }
  // Nodes: parallel arrays. Leaves 0..used-1 hold symbols; internal nodes follow.
  const nodeFreq = [];
  const nodeSym = [];
  const nodeLeft = [];
  const nodeRight = [];
  const heap = []; // binary heap of node indices, smallest freq on top
  const less = (a, b) => nodeFreq[a] - nodeFreq[b] || a - b;
  const heapPush = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (less(heap[i], heap[p]) >= 0) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && less(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
        i = m;
      }
    }
    return top;
  };
  for (let i = 0; i < n; i++) if (freq[i] > 0) {
    nodeFreq.push(freq[i]); nodeSym.push(i); nodeLeft.push(-1); nodeRight.push(-1);
    heapPush(nodeFreq.length - 1);
  }
  while (heap.length > 1) {
    const a = heapPop(), b = heapPop();
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]); nodeSym.push(-1);
    nodeLeft.push(a); nodeRight.push(b);
    heapPush(nodeFreq.length - 1);
  }
  const root = heap[0];
  // Depths by stack traversal; cap at maxLen, counting overflow (zlib).
  const depth = new Int32Array(nodeFreq.length);
  const stack = [root];
  depth[root] = 0;
  let overflow = 0;
  const blCount = new Int32Array(maxLen + 1);
  while (stack.length) {
    const nd = stack.pop();
    const d = depth[nd];
    const l = nodeLeft[nd], r = nodeRight[nd];
    if (l < 0) {
      let bits = d;
      if (bits > maxLen) { bits = maxLen; overflow++; }
      lens[nodeSym[nd]] = bits;
      blCount[bits]++;
    } else {
      depth[l] = d + 1; depth[r] = d + 1;
      stack.push(l, r);
    }
  }
  if (overflow === 0) return lens;
  // Exact Kraft repair: capping leaves the code oversubscribed by `excess`
  // units of 2^-maxLen. Each combined move below (one leaf from level `bits`
  // down one, two leaves up to bits+1, one leaf off maxLen) preserves the
  // symbol count and reduces the Kraft sum by exactly one unit.
  let excess = 0;
  for (let l = 1; l <= maxLen; l++) excess += blCount[l] * (1 << (maxLen - l));
  excess -= 1 << maxLen;
  while (excess > 0) {
    let bits = maxLen - 1;
    while (bits > 0 && blCount[bits] === 0) bits--;
    if (bits === 0 || blCount[maxLen] === 0) break; // unreachable for a capped Huffman tree
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    excess -= 1;
  }
  // Assign lengths: most frequent symbols get shortest lengths.
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => freq[b] - freq[a] || a - b);
  lens.fill(0);
  let p = 0;
  for (let len = 1; len <= maxLen; len++) {
    for (let k = 0; k < blCount[len]; k++) lens[order[p++]] = len;
  }
  return lens;
}

// Canonical codes from lengths: returns {codes, lens} with codes as bit-reversed values ready to write LSB-first.
function canonicalCodes(lens) {
  const n = lens.length;
  const maxLen = Math.max(0, ...lens);
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lens[i] > 0) blCount[lens[i]]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const len = lens[i];
    if (len === 0) continue;
    // reverse bits of nextCode[len] over len bits (DEFLATE writes Huffman codes MSB-first within the code, i.e. bit-reversed vs numeric)
    let c = nextCode[len]++;
    let r = 0;
    for (let k = 0; k < len; k++) { r = (r << 1) | (c & 1); c >>>= 1; }
    codes[i] = r;
  }
  return codes;
}

// ---- bit writer ----
class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(Math.max(64, cap)); this.pos = 0; this.acc = 0; this.nbits = 0; }
  ensure(extra) {
    if (this.pos + extra + 8 >= this.buf.length) {
      const nb = new Uint8Array(this.buf.length * 2 + extra + 64);
      nb.set(this.buf.subarray(0, this.pos)); this.buf = nb;
    }
  }
  write(bits, len) {
    this.ensure(4);
    this.acc |= (bits << this.nbits) >>> 0;
    this.nbits += len;
    while (this.nbits >= 8) { this.buf[this.pos++] = this.acc & 0xff; this.acc >>>= 8; this.nbits -= 8; }
  }
  align() { if (this.nbits > 0) { this.buf[this.pos++] = this.acc & 0xff; this.acc = 0; this.nbits = 0; } }
  bytes() { return this.buf.subarray(0, this.pos); }
}

// ---- match finding over the whole stream (hash chains, 32 KiB window) ----
// Returns {bestLen, bestDist} indexed by absolute position. Matches may cross
// DEFLATE block boundaries (the window, not the block, limits distance).
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
function findMatches(data) {
  const len = data.length;
  const bestLen = new Uint16Array(len);
  const bestDist = new Uint16Array(len);
  // Second match: the longest match within a short distance (cheap dist code),
  // which often beats a slightly longer far match in bit cost.
  const nearLen = new Uint16Array(len);
  const nearDist = new Uint16Array(len);
  // Two 3-byte hash chains over the same hash:
  //  P = every position (walk capped at 128, finds recent matches fast).
  //  S = run starts / run tails / 1024-samples only (short chains; walked
  //      fully when P found nothing good, finds deep run-start candidates
  //      such as a longer run of the same byte far away).
  const headP = new Int32Array(HASH_SIZE).fill(-1);
  const prevP = new Int32Array(len).fill(-1);
  const headS = new Int32Array(HASH_SIZE).fill(-1);
  const prevS = new Int32Array(len).fill(-1);
  const runStart = new Int32Array(len);
  runStart[0] = 0;
  for (let i = 1; i < len; i++) runStart[i] = data[i] === data[i - 1] ? runStart[i - 1] : i;
  const matchLenAt = (pos, cand, maxLen) => {
    let l = 0;
    while (l < maxLen && data[pos + l] === data[cand + l]) l++;
    return l;
  };
  // Walk one chain, updating bl/bd/nl/nd in place via the state object.
  const walk = (st, cand0, prevArr, cap) => {
    let cand = cand0;
    let steps = 0;
    while (cand >= 0 && steps++ < cap) {
      const dist = st.pos - cand;
      if (dist > 32768) break;
      if (st.bl >= st.maxLen) break;
      if (data[st.pos + st.bl] !== data[cand + st.bl]) {
        if (dist <= 1024 && st.nl < st.bl && data[st.pos + st.nl] === data[cand + st.nl]) {
          const l = matchLenAt(st.pos, cand, st.maxLen);
          if (l > st.nl) { st.nl = l; st.nd = dist; }
        }
        cand = prevArr[cand];
        continue;
      }
      const l = matchLenAt(st.pos, cand, st.maxLen);
      if (l >= 3) {
        if (l > st.bl) { st.bl = l; st.bd = dist; }
        if (dist <= 1024 && l > st.nl) { st.nl = l; st.nd = dist; }
      }
      cand = prevArr[cand];
    }
  };
  for (let pos = 0; pos + 2 < len; pos++) {
    const h = ((data[pos] << 10) ^ (data[pos + 1] << 5) ^ data[pos + 2]) & HASH_MASK;
    const maxLen = Math.min(258, len - pos);
    const st = { pos, maxLen, bl: 0, bd: 0, nl: 0, nd: 0 };
    // Inherit the previous position's match shifted by one.
    if (pos > 0) {
      const pl = bestLen[pos - 1], pd = bestDist[pos - 1];
      if (pl > 1) { st.bl = pl - 1; st.bd = pd; }
      const ql = nearLen[pos - 1], qd = nearDist[pos - 1];
      if (ql > 1 && ql - 1 > st.nl) { st.nl = ql - 1; st.nd = qd; }
      if (pl > 1 && pd <= 1024 && pl - 1 > st.nl) { st.nl = pl - 1; st.nd = pd; }
    }
    walk(st, headP[h], prevP, 32);
    if (st.bl < 16) walk(st, headS[h], prevS, 128);
    if (st.bl >= 3) { bestLen[pos] = st.bl; bestDist[pos] = st.bd; }
    if (st.nl >= 3 && st.nd !== st.bd) { nearLen[pos] = st.nl; nearDist[pos] = st.nd; }
    prevP[pos] = headP[h];
    headP[h] = pos;
    const rs = runStart[pos];
    if (rs === pos || data[pos + 2] !== data[pos] || ((pos - rs) % 1024 === 0)) {
      prevS[pos] = headS[h];
      headS[h] = pos;
    }
  }
  return { bestLen, bestDist, nearLen, nearDist };
}

function dpParse2(data, start, end, bestLen, bestDist, nearLen, nearDist, litCost, lenCost, distCost) {
  const len = end - start;
  const cost = new Float64Array(len + 1);
  for (let i = 1; i <= len; i++) cost[i] = Infinity;
  const preLen = new Uint16Array(len + 1); // length of step that reaches i (1 = literal)
  const preDist = new Uint16Array(len + 1);
  const bounds = [];
  for (let c = 0; c < 29; c++) bounds.push(Math.min(LEN_BASE[c] + (LEN_EXTRA[c] ? (1 << LEN_EXTRA[c]) - 1 : 0), 258));
  const tryMatch = (i, ci, bl, bd) => {
    const dc = distCost[DIST_CODE[bd]];
    // Candidate lengths: every length up to bl when bl is small (landing
    // position matters: a shorter length in the same length-code can land on
    // a much better match), else only the code-boundary maxima and bl itself
    // (long runs are position-insensitive).
    if (bl <= 64) {
      for (let L = 3; L <= bl; L++) {
        if (i + L > len) break;
        const mc = ci + lenCost[LEN_CODE[L]] + dc;
        if (mc < cost[i + L]) { cost[i + L] = mc; preLen[i + L] = L; preDist[i + L] = bd; }
      }
      return;
    }
    const cands = [3];
    for (const b of bounds) if (b > 3 && b <= bl) cands.push(b);
    if (bl !== 3 && cands[cands.length - 1] !== bl) cands.push(bl);
    let prevL = 0;
    for (const L of cands) {
      if (L <= prevL || i + L > len) continue;
      prevL = L;
      const mc = ci + lenCost[LEN_CODE[L]] + dc;
      if (mc < cost[i + L]) { cost[i + L] = mc; preLen[i + L] = L; preDist[i + L] = bd; }
    }
  };
  for (let i = 0; i < len; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    const lc = ci + litCost[data[start + i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; preLen[i + 1] = 1; preDist[i + 1] = 0; }
    const bl = bestLen[start + i];
    if (bl >= 3) tryMatch(i, ci, bl, bestDist[start + i]);
    const nl = nearLen ? nearLen[start + i] : 0;
    if (nl >= 3) tryMatch(i, ci, nl, nearDist[start + i]);
  }
  // backtrack into typed sequence arrays, filled from the end.
  // lens[k]: literal byte 0..255, or match length 3..258; dists[k]: 0 or distance.
  const seqLens = new Uint16Array(len);
  const seqDists = new Uint16Array(len);
  let w = len;
  let i = len;
  while (i > 0) {
    const L = preLen[i];
    w--;
    if (L === 1) { seqLens[w] = data[start + i - 1]; seqDists[w] = 0; i -= 1; }
    else { seqLens[w] = L; seqDists[w] = preDist[i]; i -= L; }
  }
  return { cost: cost[len], lens: seqLens, dists: seqDists, from: w };
}

// Greedy-lazy parse using precomputed matches.
function lazyParse(data, start, end, bestLen, bestDist, litCost, lenCost, distCost) {
  const len = end - start;
  const seqs = [];
  let i = 0;
  while (i < len) {
    const bl = Math.min(bestLen[start + i], len - i);
    if (bl >= 3) {
      // lazy: is the match at i+1 better?
      let take = true;
      if (i + 1 < len) {
        const bl1 = Math.min(bestLen[start + i + 1], len - i - 1);
        if (bl1 > bl) {
          // compare costs: literal + match(i+1) vs match(i)
          const cMatch = lenCost[LEN_CODE[bl]] + distCost[DIST_CODE[bestDist[start + i]]];
          const cLazy = litCost[data[start + i]] + lenCost[LEN_CODE[bl1]] + distCost[DIST_CODE[bestDist[start + i + 1]]];
          if (cLazy < cMatch) take = false;
        }
      }
      if (take) { seqs.push([bl, bestDist[start + i]]); i += bl; continue; }
    }
    seqs.push([data[start + i], 0]);
    i += 1;
  }
  return seqs;
}

function seqFreqs(lens, dists, from, to) {
  const lf = new Uint32Array(288);
  const df = new Uint32Array(30);
  for (let i = from; i < to; i++) {
    const a = lens[i], d = dists[i];
    if (d === 0) lf[a]++;
    else { lf[257 + LEN_CODE[a]]++; df[DIST_CODE[d]]++; }
  }
  lf[256] = 1; // end of block
  return { lf, df };
}
// Data bits of a sequence range under given code lengths (no header).
function segmentDataBits(lens, dists, from, to, litLens, distLens) {
  let bits = 0;
  for (let i = from; i < to; i++) {
    const a = lens[i], d = dists[i];
    if (d === 0) bits += litLens[a];
    else bits += litLens[257 + LEN_CODE[a]] + LEN_EXTRA[LEN_CODE[a]] + distLens[DIST_CODE[d]] + DIST_EXTRA[DIST_CODE[d]];
  }
  return bits + litLens[256];
}
function segmentFixedBits(lens, dists, from, to) {
  let bits = 0;
  for (let i = from; i < to; i++) {
    const a = lens[i], d = dists[i];
    if (d === 0) bits += FIXED_LIT[a];
    else bits += FIXED_LIT[257 + LEN_CODE[a]] + LEN_EXTRA[LEN_CODE[a]] + FIXED_DIST[DIST_CODE[d]] + DIST_EXTRA[DIST_CODE[d]];
  }
  return bits + FIXED_LIT[256];
}

function costsFromLens(litLens, distLens) {
  const litCost = new Float64Array(288);
  const lenCost = new Float64Array(29);
  const distCost = new Float64Array(30);
  for (let i = 0; i < 288; i++) litCost[i] = litLens[i] || 12;
  for (let c = 0; c < 29; c++) lenCost[c] = (litLens[257 + c] || 12) + LEN_EXTRA[c];
  for (let c = 0; c < 30; c++) distCost[c] = (distLens[c] || 12) + DIST_EXTRA[c];
  return { litCost, lenCost, distCost };
}

// Dynamic-header bits and RLE of code lengths; returns everything emit needs.
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function dynamicHeader(litLens, distLens) {
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLens[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLens[i] > 0) { hdist = i + 1; break; }
  const allLens = new Uint8Array(hlit + hdist);
  allLens.set(litLens.subarray(0, hlit), 0);
  allLens.set(distLens.subarray(0, hdist), hlit);
  const clSyms = []; // [sym, extraBits, extraVal]
  let i = 0;
  while (i < allLens.length) {
    const v = allLens[i];
    if (v === 0) {
      let run = 0;
      while (i + run < allLens.length && allLens[i + run] === 0) run++;
      i += run;
      while (run >= 11) { const take = Math.min(run, 138); clSyms.push([18, 7, take - 11]); run -= take; }
      if (run >= 3) { clSyms.push([17, 3, run - 3]); run = 0; }
      while (run > 0) { clSyms.push([0, 0, 0]); run--; }
    } else {
      clSyms.push([v, 0, 0]);
      i++;
      let run = 0;
      while (i + run < allLens.length && allLens[i + run] === v) run++;
      i += run;
      while (run >= 3) { const take = Math.min(run, 6); clSyms.push([16, 2, take - 3]); run -= take; }
      while (run > 0) { clSyms.push([v, 0, 0]); run--; }
    }
  }
  const clFreq = new Uint32Array(19);
  for (const [sy] of clSyms) clFreq[sy]++;
  const clLens = huffmanLengths(clFreq, 7);
  ensureTwo(clLens, clFreq);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLens[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  let bits = 5 + 5 + 4 + hclen * 3;
  for (const [sy, eb] of clSyms) bits += clLens[sy] + eb;
  return { bits, clSyms, clLens, hlit, hdist, hclen };
}

// Emit one block's sequences (typed range). Returns bit count.
function emitBlock(bw, lens, dists, from, to, isLast, litLens, distLens) {
  const fixedBits = 3 + segmentFixedBits(lens, dists, from, to);
  const hdr = dynamicHeader(litLens, distLens);
  const dynBits = 3 + hdr.bits + segmentDataBits(lens, dists, from, to, litLens, distLens);
  const useFixed = fixedBits <= dynBits;
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  const fixedLitCodes = canonicalCodes(FIXED_LIT);
  const fixedDistCodes = canonicalCodes(FIXED_DIST);
  const litC = useFixed ? fixedLitCodes : litCodes;
  const distC = useFixed ? fixedDistCodes : distCodes;
  const litL = useFixed ? FIXED_LIT : litLens;
  const distL = useFixed ? FIXED_DIST : distLens;
  bw.write(isLast ? 1 : 0, 1);
  bw.write(useFixed ? 1 : 2, 2);
  if (!useFixed) {
    const clCodes = canonicalCodes(hdr.clLens);
    bw.write(hdr.hlit - 257, 5);
    bw.write(hdr.hdist - 1, 5);
    bw.write(hdr.hclen - 4, 4);
    for (let k = 0; k < hdr.hclen; k++) bw.write(hdr.clLens[CL_ORDER[k]], 3);
    for (const [sy, eb, ev] of hdr.clSyms) { bw.write(clCodes[sy], hdr.clLens[sy]); if (eb) bw.write(ev, eb); }
  }
  for (let i = from; i < to; i++) {
    const a = lens[i], d = dists[i];
    if (d === 0) bw.write(litC[a], litL[a]);
    else {
      const lc = LEN_CODE[a];
      bw.write(litC[257 + lc], litL[257 + lc]);
      if (LEN_EXTRA[lc]) bw.write(LEN_EVAL[a], LEN_EXTRA[lc]);
      const dc = DIST_CODE[d];
      bw.write(distC[dc], distL[dc]);
      if (DIST_EXTRA[dc]) bw.write(DIST_EVAL[d], DIST_EXTRA[dc]);
    }
  }
  bw.write(litC[256], litL[256]);
  return useFixed ? fixedBits : dynBits;
}

// ---- adaptive block splitting (greedy, Shannon-cost ranking) ----
// Prefix frequency snapshots every STEP sequences; ranges in the search always
// align to snapshot boundaries, so a range's frequencies are one subtraction.
const SPLIT_STEP = 1024;
function buildPrefix(lens, dists, from, to) {
  const n = to - from;
  const snaps = Math.floor(n / SPLIT_STEP) + 1;
  const prefL = new Array(snaps);
  const prefD = new Array(snaps);
  const curL = new Uint32Array(288);
  const curD = new Uint32Array(30);
  prefL[0] = curL.slice(); prefD[0] = curD.slice();
  for (let i = from; i < to; i++) {
    const a = lens[i], d = dists[i];
    if (d === 0) curL[a]++;
    else { curL[257 + LEN_CODE[a]]++; curD[DIST_CODE[d]]++; }
    const done = i - from + 1;
    if (done % SPLIT_STEP === 0) { prefL[done / SPLIT_STEP] = curL.slice(); prefD[done / SPLIT_STEP] = curD.slice(); }
  }
  if (n % SPLIT_STEP !== 0) { prefL[snaps - 1] = curL.slice(); prefD[snaps - 1] = curD.slice(); }
  return { prefL, prefD, n, snaps };
}
function rangeCost(pref, a, b) {
  // a, b are sequence offsets; a is a multiple of STEP (or 0), b a multiple or n.
  const ia = a / SPLIT_STEP;
  const ib = b === pref.n ? pref.snaps - 1 : b / SPLIT_STEP;
  const la = pref.prefL[ia], lb = pref.prefL[ib];
  const da = pref.prefD[ia], db = pref.prefD[ib];
  let total = 0;
  let shannon = 0;
  let fixed = 0;
  for (let i = 0; i < 288; i++) {
    const f = lb[i] - la[i];
    if (f) { total += f; shannon -= f * Math.log2(f); fixed += f * FIXED_LIT[i]; }
  }
  for (let i = 0; i < 30; i++) {
    const f = db[i] - da[i];
    if (f) { total += f; shannon -= f * Math.log2(f); fixed += f * FIXED_DIST[i]; }
  }
  // entropy of the segment including one end-of-block symbol (freq 1)
  const dyn = shannon + (total + 1) * Math.log2(total + 1) + 140;
  return Math.min(3 + fixed + FIXED_LIT[256], dyn);
}
function splitBlocks(lens, dists, from, to) {
  const n = to - from;
  const pref = buildPrefix(lens, dists, from, to);
  const cost = (a, b) => rangeCost(pref, a, b);
  let blocks = [[0, n]];
  for (let round = 0; round < 15; round++) {
    let bestGain = 0, bestBlock = -1, bestAt = -1;
    for (let bi = 0; bi < blocks.length; bi++) {
      const [a, b] = blocks[bi];
      if (b - a < 2 * SPLIT_STEP) continue;
      const base = cost(a, b);
      for (let s = a + SPLIT_STEP; s + SPLIT_STEP <= b; s += SPLIT_STEP) {
        const gain = base - cost(a, s) - cost(s, b);
        if (gain > bestGain) { bestGain = gain; bestBlock = bi; bestAt = s; }
      }
    }
    if (bestGain < 200) break;
    const [a, b] = blocks[bestBlock];
    blocks.splice(bestBlock, 1, [a, bestAt], [bestAt, b]);
  }
  return blocks;
}

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Full zlib stream from precomputed matches. opts: {iterations, split}
function compressWithMatches(data, matches, opts = {}) {
  const iterations = opts.iterations ?? 2;
  const doSplit = opts.split ?? false;
  const bw = new BitWriter(data.length + 1024);
  bw.buf[bw.pos++] = 0x78; bw.buf[bw.pos++] = 0xda;
  const { bestLen, bestDist, nearLen, nearDist } = matches;
  let { litCost, lenCost, distCost } = costsFromLens(FIXED_LIT, FIXED_DIST);
  let parsed = null;
  for (let it = 0; it < iterations; it++) {
    parsed = dpParse2(data, 0, data.length, bestLen, bestDist, nearLen, nearDist, litCost, lenCost, distCost);
    const { lf, df } = seqFreqs(parsed.lens, parsed.dists, parsed.from, data.length);
    const litLens = huffmanLengths(lf, 15);
    const distLens = huffmanLengths(df, 15);
    ensureTwo(litLens, lf); ensureTwo(distLens, df);
    ({ litCost, lenCost, distCost } = costsFromLens(litLens, distLens));
  }
  const { lens, dists, from } = parsed;
  const nseq = data.length - from;
  const blocks = doSplit ? splitBlocks(lens, dists, from, data.length) : [[0, nseq]];
  for (let bi = 0; bi < blocks.length; bi++) {
    const [a, b] = blocks[bi];
    const { lf, df } = seqFreqs(lens, dists, from + a, from + b);
    const litLens = huffmanLengths(lf, 15);
    const distLens = huffmanLengths(df, 15);
    ensureTwo(litLens, lf); ensureTwo(distLens, df);
    emitBlock(bw, lens, dists, from + a, from + b, bi === blocks.length - 1, litLens, distLens);
  }
  bw.align();
  const ad = adler32(data);
  bw.ensure(8);
  bw.buf[bw.pos++] = (ad >>> 24) & 0xff; bw.buf[bw.pos++] = (ad >>> 16) & 0xff;
  bw.buf[bw.pos++] = (ad >>> 8) & 0xff; bw.buf[bw.pos++] = ad & 0xff;
  return bw.bytes();
}

// Full zlib stream with the built-in matcher. opts: {iterations, split}
function compressZ(data, opts = {}) {
  return compressWithMatches(data, findMatches(data), opts);
}
function ensureTwo(lens, freq) {
  let used = 0, firstUsed = -1;
  for (let i = 0; i < lens.length; i++) if (lens[i] > 0) { used++; if (firstUsed < 0) firstUsed = i; }
  if (used === 0) { lens[0] = 1; lens[1] = 1; return; }
  if (used === 1) {
    // add a dummy symbol with length 1 (unused in the data)
    for (let i = 0; i < lens.length; i++) if (i !== firstUsed) { lens[i] = 1; break; }
    // and shorten the real one to 1 as well to keep Kraft = 1
    lens[firstUsed] = 1;
  }
}

// ---- full-chain matcher at selected positions only ----
// Builds the same 3-byte hash chains as findMatches (inserting every
// position) but walks the chain only at `wanted` positions. The walk is the
// expensive part; restricting it to a few thousand match-start positions
// keeps almost all of the full-chain quality at a fraction of the cost.
function findMatchesFullAt(data, wanted) {
  const len = data.length;
  const bestLen = new Uint16Array(len);
  const bestDist = new Uint16Array(len);
  const nearLen = new Uint16Array(len);
  const nearDist = new Uint16Array(len);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(len).fill(-1);
  const want = new Uint8Array(len);
  for (const p of wanted) want[p] = 1;
  for (let pos = 0; pos + 2 < len; pos++) {
    const h = ((data[pos] << 10) ^ (data[pos + 1] << 5) ^ data[pos + 2]) & HASH_MASK;
    if (want[pos]) {
      let cand = head[h];
      let bl = 0, bd = 0, nl = 0, nd = 0;
      const maxLen = Math.min(258, len - pos);
      while (cand >= 0) {
        const dist = pos - cand;
        if (dist > 32768) break;
        if (bl >= maxLen) break;
        if (data[pos + bl] !== data[cand + bl]) {
          if (dist <= 1024 && nl < bl && data[pos + nl] === data[cand + nl]) {
            let l = 0;
            while (l < maxLen && data[pos + l] === data[cand + l]) l++;
            if (l > nl) { nl = l; nd = dist; }
          }
          cand = prev[cand];
          continue;
        }
        let l = 0;
        while (l < maxLen && data[pos + l] === data[cand + l]) l++;
        if (l >= 3) {
          if (l > bl) { bl = l; bd = dist; }
          if (dist <= 1024 && l > nl) { nl = l; nd = dist; }
        }
        cand = prev[cand];
      }
      if (bl >= 3) { bestLen[pos] = bl; bestDist[pos] = bd; }
      if (nl >= 3 && nd !== bd) { nearLen[pos] = nl; nearDist[pos] = nd; }
    }
    prev[pos] = head[h];
    head[h] = pos;
  }
  return { bestLen, bestDist, nearLen, nearDist };
}
function mergeMatchesInto(dst, src, positions) {
  for (const p of positions) {
    if (src.bestLen[p] > dst.bestLen[p] || (src.bestLen[p] === dst.bestLen[p] && src.bestLen[p] >= 3 && src.bestDist[p] < dst.bestDist[p])) {
      dst.bestLen[p] = src.bestLen[p]; dst.bestDist[p] = src.bestDist[p];
    }
    if (src.nearLen[p] > dst.nearLen[p] || (src.nearLen[p] === dst.nearLen[p] && src.nearLen[p] >= 3 && src.nearDist[p] < dst.nearDist[p])) {
      dst.nearLen[p] = src.nearLen[p]; dst.nearDist[p] = src.nearDist[p];
    }
  }
}
// Two-stage optimal-parsing deflate: a cheap two-chain matcher finds matches
// everywhere, a greedy parse picks the match-start positions, a full-chain
// matcher refines matches at those positions, one DP pass re-picks the parse
// starts, a second full-chain round refines those, then the optimal parse is
// emitted. Deterministic: fixed work only, no clock, no randomness.
function twoStageDeflate(data) {
  const cheap = findMatches(data);
  const fc = costsFromLens(FIXED_LIT, FIXED_DIST);
  // Round 1 only: greedy parse starts, refined by a full-chain walk.
  // Shortest cheap matches first (most to gain from a longer match), cap for
  // a fixed work budget.
  const g = lazyParse(data, 0, data.length, cheap.bestLen, cheap.bestDist, fc.litCost, fc.lenCost, fc.distCost);
  const cand = [];
  let pos = 0;
  for (const [L, D] of g) { if (D !== 0) cand.push(pos); pos += (D === 0 ? 1 : L); }
  cand.sort((a, b) => cheap.bestLen[a] - cheap.bestLen[b] || a - b);
  const starts = new Set(cand.slice(0, 60000));
  mergeMatchesInto(cheap, findMatchesFullAt(data, starts), starts);
  return compressWithMatches(data, cheap, { iterations: 2, split: false });
}
// ---------- compress one image ----------
function compressImage(rgba, width, height) {
  const forms = formsOf(rgba, width);
  let best = null;
  for (const form of forms) {
    const choices = form.colourType === 3 ? [0, 'minsum', 'pairs'] : [0, 1, 2, 3, 4, 'minsum', 'pairs'];
    for (const choice of choices) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, SCREEN);
      const bytes = z.length + chunkOverhead(form);
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  // Brute-force filter search on the winning form only.
  {
    const data = bruteFiltered(best.form.samples, width, height, best.form.bpp);
    const z = deflateSync(data, SCREEN);
    const bytes = z.length + chunkOverhead(best.form);
    if (bytes < best.bytes) best = { form: best.form, data, bytes };
  }
  // Final: best of several zlib level-9 streams and the two-stage
  // optimal-parsing deflate on the winning filtered data.
  const finals = [
    { level: 9, memLevel: 9 },
    { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
    { level: 9, memLevel: 9, strategy: constants.Z_RLE },
    { level: 6, memLevel: 9 },
  ];
  let idat = null;
  for (const opts of finals) {
    const z = deflateSync(best.data, opts);
    if (idat === null || z.length < idat.length) idat = z;
  }
  const custom = twoStageDeflate(best.data);
  if (custom.length < idat.length) idat = custom;
  return writePng(width, height, best.form.colourType, best.form.plte, best.form.trns, idat);
}

// ---------- main ----------
function clearContents(dir) {
  if (!existsSync(dir)) { mkdirSync(dir, { recursive: true }); return; }
  for (const name of readdirSync(dir)) rmSync(join(dir, name), { recursive: true, force: true });
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
clearContents(O);
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const out = compressImage(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}
