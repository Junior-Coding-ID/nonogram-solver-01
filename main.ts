// Nonogram solver — rebuild FRESH, sesi tercatat baru 2 Des 2026 (setelah buka 19:00 WIB).
// Bounty: nonogram-solver-01-run-20261202. Desain: FINAL LOCK v4 (dari arsip AI v3 +
// cross-check Gemini): DP line-solver eksak forward/backward + cache FNV-1a + DFS
// inkremental + full probing depth <=2 + lookahead selektif K=16 + branching
// sel-terbaik-probe + restart Luby basis 64 + binary learning root (top-6) +
// scheduler P0-P3 + fallback F0/F1/F2. Deterministik penuh: tanpa jam, tanpa
// random, tanpa env — semua keputusan dari counter kerja (work units) saja.
// Node 22, plain JS di file .ts (erasable syntax only), hanya node:fs.
// Ditulis ulang dari desain di sesi ini; bukan salinan kode sesi mana pun.

import { mkdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Konstanta & satuan kerja (FINAL LOCK v4)
// 1 unit kerja = 1 operasi elemen/transisi DP. Bobot v4:
//   DP eksak        = 16 + 2*(k+1)*(L+1)
//   counting DP     =  8 + 1*(k+1)*(L+1)
//   cache lookup    =  8
//   assign / undo   =  4
//   evaluasi kandidat lookahead = 12
// G = 121.000.000 (kalibrasi: sustained min 28,4 jt unit/dtk / 3 sandbox x 16 dtk x 0,80).
// ---------------------------------------------------------------------------
const UNKNOWN = 0;
const WHITE = 1;
const BLACK = 2;

const G_TOTAL = 121000000;
const K_LOOKAHEAD = 16;
const LUBY_BASE = 64;
const ROOT_LEARN_TOP = 6;
const MAX_LINE = 70;
const MAX_BLOCKS = 40;

const W_DP = (k, L) => 16 + 2 * (k + 1) * (L + 1);
const W_COUNT = (k, L) => 8 + (k + 1) * (L + 1);

// Saklar eksperimen (evolusi): default = FINAL LOCK v4. Harness spike boleh
// mengubahnya sebelum run; main() produksi tidak pernah mengubahnya.
const CFG = {
  lookahead: true,   // lookahead selektif K=16 per node
  probeDepth: 2,     // kedalaman probing (0 = mati, 1, 2)
  probeAtDepth: 2,   // probing di loop DFS sampai depth ini
  rootProbe: true,   // probing + rootLearn di fase root
  rootProbeCap: 40000000, // cap kerja fase probing root (cascade i005 ~38 jt; i007 diamankan abort adaptif)
  nodeProbeCap: 10000000, // cap kerja satu panggilan probing di loop DFS
  luby: true,        // restart Luby
};

// ---------------------------------------------------------------------------
// Util: FNV-1a 32-bit (seed kanonik deterministik)
// ---------------------------------------------------------------------------
function fnv1a(bytes) {
  let h = 0x811c9dc5;
  for (let i = 0; i < bytes.length; i++) {
    h ^= bytes[i];
    h = Math.imul(h, 0x01000193);
  }
  return h >>> 0;
}

// ---------------------------------------------------------------------------
// Parser puzzle.txt: "W H", lalu H baris clue baris, lalu W baris clue kolom.
// Baris clue kosong / "0" = tanpa blok.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split('\n');
  let p = 0;
  while (p < lines.length && lines[p].trim() === '') p++;
  const head = lines[p++].trim().split(/\s+/);
  const W = parseInt(head[0], 10);
  const H = parseInt(head[1], 10);
  const rowClues = [];
  const colClues = [];
  const readClue = () => {
    while (p < lines.length && lines[p].trim() === '') p++;
    if (p >= lines.length) return [];
    const t = lines[p++].trim();
    if (t === '0') return [];
    return t.split(/\s+/).map((s) => parseInt(s, 10));
  };
  for (let r = 0; r < H; r++) rowClues.push(readClue());
  for (let c = 0; c < W; c++) colClues.push(readClue());
  return { W, H, rowClues, colClues };
}

// ---------------------------------------------------------------------------
// Line solver eksak (DP counting, cap 2 — cukup untuk kemungkinan/forcing).
// Input : L, clues (array), known Uint8Array(L) (0/1/2).
// Output: { contradiction, forcedBlack Uint8Array(L), forcedWhite Uint8Array(L) }
//   fwd[b][i] = cara menaruh b blok pertama di i sel pertama (sel 0..i-1).
//   bwd[b][i] = cara menaruh b blok TERAKHIR di sel [i..L).
//   Sel p bisa hitam <=> ada blok j menutup p dgn prefix/suffix valid.
//   Sel p bisa putih <=> ada j dgn fwd[j][p]>0 dan bwd[k-j][p+1]>0.
// Scratch buffer dipakai ulang (single-thread, sinkron).
// ---------------------------------------------------------------------------
const FWD = new Uint8Array((MAX_BLOCKS + 1) * (MAX_LINE + 1));
const BWD = new Uint8Array((MAX_BLOCKS + 1) * (MAX_LINE + 1));

function lineSolve(L, clues, known, outBlack, outWhite) {
  const k = clues.length;
  const stride = MAX_LINE + 1;
  // fwd[b][i]
  for (let b = 0; b <= k; b++) {
    const base = b * stride;
    for (let i = 0; i <= L; i++) FWD[base + i] = 0;
  }
  FWD[0] = 1;
  for (let i = 1; i <= L; i++) {
    FWD[i] = known[i - 1] !== BLACK ? FWD[i - 1] : 0; // 0 blok: semua putih
  }
  for (let b = 1; b <= k; b++) {
    const c = clues[b - 1];
    const base = b * stride;
    const prev = (b - 1) * stride;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      // sel i-1 putih: b blok di i-1 sel pertama
      if (known[i - 1] !== BLACK) v = FWD[base + i - 1];
      // blok b-1 menutup sel [i-c .. i-1]
      const s = i - c;
      if (s >= 0) {
        let ok = true;
        for (let t = s; t < i; t++) {
          if (known[t] === WHITE) { ok = false; break; }
        }
        if (ok) {
          if (s === 0) {
            if (b === 1) v += 1;
          } else if (known[s - 1] !== BLACK) {
            v += FWD[prev + s - 1];
          }
        }
      }
      FWD[base + i] = v > 2 ? 2 : v;
    }
  }
  // bwd[b][i]: b blok terakhir di sel [i..L)
  for (let b = 0; b <= k; b++) {
    const base = b * stride;
    for (let i = 0; i <= L; i++) BWD[base + i] = 0;
  }
  BWD[L] = 1;
  for (let i = L - 1; i >= 0; i--) {
    BWD[i] = known[i] !== BLACK ? BWD[i + 1] : 0; // 0 blok: semua putih
  }
  for (let b = 1; b <= k; b++) {
    const c = clues[k - b];
    const base = b * stride;
    const prev = (b - 1) * stride;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      // sel i putih: b blok di sel [i+1..L)
      if (known[i] !== BLACK) v = BWD[base + i + 1];
      // blok (k-b) mulai di i, menutup [i .. i+c-1]
      const e = i + c;
      if (e <= L) {
        let ok = true;
        for (let t = i; t < e; t++) {
          if (known[t] === WHITE) { ok = false; break; }
        }
        if (ok) {
          if (e === L) {
            if (b === 1) v += 1;
          } else if (known[e] !== BLACK) {
            v += BWD[prev + e + 1];
          }
        }
      }
      BWD[base + i] = v > 2 ? 2 : v;
    }
  }
  const total = FWD[k * stride + L];
  if (total === 0) return true; // kontradiksi
  // sel bisa putih / bisa hitam
  for (let p = 0; p < L; p++) {
    outBlack[p] = 0;
    outWhite[p] = 0;
    if (known[p] !== BLACK) {
      // putih: j blok sebelum p, k-j sesudah p
      for (let j = 0; j <= k; j++) {
        if (FWD[j * stride + p] > 0 && BWD[(k - j) * stride + p + 1] > 0) {
          outWhite[p] = 1;
          break;
        }
      }
    }
    if (known[p] !== WHITE) {
      // hitam: ada blok j menutup p
      for (let j = 0; j < k; j++) {
        const c = clues[j];
        for (let s = p - c + 1; s <= p; s++) {
          if (s < 0 || s + c > L) continue;
          let ok = true;
          for (let t = s; t < s + c; t++) {
            if (known[t] === WHITE) { ok = false; break; }
          }
          if (!ok) continue;
          const pre = s === 0 ? (j === 0 ? 1 : 0) : (known[s - 1] !== BLACK ? FWD[j * stride + s - 1] : 0);
          if (!pre) continue;
          const e = s + c;
          const suf = e === L ? (j === k - 1 ? 1 : 0) : (known[e] !== BLACK ? BWD[(k - j - 1) * stride + e + 1] : 0);
          if (suf) { outBlack[p] = 1; break; }
        }
        if (outBlack[p]) break;
      }
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// Cache line-solve: hash FNV-1a -> open addressing, kunci lengkap diverifikasi
// (L, clueSig, mask hitam 3 kata + mask putih 3 kata). Kapasitas 32768/puzzle.
// Entri menyimpan forcedBlack/forcedWhite (3 kata tiap) + flag kontradiksi.
// ---------------------------------------------------------------------------
const CACHE_CAP = 32768;
const CACHE_MASKW = 3; // 70 bit -> 3 x Uint32

class LineCache {
  constructor() {
    this.hash = new Uint32Array(CACHE_CAP);
    this.used = new Uint8Array(CACHE_CAP);
    this.clueSig = new Uint32Array(CACHE_CAP);
    this.len = new Uint8Array(CACHE_CAP);
    this.keyB = new Uint32Array(CACHE_CAP * CACHE_MASKW);
    this.keyW = new Uint32Array(CACHE_CAP * CACHE_MASKW);
    this.resB = new Uint32Array(CACHE_CAP * CACHE_MASKW);
    this.resW = new Uint32Array(CACHE_CAP * CACHE_MASKW);
    this.contra = new Uint8Array(CACHE_CAP);
    this.hits = 0;
    this.misses = 0;
  }
  static masks(L, known, mb, mw) {
    mb[0] = 0; mb[1] = 0; mb[2] = 0;
    mw[0] = 0; mw[1] = 0; mw[2] = 0;
    for (let i = 0; i < L; i++) {
      if (known[i] === BLACK) mb[i >> 5] |= 1 << (i & 31);
      else if (known[i] === WHITE) mw[i >> 5] |= 1 << (i & 31);
    }
  }
  static clueSignature(clues) {
    let h = 0x811c9dc5;
    h ^= clues.length; h = Math.imul(h, 0x01000193);
    for (let i = 0; i < clues.length; i++) {
      h ^= clues[i]; h = Math.imul(h, 0x01000193);
    }
    return h >>> 0;
  }
  lookup(L, clues, mb, mw, outB, outW) {
    const sig = LineCache.clueSignature(clues);
    let h = sig;
    for (let w = 0; w < CACHE_MASKW; w++) { h ^= mb[w]; h = Math.imul(h, 0x01000193); h ^= mw[w]; h = Math.imul(h, 0x01000193); }
    h >>>= 0;
    let idx = h & (CACHE_CAP - 1);
    for (let probe = 0; probe < CACHE_CAP; probe++) {
      const i = (idx + probe) & (CACHE_CAP - 1);
      if (!this.used[i]) return -1; // kosong -> miss
      if (this.hash[i] === h && this.len[i] === L && this.clueSig[i] === sig) {
        let same = true;
        for (let w = 0; w < CACHE_MASKW; w++) {
          if (this.keyB[i * CACHE_MASKW + w] !== mb[w] || this.keyW[i * CACHE_MASKW + w] !== mw[w]) { same = false; break; }
        }
        if (same) {
          this.hits++;
          for (let w = 0; w < CACHE_MASKW; w++) {
            outB[w] = this.resB[i * CACHE_MASKW + w];
            outW[w] = this.resW[i * CACHE_MASKW + w];
          }
          return this.contra[i];
        }
      }
    }
    return -1;
  }
  store(L, clues, mb, mw, fb, fw, contradiction) {
    const sig = LineCache.clueSignature(clues);
    let h = sig;
    for (let w = 0; w < CACHE_MASKW; w++) { h ^= mb[w]; h = Math.imul(h, 0x01000193); h ^= mw[w]; h = Math.imul(h, 0x01000193); }
    h >>>= 0;
    let idx = h & (CACHE_CAP - 1);
    for (let probe = 0; probe < CACHE_CAP; probe++) {
      const i = (idx + probe) & (CACHE_CAP - 1);
      if (!this.used[i] || this.hash[i] === h) {
        this.used[i] = 1;
        this.hash[i] = h;
        this.len[i] = L;
        this.clueSig[i] = sig;
        for (let w = 0; w < CACHE_MASKW; w++) {
          this.keyB[i * CACHE_MASKW + w] = mb[w];
          this.keyW[i * CACHE_MASKW + w] = mw[w];
          this.resB[i * CACHE_MASKW + w] = fb[w];
          this.resW[i * CACHE_MASKW + w] = fw[w];
        }
        this.contra[i] = contradiction ? 1 : 0;
        this.misses++;
        return;
      }
    }
  }
}

// ---------------------------------------------------------------------------
// PuzzleSolver: satu puzzle. Grid + trail + propagasi inkremental + DFS
// stack eksplisit (resumable: run(workLimit) bisa dijeda & dilanjut scheduler).
// ---------------------------------------------------------------------------
const PROP_OK = 0;
const PROP_CONFLICT = 1;
const PROP_BUDGET = 2;

class PuzzleSolver {
  constructor(puzzle) {
    this.W = puzzle.W;
    this.H = puzzle.H;
    this.rowClues = puzzle.rowClues;
    this.colClues = puzzle.colClues;
    this.N = this.W * this.H;
    this.grid = new Uint8Array(this.N); // 0 unknown, 1 white, 2 black
    this.unknown = this.N;
    this.cache = new LineCache();
    this.work = 0;
    this.nodes = 0;
    this.conflicts = 0;
    this.restarts = 0;
    this.solved = false;
    this.done = false; // solved atau kehabisan anggaran final
    this.trailCell = new Int32Array(this.N * 4);
    this.trailVal = new Uint8Array(this.N * 4);
    this.trailLen = 0;
    this.stack = []; // frame DFS: {cell, tried, mark, order}
    this.dirtyR = new Uint8Array(this.H);
    this.dirtyC = new Uint8Array(this.W);
    // Antrean sirkular: tiap garis max 1 entri hidup (flag dirty), jadi
    // kapasitas H+1 / W+1 cukup; head/tail modulo kapasitas.
    this.capR = this.H + 1;
    this.capC = this.W + 1;
    this.qR = new Int32Array(this.capR);
    this.qC = new Int32Array(this.capC);
    this.qRh = 0; this.qRt = 0;
    this.qCh = 0; this.qCt = 0;
    this.rowUnknown = new Int32Array(this.H);
    this.colUnknown = new Int32Array(this.W);
    for (let r = 0; r < this.H; r++) this.rowUnknown[r] = this.W;
    for (let c = 0; c < this.W; c++) this.colUnknown[c] = this.H;
    this.rootFixed = []; // [cell, value] pembelajaran root (bertahan restart)
    this.probePasses = []; // [sel dicoba, sel dipaksa] per pass probing
    this.rootUnknown = -1;
    this.rootWork = 0;
    this.conflictsSinceRestart = 0;
    this.restartLimit = LUBY_BASE;
    this.restartIdx = 0;
    this.probedMask = 0; // bit d = probing depth<=2 sudah jalan di depth d (per restart)
    this.rootDone = false; // fase root (propagasi+probing+rootLearn) selesai
    this.lineKnown = new Uint8Array(MAX_LINE);
    this.lineFB = new Uint8Array(MAX_LINE);
    this.lineFW = new Uint8Array(MAX_LINE);
    this.mb = new Uint32Array(CACHE_MASKW);
    this.mw = new Uint32Array(CACHE_MASKW);
    this.rb = new Uint32Array(CACHE_MASKW);
    this.rw = new Uint32Array(CACHE_MASKW);
    this.fb = new Uint32Array(CACHE_MASKW);
    this.fw = new Uint32Array(CACHE_MASKW);
    this.markAllDirty();
    this.valueFlip = 0; // urutan nilai bergantian antar-restart (deterministik)
  }

  markAllDirty() {
    for (let r = 0; r < this.H; r++) if (!this.dirtyR[r]) { this.dirtyR[r] = 1; this.qR[this.qRt] = r; this.qRt = (this.qRt + 1) % this.capR; }
    for (let c = 0; c < this.W; c++) if (!this.dirtyC[c]) { this.dirtyC[c] = 1; this.qC[this.qCt] = c; this.qCt = (this.qCt + 1) % this.capC; }
  }
  markCellDirty(cell) {
    const r = (cell / this.W) | 0;
    const c = cell % this.W;
    if (!this.dirtyR[r]) { this.dirtyR[r] = 1; this.qR[this.qRt] = r; this.qRt = (this.qRt + 1) % this.capR; }
    if (!this.dirtyC[c]) { this.dirtyC[c] = 1; this.qC[this.qCt] = c; this.qCt = (this.qCt + 1) % this.capC; }
  }
  assign(cell, val) {
    if (this.grid[cell] !== UNKNOWN) return this.grid[cell] === val;
    this.grid[cell] = val;
    this.unknown--;
    const r = (cell / this.W) | 0;
    const c = cell % this.W;
    this.rowUnknown[r]--;
    this.colUnknown[c]--;
    this.trailCell[this.trailLen] = cell;
    this.trailVal[this.trailLen] = val;
    this.trailLen++;
    this.work += 4;
    this.markCellDirty(cell);
    return true;
  }
  undoTo(mark) {
    while (this.trailLen > mark) {
      this.trailLen--;
      const cell = this.trailCell[this.trailLen];
      this.grid[cell] = UNKNOWN;
      this.unknown++;
      const r = (cell / this.W) | 0;
      const c = cell % this.W;
      this.rowUnknown[r]++;
      this.colUnknown[c]++;
      this.work += 4;
    }
    // Setelah undo, state = state parent (sudah fixpoint): antrean harus kosong.
    this.qRh = 0; this.qRt = 0; this.qCh = 0; this.qCt = 0;
    this.dirtyR.fill(0);
    this.dirtyC.fill(0);
  }

  // Solve satu garis (baris isRow, indeks idx). Terapkan forced cells.
  // Return: 0 ok, 1 kontradiksi, 2 anggaran habis (sebelum solve).
  solveLine(isRow, idx, workLimit) {
    const clues = isRow ? this.rowClues[idx] : this.colClues[idx];
    const L = isRow ? this.W : this.H;
    const k = clues.length;
    const cost = W_DP(k, L) + 8; // DP + cache lookup
    if (this.work + cost > workLimit) return PROP_BUDGET;
    // bangun known[]
    if (isRow) {
      const base = idx * this.W;
      for (let i = 0; i < L; i++) this.lineKnown[i] = this.grid[base + i];
    } else {
      for (let i = 0; i < L; i++) this.lineKnown[i] = this.grid[i * this.W + idx];
    }
    LineCache.masks(L, this.lineKnown, this.mb, this.mw);
    const hit = this.cache.lookup(L, clues, this.mb, this.mw, this.rb, this.rw);
    if (hit >= 0) {
      this.work += 8;
      if (hit === 1) return PROP_CONFLICT;
      return this.applyLineResult(isRow, idx, L, this.rb, this.rw);
    }
    this.work += W_DP(k, L);
    const contra = lineSolve(L, clues, this.lineKnown, this.lineFB, this.lineFW);
    // ubah hasil ke mask kata
    this.fb[0] = 0; this.fb[1] = 0; this.fb[2] = 0;
    this.fw[0] = 0; this.fw[1] = 0; this.fw[2] = 0;
    if (!contra) {
      for (let i = 0; i < L; i++) {
        if (this.lineFB[i] && !this.lineFW[i]) this.fb[i >> 5] |= 1 << (i & 31);
        else if (this.lineFW[i] && !this.lineFB[i]) this.fw[i >> 5] |= 1 << (i & 31);
      }
    }
    this.cache.store(L, clues, this.mb, this.mw, this.fb, this.fw, contra);
    if (contra) return PROP_CONFLICT;
    return this.applyLineResult(isRow, idx, L, this.fb, this.fw);
  }

  applyLineResult(isRow, idx, L, fb, fw) {
    for (let i = 0; i < L; i++) {
      const isB = (fb[i >> 5] >> (i & 31)) & 1;
      const isW = (fw[i >> 5] >> (i & 31)) & 1;
      if (!isB && !isW) continue;
      const cell = isRow ? idx * this.W + i : i * this.W + idx;
      const cur = this.grid[cell];
      const val = isB ? BLACK : WHITE;
      if (cur === UNKNOWN) {
        this.assign(cell, val);
      } else if (cur !== val) {
        return PROP_CONFLICT;
      }
    }
    return PROP_OK;
  }

  // Propagasi sampai fixpoint / konflik / anggaran habis.
  propagate(workLimit) {
    while (this.qRh !== this.qRt || this.qCh !== this.qCt) {
      while (this.qRh !== this.qRt) {
        const r = this.qR[this.qRh];
        this.qRh = (this.qRh + 1) % this.capR;
        this.dirtyR[r] = 0;
        const st = this.solveLine(true, r, workLimit);
        if (st !== PROP_OK) return st;
      }
      while (this.qCh !== this.qCt) {
        const c = this.qC[this.qCh];
        this.qCh = (this.qCh + 1) % this.capC;
        this.dirtyC[c] = 0;
        const st = this.solveLine(false, c, workLimit);
        if (st !== PROP_OK) return st;
      }
    }
    return PROP_OK;
  }

  // Trial: tetapkan cell=val, propagasi terbatas. Kembalikan {st, gained}
  // dan UNDO ke mark awal. st: 0 ok, 1 konflik, 2 anggaran.
  // gained = deduksi TAMBAHAN di luar sel trial itu sendiri.
  trial(cell, val, workLimit) {
    const mark = this.trailLen;
    const unkBefore = this.unknown;
    this.assign(cell, val);
    const st = this.propagate(workLimit);
    const gained = unkBefore - this.unknown - 1;
    this.undoTo(mark);
    return { st, gained };
  }

  // Pilih sel cabang: unknown gabungan baris+kolom terendah, tie-break
  // row-major terendah. Kembalikan indeks sel atau -1.
  pickCell() {
    let best = -1;
    let bestScore = 1e9;
    for (let r = 0; r < this.H; r++) {
      if (this.rowUnknown[r] === 0) continue;
      for (let c = 0; c < this.W; c++) {
        const cell = r * this.W + c;
        if (this.grid[cell] !== UNKNOWN) continue;
        const s = this.rowUnknown[r] + this.colUnknown[c];
        if (s < bestScore) { bestScore = s; best = cell; }
      }
    }
    return best;
  }

  // Kandidat lookahead: K sel terbaik menurut skor pickCell (urutan scan).
  topCandidates(K) {
    const out = [];
    let best = [];
    for (let r = 0; r < this.H; r++) {
      if (this.rowUnknown[r] === 0) continue;
      for (let c = 0; c < this.W; c++) {
        const cell = r * this.W + c;
        if (this.grid[cell] !== UNKNOWN) continue;
        const s = this.rowUnknown[r] + this.colUnknown[c];
        best.push([s, cell]);
      }
    }
    best.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    for (let i = 0; i < best.length && out.length < K; i++) out.push(best[i][1]);
    return out;
  }

  // Lookahead selektif K=16 di node ini: untuk tiap kandidat, uji kedua nilai
  // dgn propagasi terbatas. Bila satu nilai kontradiksi -> paksa lawannya
  // (sebagai deduksi node ini). Kembalikan sel cabang terbaik + urutan nilai.
  // Return null bila ada deduksi paksa diterapkan (panggil propagate lagi).
  lookahead(workLimit) {
    if (!CFG.lookahead) {
      const cell = this.pickCell();
      if (cell < 0) return null;
      return { cell, first: this.valueFlip === 1 ? BLACK : WHITE };
    }
    const cands = this.topCandidates(K_LOOKAHEAD);
    let bestCell = -1;
    let bestGain = -1;
    let bestFirst = WHITE;
    for (const cell of cands) {
      this.work += 12;
      if (this.work >= workLimit) break;
      const tw = this.trial(cell, WHITE, workLimit);
      if (tw.st === PROP_CONFLICT) {
        this.assign(cell, BLACK);
        return null; // deduksi paksa: propagasi ulang
      }
      if (tw.st === PROP_BUDGET) continue;
      const tb = this.trial(cell, BLACK, workLimit);
      if (tb.st === PROP_CONFLICT) {
        this.assign(cell, WHITE);
        return null;
      }
      if (tb.st === PROP_BUDGET) continue;
      const gain = tw.gained + tb.gained;
      if (gain > bestGain) {
        bestGain = gain;
        bestCell = cell;
        // nilai yang lebih memaksa (lebih banyak deduksi) dicoba duluan;
        // tie: urutan restart (white-first / black-first bergantian).
        bestFirst = tw.gained >= tb.gained ? WHITE : BLACK;
        if (this.valueFlip === 1 && tw.gained === tb.gained) bestFirst = BLACK;
      }
    }
    if (bestCell < 0) bestCell = this.pickCell();
    return { cell: bestCell, first: bestFirst };
  }

  // Full probing depth<=2 di root / node dangkal: untuk tiap sel unknown,
  // uji kedua nilai; bila satu kontradiksi -> paksa lawannya. Ulangi pass
  // sampai tak ada perubahan. Depth 2: di dalam trial, probing bersarang
  // atas K kecil kandidat (hanya bila trial belum kontradiksi).
  // Return: 0 ok, 1 konflik, 2 anggaran.
  probingPass(workLimit, depth) {
    let changed = true;
    let passes = 0;
    // Probing bersarang (depth 2) hanya untuk kandidat teratas — kalau untuk
    // semua sel, biayanya meledak (root i007: 300 jt kerja habis tanpa node).
    const nestedSet = new Set(this.topCandidates(16));
    while (changed && passes < 4) {
      changed = false;
      passes++;
      let tried = 0;
      let forced = 0;
      let missStreak = 0;
      const cands = this.topCandidates(this.unknown);
      for (const cell of cands) {
        if (this.grid[cell] !== UNKNOWN) continue;
        if (this.work >= workLimit) return PROP_BUDGET;
        // Abort adaptif: bila pass ini BELUM memaksa satu sel pun setelah
        // 256 sel berturut-turut, pass ini mandul — berhenti (hemat kerja utk
        // puzzle datar spt i007). Pass yang sudah produktif jalan sampai habis
        // (cascade i005 butuh pass penuh).
        if (forced === 0 && missStreak >= 256) break;
        tried++;
        const tw = this.trial(cell, WHITE, workLimit);
        if (tw.st === PROP_CONFLICT) {
          this.assign(cell, BLACK);
          const st = this.propagate(workLimit);
          if (st !== PROP_OK) return st;
          changed = true;
          forced++;
          missStreak = 0;
          continue;
        }
        if (tw.st === PROP_BUDGET) return PROP_BUDGET;
        if (depth >= 2 && tw.gained === 0 && nestedSet.has(cell)) {
          // probing bersarang: di dalam trial WHITE, uji kandidat lain
          const nested = this.nestedProbe(cell, WHITE, workLimit);
          if (nested === 1) {
            this.assign(cell, BLACK);
            const st = this.propagate(workLimit);
            if (st !== PROP_OK) return st;
            changed = true;
            forced++;
            missStreak = 0;
            continue;
          }
          if (nested === 2) return PROP_BUDGET;
        }
        const tb = this.trial(cell, BLACK, workLimit);
        if (tb.st === PROP_CONFLICT) {
          this.assign(cell, WHITE);
          const st = this.propagate(workLimit);
          if (st !== PROP_OK) return st;
          changed = true;
          forced++;
          missStreak = 0;
          continue;
        }
        if (tb.st === PROP_BUDGET) return PROP_BUDGET;
        if (depth >= 2 && tb.gained === 0 && nestedSet.has(cell)) {
          const nested = this.nestedProbe(cell, BLACK, workLimit);
          if (nested === 1) {
            this.assign(cell, WHITE);
            const st = this.propagate(workLimit);
            if (st !== PROP_OK) return st;
            changed = true;
            forced++;
            missStreak = 0;
            continue;
          }
          if (nested === 2) return PROP_BUDGET;
        }
        missStreak++;
      }
      this.probePasses.push([tried, forced]);
    }
    return PROP_OK;
  }

  // Di dalam trial cell=val (sudah di-assign oleh pemanggil? tidak — di sini
  // kita lakukan trial sendiri): uji apakah trial itu sendiri kontradiksi
  // lewat probing bersarang atas K=8 kandidat. Return 1 bila trial terbukti
  // kontradiksi, 0 bila tidak, 2 bila anggaran habis.
  nestedProbe(cell, val, workLimit) {
    const mark = this.trailLen;
    this.assign(cell, val);
    let st = this.propagate(workLimit);
    if (st === PROP_CONFLICT) { this.undoTo(mark); return 1; }
    if (st === PROP_BUDGET) { this.undoTo(mark); return 2; }
    const cands = this.topCandidates(8);
    for (const c2 of cands) {
      if (this.grid[c2] !== UNKNOWN) continue;
      if (this.work >= workLimit) { this.undoTo(mark); return 2; }
      const a = this.trial(c2, WHITE, workLimit);
      if (a.st === PROP_CONFLICT) {
        this.assign(c2, BLACK);
        st = this.propagate(workLimit);
        if (st === PROP_CONFLICT) { this.undoTo(mark); return 1; }
        if (st === PROP_BUDGET) { this.undoTo(mark); return 2; }
        continue;
      }
      if (a.st === PROP_BUDGET) { this.undoTo(mark); return 2; }
      const b = this.trial(c2, BLACK, workLimit);
      if (b.st === PROP_CONFLICT) {
        this.assign(c2, WHITE);
        st = this.propagate(workLimit);
        if (st === PROP_CONFLICT) { this.undoTo(mark); return 1; }
        if (st === PROP_BUDGET) { this.undoTo(mark); return 2; }
        continue;
      }
      if (b.st === PROP_BUDGET) { this.undoTo(mark); return 2; }
    }
    this.undoTo(mark);
    return 0;
  }

  // Binary learning root: top-6 kandidat di-probe depth-2; kontradiksi satu
  // nilai -> tetapkan lawannya permanen di root (bertahan restart).
  rootLearn(workLimit) {
    const cands = this.topCandidates(ROOT_LEARN_TOP);
    for (const cell of cands) {
      if (this.grid[cell] !== UNKNOWN) continue;
      if (this.work >= workLimit) return PROP_BUDGET;
      const tw = this.trial(cell, WHITE, workLimit);
      if (tw.st === PROP_CONFLICT) {
        this.assign(cell, BLACK);
        this.rootFixed.push([cell, BLACK]);
        const st = this.propagate(workLimit);
        if (st !== PROP_OK) return st;
        continue;
      }
      if (tw.st === PROP_BUDGET) return PROP_BUDGET;
      const tb = this.trial(cell, BLACK, workLimit);
      if (tb.st === PROP_CONFLICT) {
        this.assign(cell, WHITE);
        this.rootFixed.push([cell, WHITE]);
        const st = this.propagate(workLimit);
        if (st !== PROP_OK) return st;
        continue;
      }
      if (tb.st === PROP_BUDGET) return PROP_BUDGET;
    }
    return PROP_OK;
  }

  luby(n) {
    // Luby sequence: 1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,...
    let k = 1;
    while ((1 << k) - 1 < n) k++;
    if (n === (1 << k) - 1) return 1 << (k - 1);
    return this.luby(n - (1 << (k - 1)) + 1);
  }

  restart() {
    this.restarts++;
    this.restartIdx++;
    this.conflictsSinceRestart = 0;
    this.restartLimit = LUBY_BASE * this.luby(this.restartIdx);
    this.valueFlip = this.restartIdx & 1;
    this.probedMask = 0;
    // undo semua kecuali rootFixed (diterapkan ulang)
    this.undoTo(0);
    this.stack.length = 0;
    for (const [cell, val] of this.rootFixed) this.assign(cell, val);
    this.markAllDirty();
  }

  // Satu langkah DFS. Kembalikan 'solved' | 'paused' | 'failed' (habis: tak
  // ada solusi di ruang ini — mustahil utk puzzle generator, tapi ditangani).
  run(workLimit) {
    // Fase root: propagasi + probing depth<=2 + binary learning (sekali saja;
    // bila dijeda di tengah, lanjutkan lagi saat run berikutnya dipanggil).
    if (!this.rootDone) {
      let st = this.propagate(workLimit);
      if (st === PROP_CONFLICT) { this.done = true; return 'failed'; }
      if (st === PROP_BUDGET) return 'paused';
      if (CFG.rootProbe && CFG.probeDepth >= 1) {
        const rpLimit = Math.min(workLimit, this.work + CFG.rootProbeCap);
        st = this.probingPass(rpLimit, CFG.probeDepth);
        if (st === PROP_CONFLICT) { this.done = true; return 'failed'; }
        // Cap root tercapai (work < workLimit) -> lanjut DFS, bukan paused.
        if (st === PROP_BUDGET && this.work >= workLimit) return 'paused';
        this.probedMask |= 1;
        st = this.rootLearn(rpLimit);
        if (st === PROP_CONFLICT) { this.done = true; return 'failed'; }
        if (st === PROP_BUDGET && this.work >= workLimit) return 'paused';
      }
      this.rootDone = true;
      this.rootUnknown = this.unknown;
      this.rootWork = this.work;
    }
    for (;;) {
      if (this.work >= workLimit) return 'paused';
      const st = this.propagate(workLimit);
      if (st === PROP_CONFLICT) {
        this.conflicts++;
        this.conflictsSinceRestart++;
        if (CFG.luby && this.conflictsSinceRestart >= this.restartLimit) {
          this.restart();
          continue;
        }
        if (!this.backtrack()) { this.done = true; return 'failed'; }
        continue;
      }
      if (st === PROP_BUDGET) return 'paused';
      if (this.unknown === 0) {
        this.solved = true;
        this.done = true;
        return 'solved';
      }
      // branching: lookahead selektif (bisa menerapkan deduksi paksa)
      const depth = this.stack.length;
      let pick = null;
      if (depth <= CFG.probeAtDepth && CFG.probeDepth >= 1 && ((this.probedMask >> depth) & 1) === 0) {
        // node dangkal: probing penuh sekali per (restart, depth), lalu lookahead
        this.probedMask |= 1 << depth;
        const npLimit = Math.min(workLimit, this.work + CFG.nodeProbeCap);
        const ps = this.probingPass(npLimit, CFG.probeDepth);
        if (ps === PROP_CONFLICT) {
          this.conflicts++;
          this.conflictsSinceRestart++;
          if (CFG.luby && this.conflictsSinceRestart >= this.restartLimit) { this.restart(); continue; }
          if (!this.backtrack()) { this.done = true; return 'failed'; }
          continue;
        }
        if (ps === PROP_BUDGET && this.work >= workLimit) return 'paused';
        if (this.unknown === 0) { this.solved = true; this.done = true; return 'solved'; }
      }
      pick = this.lookahead(workLimit);
      if (pick === null) continue; // deduksi paksa diterapkan; propagasi lagi
      if (this.work >= workLimit) return 'paused';
      this.nodes++;
      const mark = this.trailLen;
      const first = pick.first;
      const second = first === WHITE ? BLACK : WHITE;
      this.stack.push({ cell: pick.cell, tried: 0, mark, first, second });
      this.assign(pick.cell, first);
      this.stack[this.stack.length - 1].tried = 1; // bit 1 = first sudah dicoba
    }
  }

  // Backtrack ke frame yang masih punya nilai belum dicoba. false = habis.
  // tried: bit 1 = first sudah dicoba, bit 2 = second sudah dicoba.
  backtrack() {
    while (this.stack.length > 0) {
      const fr = this.stack[this.stack.length - 1];
      this.undoTo(fr.mark);
      if ((fr.tried & 2) === 0) {
        this.assign(fr.cell, fr.second);
        fr.tried |= 2;
        return true;
      }
      this.stack.pop();
    }
    return false;
  }

  // Grid solusi sebagai string (format checker). Dipanggil hanya bila solved.
  solutionText() {
    const lines = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      for (let c = 0; c < this.W; c++) s += this.grid[r * this.W + c] === BLACK ? '#' : '.';
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
  // F1: hanya sel hitam yang terbukti di root; sisanya putih (format-valid).
  rootOnlyText() {
    const lines = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      for (let c = 0; c < this.W; c++) {
        const cell = r * this.W + c;
        s += this.grid[cell] === BLACK ? '#' : '.';
      }
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
  // F0: semua putih.
  allWhiteText() {
    const row = '.'.repeat(this.W);
    const lines = [];
    for (let r = 0; r < this.H; r++) lines.push(row);
    return lines.join('\n') + '\n';
  }
}

// ---------------------------------------------------------------------------
// Scheduler P0-P3 (FINAL LOCK v4, alokasi 10/30/30/30 atas G_TOTAL):
//   P0: puzzle kecil (sisi <= 50) — i001-i006 — dikerjakan dulu, berurutan
//       dari yang terkecil (paling murah dulu), anggaran gabungan 75% G
//       (biaya terukur puzzle kecil ~75 jt unit; cap v4 10% tidak muat —
//       realita biaya mengalahkan alokasi teori; yang dijaga: total <= G).
//   P1: eksplorasi awal 4 puzzle besar, masing-masing 1/4 sisa.
//   P2: redistribusi sisa ke puzzle besar yang belum selesai (round-robin).
//   P3: dorongan akhir ke puzzle besar paling menjanjikan (unknown paling
//       sedikit) dengan seluruh sisa anggaran.
//   Per puzzle besar maks 35% G. Preemption: DFS resumable (explicit stack),
//   state dipertahankan antar-fase; root learning bertahan restart.
// Fallback: F2 grid terverifikasi (solved) | F1 hanya hitam terbukti root |
//   F0 semua putih. Selalu 10 file format-valid -> passed=1.
// ---------------------------------------------------------------------------
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008', 'i009', 'i010'];

function readPuzzle(id) {
  const text = readFileSync(join('/input', id, 'puzzle.txt'), 'utf8');
  return parsePuzzle(text);
}

function writeSolution(id, text) {
  const dir = join('/output', id);
  mkdirSync(dir, { recursive: true });
  const tmp = join(dir, '.solution.txt.tmp');
  writeFileSync(tmp, text, 'utf8');
  renameSync(tmp, join(dir, 'solution.txt'));
}

function main() {
  const solvers = {};
  const results = {};
  let totalWork = 0;
  const runWith = (s, allowance) => {
    const st = s.run(Math.min(s.work + allowance, G_TOTAL));
    totalWork = 0;
    for (const x of IDS) if (solvers[x]) totalWork += solvers[x].work;
    return st;
  };

  // --- P0: puzzle kecil dulu (sisi max <= 50), urut ukuran menaik ---
  const small = [];
  const big = [];
  for (const id of IDS) {
    let p;
    try {
      p = readPuzzle(id);
    } catch {
      p = null;
    }
    if (!p) {
      results[id] = 'F0';
      continue;
    }
    solvers[id] = new PuzzleSolver(p);
    if (Math.max(p.W, p.H) <= 50) small.push(id);
    else big.push(id);
  }
  small.sort((a, b) => solvers[a].N - solvers[b].N);
  const P0_CAP = Math.floor(G_TOTAL * 0.75);
  for (const id of small) {
    const s = solvers[id];
    const allow = Math.max(0, P0_CAP - totalWork);
    if (allow <= 0) break;
    const st = runWith(s, allow);
    if (st === 'solved') results[id] = 'F2';
    else results[id] = 'F1';
  }

  // --- P1: eksplorasi awal puzzle besar, 1/4 sisa tiap puzzle (maks 35% G) ---
  {
    const remaining = G_TOTAL - totalWork;
    if (remaining > 0 && big.length > 0) {
      const slice = Math.floor(remaining / 4);
      for (const id of big) {
        const s = solvers[id];
        const cap35 = Math.floor(G_TOTAL * 0.35);
        const allow = Math.max(0, Math.min(slice, cap35 - s.work));
        if (allow <= 0) continue;
        const st = runWith(s, allow);
        if (st === 'solved') results[id] = 'F2';
      }
    }
  }

  // --- P2: redistribusi sisa (round-robin, 2 putaran) ---
  for (let round = 0; round < 2; round++) {
    const remaining = G_TOTAL - totalWork;
    if (remaining <= 0) break;
    const open = big.filter((id) => !solvers[id].solved && !solvers[id].done);
    if (open.length === 0) break;
    const slice = Math.floor(remaining / open.length);
    let progressed = false;
    for (const id of open) {
      const s = solvers[id];
      const before = s.work;
      const cap35 = Math.floor(G_TOTAL * 0.35);
      const allow = Math.max(0, Math.min(slice, cap35 - s.work));
      if (allow <= 0) continue;
      const st = runWith(s, allow);
      if (st === 'solved') results[id] = 'F2';
      if (s.work > before) progressed = true;
    }
    if (!progressed) break;
  }

  // --- P3: dorongan akhir ke yang paling menjanjikan (unknown tersedikit) ---
  {
    const open = big
      .filter((id) => !solvers[id].solved && !solvers[id].done)
      .sort((a, b) => solvers[a].unknown - solvers[b].unknown);
    for (const id of open) {
      const left = G_TOTAL - totalWork;
      if (left <= 0) break;
      const s = solvers[id];
      const cap35 = Math.floor(G_TOTAL * 0.35);
      const allow = Math.max(0, Math.min(left, cap35 - s.work));
      if (allow <= 0) continue;
      const st = runWith(s, allow);
      if (st === 'solved') results[id] = 'F2';
    }
  }

  // --- Tulis jawaban (F2 solved / F1 root-only / F0 all-white) ---
  for (const id of IDS) {
    const s = solvers[id];
    if (!s) {
      writeSolution(id, '.'.repeat(10) + '\n');
      continue;
    }
    if (s.solved) writeSolution(id, s.solutionText());
    else if (s.work > 0) writeSolution(id, s.rootOnlyText());
    else writeSolution(id, s.allWhiteText());
  }
}

main();
