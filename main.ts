// Rubik's Cube solver — two-phase (Kociemba) implementation written from scratch.
// Node 22, type-stripping only (erasable syntax). No clock reads, no randomness:
// search budgets are node counts, so two runs are byte-identical.
// Input: /input/<id>/cube.txt (54-letter Kociemba facelet string).
// Output: /output/<id>/solution.txt (space-separated moves, half-turn metric).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B
const POW = ['', '2', "'"];

// ---- Cube geometry (the puzzle's own definition) ----
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
// Facelet indices: face f occupies 9*f..9*f+8, rows read as seen from outside.
const F = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET: number[][] = [
  [F('U', 9), F('R', 1), F('F', 3)], [F('U', 7), F('F', 1), F('L', 3)],
  [F('U', 1), F('L', 1), F('B', 3)], [F('U', 3), F('B', 1), F('R', 3)],
  [F('D', 3), F('F', 9), F('R', 7)], [F('D', 1), F('L', 9), F('F', 7)],
  [F('D', 7), F('B', 9), F('L', 7)], [F('D', 9), F('R', 9), F('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [F('U', 6), F('R', 2)], [F('U', 8), F('F', 2)], [F('U', 4), F('L', 2)], [F('U', 2), F('B', 2)],
  [F('D', 6), F('R', 8)], [F('D', 2), F('F', 8)], [F('D', 4), F('L', 8)], [F('D', 8), F('B', 8)],
  [F('F', 6), F('R', 4)], [F('F', 4), F('L', 6)], [F('B', 6), F('L', 4)], [F('B', 4), F('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns U R F D L B as cubie permutations + orientation deltas.
// newCp[to] = oldCp[cp[to]], newCo[to] = (oldCo[cp[to]] + co[to]) % 3 (same for edges, mod 2).
type MoveSpec = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const BASIC: MoveSpec[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function composeMove(a: MoveSpec, b: MoveSpec): MoveSpec {
  // Apply a, then b.
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = a.cp[b.cp[to]]; co[to] = (a.co[b.cp[to]] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = a.ep[b.ep[to]]; eo[to] = (a.eo[b.ep[to]] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}

// All 18 moves: move m = face*3 + power (0 = quarter, 1 = half, 2 = counter-quarter).
const MOVES: MoveSpec[] = [];
for (let f = 0; f < 6; f++) {
  let cur: MoveSpec = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let p = 0; p < 3; p++) { cur = composeMove(cur, BASIC[f]); MOVES.push(cur); }
}
const moveName = (m: number): string => FACES[(m / 3) | 0] + POW[m % 3];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }
const solvedCubie = (): Cubie => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});
function applyMove(c: Cubie, m: number): void {
  const mv = MOVES[m];
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = c.cp[mv.cp[to]]; co[to] = (c.co[mv.cp[to]] + mv.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = c.ep[mv.ep[to]]; eo[to] = (c.eo[mv.ep[to]] + mv.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}
function applyMoves(c: Cubie, ms: number[]): void { for (const m of ms) applyMove(c, m); }
function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c: Cubie): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
function cubeFromFacelets(s: string): Cubie | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>(); const seenE = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ---- Coordinates ----
// twist: base-3 digits of co[0..6] (co[7] fixed by the sum), 2187 values.
// flip: base-2 digits of eo[0..10] (eo[11] fixed by parity), 2048 values.
// slice: which 4 of the 12 slots hold the UD-slice edges (8..11), 495 combos.
// cp: Lehmer code of the corner permutation, 40320. eud: Lehmer of ep[0..7], 40320.
// slicePerm: Lehmer code of the arrangement of slice edges 8..11 in slots 8..11, 24.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) BINOM[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}
function twistIdx(co: number[]): number { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipIdx(eo: number[]): number { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function sliceIdx(ep: number[]): number {
  let idx = 0; let k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { idx += BINOM[i][k + 1]; k++; }
  return idx;
}
function permIdx(p: number[]): number {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[p.length - 1 - i];
  }
  return idx;
}
function decodePerm(idx: number, n: number): number[] {
  const avail: number[] = []; for (let i = 0; i < n; i++) avail.push(i);
  const out: number[] = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; out.push(avail.splice(q, 1)[0]); }
  return out;
}
function decodeTwist(t: number): number[] {
  const co = new Array(8).fill(0); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function decodeFlip(f: number): number[] {
  const eo = new Array(12).fill(0); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; f = (f / 2) | 0; sum += eo[i]; }
  eo[11] = sum % 2;
  return eo;
}
function decodeSlice(s: number): number[] {
  const pos: number[] = [0, 0, 0, 0];
  let rest = s;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (BINOM[p + 1][k + 1] <= rest) p++;
    pos[k] = p; rest -= BINOM[p][k + 1];
  }
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
  let e = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = e++;
  return ep;
}

// Solved cube has the slice edges in slots 8..11: slice rank 494, not 0.
// (rank = C(8,1)+C(9,2)+C(10,3)+C(11,4) = 494.) G1 needs slice == SLICE_GOAL.
const SLICE_GOAL = 494;
const NTWIST = 2187, NFLIP = 2048, NSLICE = 495, NCP = 40320, NSP = 24;
const P2MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
let twistMove: Uint16Array; let flipMove: Uint16Array; let sliceMove: Uint16Array;
let cpMove: Uint16Array; let eudMove: Uint16Array; let spMove: Uint16Array;
function buildMoveTables(): void {
  twistMove = new Uint16Array(NTWIST * 18);
  flipMove = new Uint16Array(NFLIP * 18);
  sliceMove = new Uint16Array(NSLICE * 18);
  cpMove = new Uint16Array(NCP * 10);
  eudMove = new Uint16Array(NCP * 10);
  spMove = new Uint16Array(NSP * 10);
  for (let t = 0; t < NTWIST; t++) {
    const base = solvedCubie(); base.co = decodeTwist(t);
    for (let m = 0; m < 18; m++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, m); twistMove[t * 18 + m] = twistIdx(c.co); }
  }
  for (let f = 0; f < NFLIP; f++) {
    const base = solvedCubie(); base.eo = decodeFlip(f);
    for (let m = 0; m < 18; m++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, m); flipMove[f * 18 + m] = flipIdx(c.eo); }
  }
  for (let s = 0; s < NSLICE; s++) {
    const base = solvedCubie(); base.ep = decodeSlice(s);
    for (let m = 0; m < 18; m++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, m); sliceMove[s * 18 + m] = sliceIdx(c.ep); }
  }
  for (let c0 = 0; c0 < NCP; c0++) {
    const base = solvedCubie(); base.cp = decodePerm(c0, 8);
    for (let k = 0; k < 10; k++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, P2MOVES[k]); cpMove[c0 * 10 + k] = permIdx(c.cp); }
  }
  for (let e0 = 0; e0 < NCP; e0++) {
    const base = solvedCubie(); base.ep = decodePerm(e0, 8).concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, P2MOVES[k]); eudMove[e0 * 10 + k] = permIdx(c.ep.slice(0, 8)); }
  }
  for (let s0 = 0; s0 < NSP; s0++) {
    const base = solvedCubie(); const p = decodePerm(s0, 4); base.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8 + p[0], 8 + p[1], 8 + p[2], 8 + p[3]];
    for (let k = 0; k < 10; k++) { const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() }; applyMove(c, P2MOVES[k]); spMove[s0 * 10 + k] = permIdx(c.ep.slice(8).map((x) => x - 8)); }
  }
}

// ---- Pruning tables (BFS over coordinate projections, Int8 distances) ----
let prunTS: Int8Array; let prunFS: Int8Array; let prunTF: Int8Array; let prunCP: Int8Array; let prunEP: Int8Array;
function bfsPair(nA: number, nB: number, moveA: Uint16Array, moveB: Uint16Array, nMoves: number, start = 0): Int8Array {
  const n = nA * nB;
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let qh = 0; let qt = 0;
  dist[start] = 0; q[qt++] = start;
  while (qh < qt) {
    const cur = q[qh++]; const d = dist[cur];
    const a = (cur / nB) | 0; const b = cur - a * nB;
    const baseA = a * nMoves; const baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ni = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[ni] < 0) { dist[ni] = d + 1; q[qt++] = ni; }
    }
  }
  return dist;
}
function buildPruningTables(): void {
  prunTS = bfsPair(NTWIST, NSLICE, twistMove, sliceMove, 18, SLICE_GOAL);
  prunFS = bfsPair(NFLIP, NSLICE, flipMove, sliceMove, 18, SLICE_GOAL);
  prunTF = bfsPair(NTWIST, NFLIP, twistMove, flipMove, 18, 0);
  prunCP = bfsPair(NCP, NSP, cpMove, spMove, 10);
  prunEP = bfsPair(NCP, NSP, eudMove, spMove, 10);
}

// ---- Whole-cube rotations (axis diversity for the two-phase search) ----
// Facelet 3D geometry, derived from the net: [x, y, z, nx, ny, nz].
function faceletGeom(face: number, r: number, c: number): number[] {
  switch (face) {
    case 0: return [c - 1, 1, r - 1, 0, 1, 0];   // U
    case 1: return [1, 1 - r, 1 - c, 1, 0, 0];   // R
    case 2: return [c - 1, 1 - r, 1, 0, 0, 1];   // F
    case 3: return [c - 1, -1, 1 - r, 0, -1, 0]; // D
    case 4: return [-1, 1 - r, c - 1, -1, 0, 0]; // L
    default: return [1 - c, 1 - r, -1, 0, 0, -1]; // B
  }
}
const GEOM: number[][] = [];
for (let f = 0; f < 6; f++) for (let n = 0; n < 9; n++) GEOM.push(faceletGeom(f, (n / 3) | 0, n % 3));
const GEOM_KEY = new Map<string, number>();
for (let i = 0; i < 54; i++) GEOM_KEY.set(GEOM[i].join(','), i);
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
// Rotation matrices as [row0, row1, row2] of coefficients picking (x, y, z).
// rotX: (x,y,z)->(x,-z,y)  — new U/D axis is the old B/F axis.
// rotZ: (x,y,z)->(-y,x,z)  — new U/D axis is the old R/L axis.
const ROT_MATS: number[][][] = [
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],   // identity
  [[1, 0, 0], [0, 0, -1], [0, 1, 0]],  // rotX
  [[0, -1, 0], [1, 0, 0], [0, 0, 1]],  // rotZ
];
function applyMat(m: number[][], v: number[]): number[] {
  return [m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2], m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2], m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2]];
}
// Rotate a cube; returns [rotated cube, invFaceMap] where invFaceMap[newFace] = oldFace.
function rotateCube(cube: Cubie, matIdx: number): { cube: Cubie; invFace: number[] } {
  const mat = ROT_MATS[matIdx];
  const s = toFacelets(cube);
  // Face map of the rotation (old face -> new face), for relabelling stickers:
  // a whole-cube rotation moves the centres, so the rotated facelet string is
  // only a valid cube state once each sticker's colour is relabelled the same way.
  const faceMap = new Array(6).fill(-1);
  for (let f = 0; f < 6; f++) {
    const nn = applyMat(mat, FACE_NORMAL[f]);
    faceMap[f] = FACE_NORMAL.findIndex((n) => n[0] === nn[0] && n[1] === nn[1] && n[2] === nn[2]);
  }
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const g = GEOM[i];
    const np = applyMat(mat, [g[0], g[1], g[2]]);
    const nn = applyMat(mat, [g[3], g[4], g[5]]);
    const j = GEOM_KEY.get(np.concat(nn).join(','));
    if (j === undefined) throw new Error('rotation geometry lookup failed');
    out[j] = FACES[faceMap[FACES.indexOf(s[i])]];
  }
  const rc = cubeFromFacelets(out.join(''));
  if (rc === null) throw new Error('rotated cube does not parse');
  const invFace = new Array(6).fill(-1);
  for (let f = 0; f < 6; f++) {
    const nn = applyMat(mat, FACE_NORMAL[f]);
    const nf = FACE_NORMAL.findIndex((n) => n[0] === nn[0] && n[1] === nn[1] && n[2] === nn[2]);
    invFace[nf] = f; // move on new face nf == move on old face f, same power
  }
  return { cube: rc, invFace };
}

// ---- Search ----
// Deterministic node budget: every DFS node visit counts 1. No clock is ever read.
let nodes = 0;
let nodeLimit = Infinity;
let abortFlag = false;
const DEBUG = process.env.MAKEFUN_DEBUG === '1';
function dbg(s: string): void { if (DEBUG) process.stderr.write(s + '\n'); }

// Phase-1 IDA*: coordinates (twist, flip, slice) -> subgroup G1 (all three zero).
// Collect mode records solutions of exactly `exactDepth` (or any depth <= bound in first mode).
let p1Seq: number[] = [];
let p1Found: number[][] = [];
let p1Cap = 1;
let p1Exact = -1;
function h1(tw: number, fl: number, sl: number): number {
  const a = prunTS[tw * NSLICE + sl];
  const b = prunFS[fl * NSLICE + sl];
  const c = prunTF[tw * NFLIP + fl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function dfs1(tw: number, fl: number, sl: number, g: number, bound: number, prevM: number): boolean {
  nodes++;
  if (nodes > nodeLimit) { abortFlag = true; return true; }
  if (tw === 0 && fl === 0 && sl === SLICE_GOAL) {
    if (p1Exact < 0 || g === p1Exact) {
      p1Found.push(p1Seq.slice(0, g));
      return p1Found.length >= p1Cap;
    }
    return false;
  }
  if (g + h1(tw, fl, sl) > bound) return false;
  const prevFace = prevM < 0 ? -1 : (prevM / 3) | 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === f && f < prevFace) continue;
    p1Seq[g] = m;
    if (dfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], g + 1, bound, m)) return true;
    if (abortFlag) return true;
  }
  return false;
}
// Search phase 1 up to maxDepth; returns solutions found at the smallest depth reached
// (all of exactly that depth when exact=true). Empty array = none / budget aborted.
function searchPhase1(tw: number, fl: number, sl: number, minBound: number, maxDepth: number, cap: number, exact: boolean): number[][] {
  p1Found = []; p1Cap = cap;
  const h0 = h1(tw, fl, sl);
  for (let bound = Math.max(h0, minBound); bound <= maxDepth; bound++) {
    p1Exact = exact ? bound : -1;
    p1Seq = new Array(bound).fill(0);
    abortFlag = false;
    const nBefore = nodes;
    dfs1(tw, fl, sl, 0, bound, -1);
    dbg('  p1 bound=' + bound + ' nodes=' + (nodes - nBefore) + ' found=' + p1Found.length + ' abort=' + abortFlag);
    if (abortFlag) break;
    if (p1Found.length > 0) return p1Found;
  }
  return p1Found;
}

// Phase-2 IDA*: coordinates (corner perm, UD-edge perm, slice perm) -> solved, 10 moves.
let p2Seq: number[] = [];
let p2Found: number[] | null = null;
function h2(cp: number, eud: number, sp: number): number {
  const a = prunCP[cp * NSP + sp];
  const b = prunEP[eud * NSP + sp];
  return a > b ? a : b;
}
function dfs2(cp: number, eud: number, sp: number, g: number, bound: number, prevM: number): boolean {
  nodes++;
  if (nodes > nodeLimit) { abortFlag = true; return true; }
  if (cp === 0 && eud === 0 && sp === 0) { p2Found = p2Seq.slice(0, g); return true; }
  if (g + h2(cp, eud, sp) > bound) return false;
  const prevFace = prevM < 0 ? -1 : (prevM / 3) | 0;
  for (let k = 0; k < 10; k++) {
    const m = P2MOVES[k];
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === f && f < prevFace) continue;
    p2Seq[g] = m;
    if (dfs2(cpMove[cp * 10 + k], eudMove[eud * 10 + k], spMove[sp * 10 + k], g + 1, bound, m)) return true;
    if (abortFlag) return true;
  }
  return false;
}
function searchPhase2(cp: number, eud: number, sp: number, maxDepth: number): number[] | null {
  p2Found = null;
  const h0 = h2(cp, eud, sp);
  for (let bound = h0; bound <= maxDepth; bound++) {
    p2Seq = new Array(bound).fill(0);
    abortFlag = false;
    const nBefore = nodes;
    dfs2(cp, eud, sp, 0, bound, -1);
    dbg('  p2 bound=' + bound + ' nodes=' + (nodes - nBefore) + ' found=' + (p2Found !== null) + ' abort=' + abortFlag);
    if (abortFlag) return p2Found;
    if (p2Found !== null) return p2Found;
  }
  return null;
}

// Cache phase-2 results per G1 state (key = cp,eud,sp) within/across instances.
// Stores the shortest solution found and the largest depth proven unsolvable;
// aborted searches are never cached (their outcome is unknown).
const p2Cache = new Map<string, { best: number[] | null; tried: number }>();
function solvePhase2For(cube: Cubie, maxDepth: number): number[] | null {
  const cp = permIdx(cube.cp);
  const eud = permIdx(cube.ep.slice(0, 8));
  const sp = permIdx(cube.ep.slice(8).map((x) => x - 8));
  const key = cp + ',' + eud + ',' + sp;
  const hit = p2Cache.get(key);
  if (hit !== undefined) {
    if (hit.best !== null && hit.best.length <= maxDepth) return hit.best;
    if (hit.best === null && hit.tried >= maxDepth) return null;
  }
  const r = searchPhase2(cp, eud, sp, maxDepth);
  if (!abortFlag) {
    const e = p2Cache.get(key) ?? { best: null, tried: 0 };
    if (r !== null && (e.best === null || r.length < e.best.length)) e.best = r;
    if (r === null && maxDepth > e.tried) e.tried = maxDepth;
    p2Cache.set(key, e);
  }
  return r;
}

// ---- Per-instance solve ----
const TOTAL_NODE_BUDGET = 220000000;
const P1_COLLECT_CAP = 5000;
function solveOriented(cube: Cubie, shareEnd: number): number[] {
  const tw0 = twistIdx(cube.co); const fl0 = flipIdx(cube.eo); const sl0 = sliceIdx(cube.ep);
  // Phase A: first solution. Capped (20M nodes): if a pathological cube blows
  // the cap, the caller tries the next orientation instead of burning the wall.
  nodeLimit = nodes + 20000000;
  const first = searchPhase1(tw0, fl0, sl0, 0, 13, 1, false);
  let best: number[] | null = null;
  let bestLen = Infinity;
  let d1min = -1;
  if (first.length > 0) {
    d1min = first[0].length;
    const cc = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
    applyMoves(cc, first[0]);
    const p2 = solvePhase2For(cc, 18);
    if (p2 !== null) { best = first[0].concat(p2); bestLen = best.length; }
  }
  if (best === null) {
    // Extremely defensive fallback: deepen phase 1; a G1 state is always phase-2 solvable.
    const deep = searchPhase1(tw0, fl0, sl0, 0, 14, 1, false);
    if (deep.length > 0) {
      const cc = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
      applyMoves(cc, deep[0]);
      const p2 = solvePhase2For(cc, 18);
      if (p2 !== null) { best = deep[0].concat(p2); bestLen = best.length; d1min = deep[0].length; }
    }
  }
  if (best === null) return []; // valid format, 0 points; should never happen.
  // Phase B: improve while the node share lasts. Candidates are tried most
  // promising first (lowest phase-2 lower bound h2), so an early improvement
  // shrinks the phase-2 allowance for the rest.
  nodeLimit = shareEnd;
  for (let d1 = d1min; d1 <= d1min + 3 && bestLen > 15; d1++) {
    if (nodes >= nodeLimit) break;
    const sols = searchPhase1(tw0, fl0, sl0, d1, d1, P1_COLLECT_CAP, true);
    if (abortFlag && sols.length === 0) break;
    const cands: { s1: number[]; h: number }[] = [];
    for (const s1 of sols) {
      const cc = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
      applyMoves(cc, s1);
      const cp = permIdx(cc.cp); const eud = permIdx(cc.ep.slice(0, 8)); const sp = permIdx(cc.ep.slice(8).map((x) => x - 8));
      cands.push({ s1, h: h2(cp, eud, sp) });
    }
    cands.sort((a, b) => a.h - b.h);
    for (const { s1 } of cands) {
      if (nodes >= nodeLimit) break;
      const maxP2 = bestLen - 1 - d1;
      if (maxP2 < 0) continue;
      const cc = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
      applyMoves(cc, s1);
      const p2 = solvePhase2For(cc, maxP2);
      if (p2 !== null && d1 + p2.length < bestLen) {
        best = s1.concat(p2); bestLen = best.length;
        if (bestLen <= 15) break;
      }
      if (abortFlag) break;
    }
    if (abortFlag) break;
  }
  nodeLimit = Infinity;
  return best;
}

// Try the three two-phase axes (U/D, B/F, R/L) and keep the shortest solution.
function solveCube(cube: Cubie, remainingCount: number): number[] {
  const startNodes = nodes;
  const share = Math.max(2000000, Math.floor((TOTAL_NODE_BUDGET - startNodes) / Math.max(1, remainingCount)));
  let best: number[] | null = null;
  let bestLen = Infinity;
  for (let o = 0; o < 3; o++) {
    const { cube: rc, invFace } = rotateCube(cube, o);
    const shareEnd = nodes + Math.floor(share / 3);
    const solRot = solveOriented(rc, shareEnd);
    if (solRot.length === 0) continue;
    const sol = solRot.map((m) => invFace[(m / 3) | 0] * 3 + (m % 3));
    if (sol.length < bestLen) { best = sol; bestLen = sol.length; }
    if (bestLen <= 15) break;
  }
  return best ?? [];
}

// ---- Main ----
function main(): void {
  buildMoveTables();
  buildPruningTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  for (let ii = 0; ii < ids.length; ii++) {
    const id = ids[ii];
    const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(id + '/cube.txt names no cube');
    const before = nodes;
    const sol = solveCube(cube, ids.length - ii);
    // Internal safety net: never emit a non-solving answer when we can check it.
    const check = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
    applyMoves(check, sol);
    if (!isSolved(check)) throw new Error(id + ': internal solution does not solve the cube');
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
    dbg(id + ' moves=' + sol.length + ' nodes=' + (nodes - before) + ' totalNodes=' + nodes);
  }
  dbg('done totalNodes=' + nodes);
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) main();
export { cubeFromFacelets, solveCube, buildMoveTables, buildPruningTables, twistIdx, flipIdx, sliceIdx, permIdx, decodeTwist, decodeFlip, decodeSlice, decodePerm, applyMove, applyMoves, toFacelets, solvedCubie, isSolved, MOVES, moveName, rotateCube };
export function getTables(): { twistMove: Uint16Array; flipMove: Uint16Array; sliceMove: Uint16Array; cpMove: Uint16Array; eudMove: Uint16Array; spMove: Uint16Array; prunTS: Int8Array; prunFS: Int8Array; prunCP: Int8Array; prunEP: Int8Array } {
  return { twistMove, flipMove, sliceMove, cpMove, eudMove, spMove, prunTS, prunFS, prunCP, prunEP };
}
