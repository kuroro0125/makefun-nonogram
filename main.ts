// Nonogram solver — written fresh in this session for
// nonogram-solver-01-run-20261202 (make.fun).
//
// Strategy: exact DP line solver (forward/backward feasibility tables)
// + worklist propagation to a fixed point, then depth-first search that
// branches on whole line placements (fewest placements first), with a
// deterministic node budget per puzzle (no wall clock in the search).
// Every puzzle always gets a format-valid solution.txt, so the entry
// keeps "passed" even when a puzzle's search runs out of budget.
//
// Usage: node /bot/main.ts   (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's local grader does.)
//   node main.ts --selftest  runs the internal differential tests.

import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const UNKNOWN = -1, EMPTY = 0, FILLED = 1;

// ---------------------------------------------------------------- parsing

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clueOf = (s) => {
    const t = s.trim();
    if (t === '0' || t === '') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(clueOf(lines[1 + i]));
  for (let j = 0; j < w; j++) cols.push(clueOf(lines[1 + h + j]));
  return { width: w, height: h, rows, cols };
}

function readPuzzle(dir, id) {
  return parsePuzzle(readFileSync(join(dir, id, 'puzzle.txt'), 'utf8'));
}

// ------------------------------------------------------- exact line solver
//
// cells: Int8Array of length n, values UNKNOWN/EMPTY/FILLED.
// Returns { ok, forced } where forced[p] is EMPTY/FILLED when the cell is
// the same in every clue-satisfying placement, else UNKNOWN; ok is false
// when no placement satisfies the clues and the known cells.
//
// fwd table A[i][j]: the first i cells can be satisfied by the first j
// clues AND cell i-1 is empty (or i == 0) — the empty-cell invariant is
// what keeps the separator between two clues real.
// bwd table S[i][j]: cells i..n-1 can be satisfied by clues j..k-1,
// with no constraint on cell i.
// A cell can be filled iff some clue covers it in a placement whose
// prefix and suffix both check out; it can be empty iff some split of
// the clues around it checks out. Prefix sums of "can be filled" make
// the range test O(1).

function solveLine(clue, cells, scratch) {
  const n = cells.length;
  const k = clue.length;
  // A[i][j]: the first i cells can be satisfied by the first j clues AND
  // cell i-1 is empty (or i == 0). The empty-cell invariant is what makes
  // the separator before a clue real: a plain satisfiability table would
  // let a clue start right where the previous clue ended.
  // S[i][j]: cells i..n-1 can be satisfied by clues j..k-1, with no
  // constraint on cell i.
  const A = scratch.fwd; // (n+1) x (k+1), row-major: A[i*(k+1)+j]
  const S = scratch.bwd;
  const P = scratch.pre; // P[i][j]: first i cells by first j clues, no
  // constraint on cell i-1 (the last clue may end exactly at i-1).
  const W = k + 1;
  const canFill = scratch.canFill; // per cell: known FILLED or UNKNOWN
  const canEmpty = scratch.canEmpty;
  for (let i = 0; i < n; i++) {
    canFill[i] = cells[i] !== EMPTY ? 1 : 0;
    canEmpty[i] = cells[i] !== FILLED ? 1 : 0;
  }
  // Prefix sums of canFill for O(1) "whole run fillable" tests.
  const pref = scratch.pref; // length n+1
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + canFill[i];
  const runFillable = (s, e) => pref[e] - pref[s] === e - s;

  for (let j = 0; j <= k; j++) A[j] = j === 0 ? 1 : 0; // A[0][j]
  for (let i = 1; i <= n; i++) {
    A[i * W + 0] = (A[(i - 1) * W + 0] && canEmpty[i - 1]) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let ok = 0;
      if (canEmpty[i - 1] && A[(i - 1) * W + j]) ok = 1;
      if (!ok) {
        // Clue j-1 ends at i-2, cell i-1 is its trailing separator.
        const c = clue[j - 1];
        const s = i - 1 - c;
        if (s >= 0 && A[s * W + (j - 1)] && runFillable(s, i - 1) && canEmpty[i - 1]) ok = 1;
      }
      A[i * W + j] = ok;
    }
  }
  for (let j = 0; j <= k; j++) S[n * W + j] = j === k ? 1 : 0; // S[n][j]
  for (let i = n - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let ok = 0;
      if (canEmpty[i] && S[(i + 1) * W + j]) ok = 1;
      if (!ok && j < k) {
        const c = clue[j];
        const e = i + c;
        if (e <= n && runFillable(i, e)) {
          if (e === n) { if (j + 1 === k) ok = 1; }
          else if (canEmpty[e] && S[(e + 1) * W + (j + 1)]) ok = 1;
        }
      }
      S[i * W + j] = ok;
    }
  }
  // Unconstrained prefix table P: needed for the "can be empty" test,
  // where the prefix before the cell may end with a clue (A would wrongly
  // demand the cell before it to be empty too).
  for (let j = 0; j <= k; j++) P[j] = j === 0 ? 1 : 0; // P[0][j]
  for (let i = 1; i <= n; i++) {
    P[i * W + 0] = (P[(i - 1) * W + 0] && canEmpty[i - 1]) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let ok = 0;
      if (canEmpty[i - 1] && P[(i - 1) * W + j]) ok = 1;
      if (!ok) {
        const c = clue[j - 1];
        const s = i - c;
        // The prefix before the clue must end with a real empty
        // separator (A, not P): P alone cannot tell whether the
        // previous clue already filled cell s-1.
        if (s >= 0 && A[s * W + (j - 1)] && runFillable(s, i)) ok = 1;
      }
      P[i * W + j] = ok;
    }
  }
  if (!S[0]) return { ok: false, forced: null };

  const forced = scratch.forced;
  for (let p = 0; p < n; p++) forced[p] = UNKNOWN;
  for (let p = 0; p < n; p++) {
    let fillable = 0;
    let emptyable = 0;
    // Can cell p be empty? Some split of the clues around p, with p
    // itself empty: unconstrained prefix (it may end with a clue), empty
    // p, free suffix.
    if (canEmpty[p]) {
      for (let j = 0; j <= k; j++) {
        if (P[p * W + j] && S[(p + 1) * W + j]) { emptyable = 1; break; }
      }
    }
    // Can cell p be filled? Some clue covering p, with a real empty
    // separator on both sides of its run (A guarantees the left one).
    if (canFill[p]) {
      for (let j = 0; j < k && !fillable; j++) {
        const c = clue[j];
        const sMin = Math.max(0, p - c + 1);
        const sMax = Math.min(p, n - c);
        for (let s = sMin; s <= sMax; s++) {
          const e = s + c;
          if (!runFillable(s, e)) continue;
          if (!A[s * W + j]) continue;
          if (e === n) {
            if (j + 1 === k) { fillable = 1; break; }
          } else if (canEmpty[e] && S[(e + 1) * W + (j + 1)]) {
            fillable = 1; break;
          }
        }
      }
    }
    if (!fillable && !emptyable) return { ok: false, forced: null };
    if (fillable && !emptyable) forced[p] = FILLED;
    else if (emptyable && !fillable) forced[p] = EMPTY;
  }
  return { ok: true, forced };
}

function makeScratch(maxN, maxK) {
  return {
    fwd: new Uint8Array((maxN + 1) * (maxK + 1)),
    bwd: new Uint8Array((maxN + 1) * (maxK + 1)),
    pre: new Uint8Array((maxN + 1) * (maxK + 1)),
    canFill: new Uint8Array(maxN),
    canEmpty: new Uint8Array(maxN),
    pref: new Int32Array(maxN + 1),
    forced: new Int8Array(maxN),
    line: new Int8Array(maxN),
  };
}

// ------------------------------------------------------------ propagation
//
// A puzzle keeps one grid (Int8Array, row-major). propagate() runs the
// line solver over dirty lines until a fixed point, a contradiction, or
// every cell is known. Returns 'solved' | 'stuck' | 'contradiction'.

function propagate(puz, scratch, seeds) {
  const { width: W, height: H, rows, cols, grid } = puz;
  const line = scratch.line;
  const queue = puz.queue;
  const inQueue = puz.inQueue;
  let head = 0;
  queue.length = 0;
  // seeds: line ids to start from (lines touching cells changed since
  // the parent's fixed point). null means all lines (fresh puzzle).
  // Starting from a small dirty set is what keeps a DFS node's cost
  // proportional to the change, not to the puzzle size.
  if (seeds) {
    for (const id of seeds) { queue.push(id); inQueue[id] = 1; }
  } else {
    for (let i = 0; i < H + W; i++) { queue.push(i); inQueue[i] = 1; }
  }
  let unknown = puz.unknown;
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    let clue;
    if (id < H) {
      clue = rows[id];
      const y = id;
      for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
      // NOTE: scratch.line is maxN long; the solver must see only the
      // line's own cells (a stale tail would corrupt the DP).
      const r = solveLine(clue, line.subarray(0, W), scratch);
      if (!r.ok) return 'contradiction';
      let changed = false;
      for (let x = 0; x < W; x++) {
        const f = r.forced[x];
        if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = f; unknown--; changed = true;
        }
      }
      if (changed) {
        for (let x = 0; x < W; x++) {
          const cid = H + x;
          if (!inQueue[cid]) { queue.push(cid); inQueue[cid] = 1; }
        }
      }
    } else {
      const x = id - H;
      clue = cols[x];
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
      const r = solveLine(clue, line.subarray(0, H), scratch);
      if (!r.ok) return 'contradiction';
      let changed = false;
      for (let y = 0; y < H; y++) {
        const f = r.forced[y];
        if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = f; unknown--; changed = true;
        }
      }
      if (changed) {
        for (let y = 0; y < H; y++) {
          if (!inQueue[y]) { queue.push(y); inQueue[y] = 1; }
        }
      }
    }
  }
  puz.unknown = unknown;
  return unknown === 0 ? 'solved' : 'stuck';
}

function makePuzzle(spec) {
  const { width: W, height: H } = spec;
  return {
    ...spec,
    grid: new Int8Array(W * H).fill(UNKNOWN),
    unknown: W * H,
    queue: [],
    inQueue: new Uint8Array(H + W),
  };
}

// Verify a fully-known grid against every clue (cheap final check).
function gridSatisfies(puz) {
  const { width: W, height: H, rows, cols, grid } = puz;
  const runs = (cells, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(runs(grid.subarray(y * W, y * W + W), W), rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(runs(col, H), cols[x])) return false;
  }
  return true;
}

// ------------------------------------------- placement enumeration (search)
//
// enumeratePlacements(clue, cells, cap): all assignments of the line
// consistent with the known cells, as fresh Int8Arrays, up to cap+1
// entries (cap+1 means "more than cap"). Deterministic order.

function enumeratePlacements(clue, cells, cap, out) {
  const n = cells.length;
  const k = clue.length;
  const cur = new Int8Array(n).fill(EMPTY);
  let count = 0;
  const rec = (ci, pos) => {
    if (count > cap) return;
    if (ci === k) {
      // Rest empty: only valid if no known FILLED remains.
      for (let i = pos; i < n; i++) if (cells[i] === FILLED) return;
      count++;
      if (count <= cap) out.push(Int8Array.from(cur));
      return;
    }
    const c = clue[ci];
    // Earliest start: pos; latest start: leave room for remaining clues.
    let minTail = 0;
    for (let j = ci + 1; j < k; j++) minTail += clue[j] + 1;
    const lastStart = n - c - minTail;
    for (let s = pos; s <= lastStart; s++) {
      if (count > cap) return;
      // Cells [pos, s) must be empty-able.
      let ok = true;
      for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
      if (!ok) break; // a filled cell before s blocks every later start too
      // Run [s, s+c) must be fillable.
      for (let i = s; i < s + c; i++) if (cells[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // Separator after the run (unless last clue at line end).
      const after = s + c;
      if (ci === k - 1) {
        // No separator needed, but cells after must hold no FILLED.
        for (let i = after; i < n; i++) if (cells[i] === FILLED) { ok = false; break; }
        if (!ok) continue;
        for (let i = s; i < s + c; i++) cur[i] = FILLED;
        count++;
        if (count <= cap) out.push(Int8Array.from(cur));
        for (let i = s; i < s + c; i++) cur[i] = EMPTY;
        continue;
      }
      if (after >= n || cells[after] === FILLED) continue;
      for (let i = s; i < s + c; i++) cur[i] = FILLED;
      rec(ci + 1, after + 1);
      for (let i = s; i < s + c; i++) cur[i] = EMPTY;
    }
  };
  rec(0, 0);
  return count;
}

// ------------------------------------------------------------------- search

function solvePuzzle(spec, nodeCap, scratch) {
  const puz = makePuzzle(spec);
  const state = { nodes: 0, cap: nodeCap };
  const solved = dfs(puz, state, scratch, null);
  return { grid: solved ? solved.grid : null, nodes: state.nodes };
}

function dfs(puz, state, scratch, seeds) {
  if (state.nodes >= state.cap) return null;
  state.nodes++;
  const status = propagate(puz, scratch, seeds);
  if (process.env.NONOGRAM_LOG === '1' && state.nodes <= 12) {
    console.error(`  dfs node=${state.nodes} status=${status} unknown=${puz.unknown}`);
  }
  if (status === 'contradiction') return null;
  if (status === 'solved') return gridSatisfies(puz) ? puz : null;

  const { width: W, height: H, rows, cols, grid } = puz;
  const line = scratch.line;
  // Choose the branching line: fewest placements in [2, 64] wins; the
  // least-unknown line is the single-cell fallback when no line qualifies.
  let bestPlace = null; // { isRow, index, placements, count }
  let bestFallback = null; // { isRow, index, unk }
  const consider = (isRow, index, clue, n, extract) => {
    for (let i = 0; i < n; i++) line[i] = extract(i);
    let unk = 0;
    for (let i = 0; i < n; i++) if (line[i] === UNKNOWN) unk++;
    if (unk === 0) return;
    if (!bestFallback || unk < bestFallback.unk) bestFallback = { isRow, index, unk };
    const placements = [];
    const count = enumeratePlacements(clue, line.subarray(0, n), 64, placements);
    if (count >= 2 && count <= 64 && (!bestPlace || count < bestPlace.count)) {
      bestPlace = { isRow, index, placements, count };
    }
  };
  for (let y = 0; y < H; y++) {
    consider(true, y, rows[y], W, (x) => grid[y * W + x]);
  }
  for (let x = 0; x < W; x++) {
    consider(false, x, cols[x], H, (y) => grid[y * W + x]);
  }
  if (bestPlace) {
    const { isRow, index, placements } = bestPlace;
    if (process.env.NONOGRAM_LOG === '1' && state.nodes <= 12) {
      console.error(`  branch ${isRow ? 'row' : 'col'} ${index} placements=${placements.length} count=${bestPlace.count}`);
    }
    for (const placement of placements) {
      if (state.nodes >= state.cap) return null;
      const child = clonePuzzle(puz);
      const seeds = [];
      if (isRow) {
        for (let x = 0; x < W; x++) {
          if (child.grid[index * W + x] === UNKNOWN) {
            child.grid[index * W + x] = placement[x];
            child.unknown--;
            seeds.push(H + x);
          }
        }
      } else {
        for (let y = 0; y < H; y++) {
          if (child.grid[y * W + index] === UNKNOWN) {
            child.grid[y * W + index] = placement[y];
            child.unknown--;
            seeds.push(y);
          }
        }
      }
      const r = dfs(child, state, scratch, seeds);
      if (r) return r;
    }
    return null;
  }
  // Fallback: single-cell branch on the least-unknown line.
  const fb = bestFallback;
  if (!fb) return null; // no unknown cells but not solved: contradiction
  let cell = -1;
  if (fb.isRow) {
    for (let x = 0; x < W; x++) if (grid[fb.index * W + x] === UNKNOWN) { cell = fb.index * W + x; break; }
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + fb.index] === UNKNOWN) { cell = y * W + fb.index; break; }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (state.nodes >= state.cap) return null;
    const child = clonePuzzle(puz);
    child.grid[cell] = v;
    child.unknown--;
    const r = dfs(child, state, scratch, [Math.floor(cell / W), H + (cell % W)]);
    if (r) return r;
  }
  return null;
}

function clonePuzzle(puz) {
  return {
    ...puz,
    grid: Int8Array.from(puz.grid),
    queue: [],
    inQueue: new Uint8Array(puz.height + puz.width),
  };
}

// -------------------------------------------------------------------- driver

// Node budget per puzzle, by cell count. The 60 s wall is shared by the
// whole set, so the caps are set from measured nodes/sec on this VM
// (small ~1 ms/node, mid ~2-5 ms/node, large ~13-26 ms/node and rising
// with depth): worst case the whole set costs ~20 s locally, about a
// third of the wall, leaving room for a harder scored set and a slower
// grader CPU. Every cap is a node count, never a clock reading, so two
// executions produce identical bytes. The large tier is capped low
// because it does not solve at any affordable cap on practice (unsolved
// at 2000 nodes); the budget goes to the mid tier, which does solve.
function nodeCapFor(cells) {
  if (cells <= 900) return 20000; // up to ~30x30: solves in a few nodes
  if (cells <= 2600) return 1200; // up to ~50x50: solves in ~170 nodes
  return 100; // 60-70 a side: time bound only
}

function solveSet(inputDir, outputDir) {
  const ids = readdirSync(inputDir)
    .filter((d) => /^i\d{3}$/.test(d))
    .sort();
  const specs = ids.map((id) => ({ id, spec: readPuzzle(inputDir, id) }));
  // Smallest first: bank the cheap puzzles before the big ones eat the
  // shared wall budget.
  specs.sort((a, b) => a.spec.width * a.spec.height - b.spec.width * b.spec.height);
  let maxSide = 0;
  let maxK = 0;
  for (const { spec } of specs) {
    maxSide = Math.max(maxSide, spec.width, spec.height);
    for (const c of [...spec.rows, ...spec.cols]) maxK = Math.max(maxK, c.length);
  }
  const scratch = makeScratch(maxSide, maxK);
  const log = process.env.NONOGRAM_LOG === '1';
  for (const { id, spec } of specs) {
    const cells = spec.width * spec.height;
    const cap = nodeCapFor(cells);
    const started = log ? Date.now() : 0;
    const { grid, nodes } = solvePuzzle(spec, cap, scratch);
    if (log) console.error(`${id} ${spec.width}x${spec.height} nodes=${nodes} solved=${grid ? 'yes' : 'no'} ms=${Date.now() - started}`);
    mkdirSync(join(outputDir, id), { recursive: true });
    let text;
    if (grid) {
      text = gridToText(grid, spec.width, spec.height);
    } else {
      // Unfinished: emit the propagated partial grid with unknowns as
      // empty. Format-valid (keeps "passed"), scores 0 on this puzzle.
      const puz = makePuzzle(spec);
      propagate(puz, scratch, null);
      text = gridToText(puz.grid, spec.width, spec.height);
    }
    writeFileSync(join(outputDir, id, 'solution.txt'), text, 'utf8');
  }
}

function gridToText(grid, w, h) {
  const lines = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ------------------------------------------------------------------ selftest
//
// Differential test: the DP line solver against brute-force placement
// enumeration on small random lines, plus an exhaustive check that the
// full solver finds a solution exactly when one exists on tiny boards.
// Run: node main.ts --selftest

function bruteForceLine(clue, cells) {
  const n = cells.length;
  const placements = [];
  const rec = (ci, pos, cur) => {
    if (ci === clue.length) {
      for (let i = pos; i < n; i++) if (cells[i] === FILLED) return;
      placements.push(Int8Array.from(cur));
      return;
    }
    const c = clue[ci];
    let minTail = 0;
    for (let j = ci + 1; j < clue.length; j++) minTail += clue[j] + 1;
    for (let s = pos; s + c + minTail <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
      if (!ok) break;
      for (let i = s; i < s + c; i++) if (cells[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      const after = s + c;
      if (ci === clue.length - 1) {
        for (let i = after; i < n; i++) if (cells[i] === FILLED) { ok = false; break; }
        if (!ok) continue;
        for (let i = s; i < s + c; i++) cur[i] = FILLED;
        placements.push(Int8Array.from(cur));
        for (let i = s; i < s + c; i++) cur[i] = EMPTY;
        continue;
      }
      if (after >= n || cells[after] === FILLED) continue;
      for (let i = s; i < s + c; i++) cur[i] = FILLED;
      rec(ci + 1, after + 1, cur);
      for (let i = s; i < s + c; i++) cur[i] = EMPTY;
    }
  };
  rec(0, 0, new Int8Array(n).fill(EMPTY));
  if (placements.length === 0) return { ok: false, forced: null };
  const forced = new Int8Array(n).fill(UNKNOWN);
  for (let p = 0; p < n; p++) {
    const allFilled = placements.every((pl) => pl[p] === FILLED);
    const allEmpty = placements.every((pl) => pl[p] === EMPTY);
    if (allFilled) forced[p] = FILLED;
    else if (allEmpty) forced[p] = EMPTY;
  }
  return { ok: true, forced };
}

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function selftest() {
  const rng = mulberry32(20261203);
  const scratch = makeScratch(12, 12);
  let checked = 0;
  for (let trial = 0; trial < 4000; trial++) {
    const n = 1 + Math.floor(rng() * 11);
    const k = Math.floor(rng() * 4);
    const clue = [];
    let remaining = n;
    for (let j = 0; j < k; j++) {
      const maxLen = Math.max(1, remaining - (k - j - 1) * 2);
      const c = 1 + Math.floor(rng() * maxLen);
      clue.push(c);
      remaining -= c + 1;
      if (remaining < 0) break;
    }
    const cells = new Int8Array(n);
    for (let i = 0; i < n; i++) {
      const r = rng();
      cells[i] = r < 0.25 ? FILLED : r < 0.5 ? EMPTY : UNKNOWN;
    }
    const got = solveLine(clue, cells, scratch);
    const want = bruteForceLine(clue, cells);
    if (got.ok !== want.ok) {
      throw new Error(`line ok mismatch trial ${trial}: clue=${clue} cells=${[...cells]} got=${got.ok} want=${want.ok}`);
    }
    if (got.ok) {
      for (let i = 0; i < n; i++) {
        if (got.forced[i] !== want.forced[i]) {
          throw new Error(`line forced mismatch trial ${trial} cell ${i}: clue=${clue} cells=${[...cells]} got=${got.forced[i]} want=${want.forced[i]}`);
        }
      }
    }
    checked++;
  }
  // Tiny-board exhaustive check: solver finds a solution iff one exists.
  for (let trial = 0; trial < 60; trial++) {
    const w = 4, h = 4;
    const planted = new Int8Array(w * h);
    for (let i = 0; i < w * h; i++) planted[i] = rng() < 0.5 ? FILLED : EMPTY;
    const runs = (arr) => {
      const out = [];
      let run = 0;
      for (const v of arr) {
        if (v === FILLED) run++;
        else if (run) { out.push(run); run = 0; }
      }
      if (run) out.push(run);
      return out;
    };
    const rows = [], cols = [];
    for (let y = 0; y < h; y++) rows.push(runs(planted.subarray(y * w, y * w + w)));
    for (let x = 0; x < w; x++) {
      const col = new Int8Array(h);
      for (let y = 0; y < h; y++) col[y] = planted[y * w + x];
      cols.push(runs(col));
    }
    const spec = { width: w, height: h, rows, cols };
    const { grid } = solvePuzzle(spec, 50000, makeScratch(w, 1 + Math.max(...rows.concat(cols).map((c) => c.length))));
    if (!grid) throw new Error(`tiny board ${trial}: solver found nothing, planted grid exists`);
    const puz = { ...spec, grid };
    if (!gridSatisfies(puz)) throw new Error(`tiny board ${trial}: returned grid violates clues`);
  }
  console.log(`selftest ok: ${checked} random lines + 60 tiny boards`);
}

// ---------------------------------------------------------------------- main

if (process.argv.includes('--selftest')) {
  selftest();
} else {
  solveSet(INPUT_DIR, OUTPUT_DIR);
}
