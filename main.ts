// Nonogram solver — written from scratch for nonogram-solver-01-run-20261202.
//
// Design (first principles):
//   * Grid: Int8Array, -1 unknown / 0 empty / 1 filled.
//   * Line solver: exact forward/backward DP over block placements. For a line
//     of length n with blocks b[0..k-1] and known cells, we compute
//       A[i][j] = first j blocks fit in cells [0..i) with cell i-1 empty (or i==0)
//       B[i][j] = first j blocks fit in cells [0..i) with block j-1 ending at i-1
//       S[i][j] = blocks j..k-1 fit in cells [i..n) given cell i-1 is empty (or i==0)
//     From these, a cell is forced filled iff some block can cover it in a
//     consistent placement and it cannot be empty in any consistent placement
//     (and vice versa). The same pass counts placements (capped), which drives
//     branch-line choice.
//   * Propagation: dirty-row/col queue to a fixed point.
//   * Search: when propagation stalls, branch on the line with the fewest
//     placements > 1, enumerating its placements in lexicographic order
//     (leftmost block starts first) and recursing with propagation after each.
//   * Determinism: NO clock, NO Math.random, NO environment variation. All
//     budgets are deterministic work counters (line-solve calls, search nodes).
//     The same input always produces the same bytes.
//   * If a budget is exhausted, the puzzle still gets a complete valid-format
//     grid (propagation result, unknowns filled '.'), so it stays "answered".
//
// Plain JavaScript in a .ts file (no TS-only syntax), Node 22 runs it directly.

import { readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- deterministic work budgets (tuned against the practice set) ----
// Global cap on line-solve calls across the whole 10-puzzle set.
// Per-puzzle caps, so one hard puzzle cannot eat the whole set budget.
// Calibrated so the full 10-puzzle run stays well under the 60s wall even
// on a slower grader CPU: the six smaller puzzles solve in ~100k solves.
// The 60-70 tier is nearly unconstrained (line solving forces ~2 cells,
// the root probe ~1 of ~4,000 unknowns) and does not solve even at 3M
// solves, so it gets a much smaller cap: it fails fast instead of burning
// the wall on a hopeless search. The threshold sits between the tiers
// (40-50 tops out at 50x50=2,500 cells; 60-70 starts at 60x60=3,600).
const GLOBAL_LINE_SOLVE_CAP = 800000;
const PER_PUZZLE_LINE_SOLVE_CAP = 175000;
const BIG_PUZZLE_LINE_SOLVE_CAP = 60000;
const BIG_PUZZLE_CELLS = 3000;
const PER_PUZZLE_NODE_CAP = 200000;
// Placement counts are capped at this (only used to pick the branch line).
const COUNT_CAP = 1000000;

let globalLineSolves = 0;

// ---------------------------------------------------------------------
// Line solver factory. Scratch arrays are reused across calls (the solver
// is never re-entered while a call is in flight).
// ---------------------------------------------------------------------
export function createLineSolver(maxN, maxK, lineSolveCap = PER_PUZZLE_LINE_SOLVE_CAP) {
  const stride = maxK + 1;
  const SZ = (maxN + 1) * stride;
  const A = new Uint8Array(SZ);
  const B = new Uint8Array(SZ);
  const S = new Uint8Array(SZ);
  const wA = new Int32Array(SZ);
  const wB = new Int32Array(SZ);
  const ps0 = new Int32Array(maxN + 1); // prefix count of known-empty cells
  const ps1 = new Int32Array(maxN + 1); // prefix count of known-filled cells
  const fillable = new Uint8Array(maxN);
  const emptyable = new Uint8Array(maxN);
  const fdiff = new Int32Array(maxN + 1); // difference array for fillable
  let localSolves = 0;

  // Solve one line.
  //   n: line length; blocks: block lengths; known: Int8Array(n) of -1/0/1.
  //   forced: Int8Array(n) output, -1 = not forced, else 0/1.
  // Returns { status: 0 ok | 1 contradiction | 2 budget, count: placements }.
  function solve(n, blocks, known, forced) {
    localSolves++;
    globalLineSolves++;
    if (globalLineSolves > GLOBAL_LINE_SOLVE_CAP || localSolves > lineSolveCap) {
      return { status: 2, count: 0 };
    }
    const k = blocks.length;
    // No full-array fills: every DP cell below is assigned unconditionally,
    // so only the two boundary rows need explicit values (O(k), not O(n*k)).
    // Row 0: A[0]=1, wA[0]=1 (empty prefix fits zero blocks); the rest 0.
    // Row n of S: S[n][k]=1 (no blocks left to place); the rest 0.
    const nS0 = n * stride;
    for (let j = 0; j <= k; j++) {
      A[j] = 0; B[j] = 0; wA[j] = 0; wB[j] = 0;
      S[nS0 + j] = 0;
    }
    A[0] = 1;
    wA[0] = 1;
    S[nS0 + k] = 1;
    // fillable is fully assigned by the difference-array prefix sum below.
    emptyable.fill(0, 0, n);
    ps0[0] = 0;
    ps1[0] = 0;
    for (let i = 0; i < n; i++) {
      ps0[i + 1] = ps0[i] + (known[i] === 0 ? 1 : 0);
      ps1[i + 1] = ps1[i] + (known[i] === 1 ? 1 : 0);
    }

    // Forward DP. Every cell is written on both branches, so no fill is
    // needed: a cell that cannot be reached stays 0 by assignment.
    for (let i = 1; i <= n; i++) {
      const ki = known[i - 1];
      const iS = i * stride;
      const imS = (i - 1) * stride;
      for (let j = 0; j <= k; j++) {
        if (ki !== 1) {
          A[iS + j] = A[imS + j] | B[imS + j];
          const w = wA[imS + j] + wB[imS + j];
          wA[iS + j] = w > COUNT_CAP ? COUNT_CAP : w;
        } else {
          A[iS + j] = 0;
          wA[iS + j] = 0;
        }
        if (j >= 1) {
          const b = blocks[j - 1];
          if (i >= b && ps0[i] - ps0[i - b] === 0) {
            B[iS + j] = A[(i - b) * stride + (j - 1)];
            wB[iS + j] = wA[(i - b) * stride + (j - 1)];
          } else {
            B[iS + j] = 0;
            wB[iS + j] = 0;
          }
        } else {
          B[iS + j] = 0;
          wB[iS + j] = 0;
        }
      }
    }
    const nS = n * stride;
    if (!A[nS + k] && !B[nS + k]) return { status: 1, count: 0 };
    let count = wA[nS + k] + wB[nS + k];
    if (count > COUNT_CAP) count = COUNT_CAP;

    // Backward DP (row n of S was set in the boundary init above; every
    // cell here is assigned unconditionally, so no fill is needed).
    for (let i = n - 1; i >= 0; i--) {
      const iS = i * stride;
      const ipS = (i + 1) * stride;
      for (let j = k; j >= 0; j--) {
        let v = 0;
        if (known[i] !== 1 && S[ipS + j]) v = 1;
        if (j < k) {
          const b = blocks[j];
          if (i + b <= n && ps0[i + b] - ps0[i] === 0) {
            if (i + b === n) {
              if (j + 1 === k) v = 1;
            } else if (known[i + b] !== 1 && S[(i + b + 1) * stride + (j + 1)]) {
              v = 1;
            }
          }
        }
        S[iS + j] = v;
      }
    }

    // Which cells can be filled: union over blocks and valid starts.
    // Difference array: mark [s,e) per valid start, then one prefix sum
    // (O(k*n) instead of O(k*n*b) for re-marking every block cell).
    fdiff.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const b = blocks[j];
      for (let s = 0; s <= n - b; s++) {
        if (ps0[s + b] - ps0[s] !== 0) continue;
        if (!A[s * stride + j]) continue;
        const e = s + b;
        // S[e+1][j+1] assumes the separator cell e is empty: verify it.
        if (e !== n && (known[e] === 1 || !S[(e + 1) * stride + (j + 1)])) continue;
        if (e === n && j + 1 !== k) continue;
        fdiff[s]++;
        fdiff[e]--;
      }
    }
    let run = 0;
    for (let p = 0; p < n; p++) {
      run += fdiff[p];
      fillable[p] = run > 0 ? 1 : 0;
    }
    // Which cells can be empty. The prefix before p may end with cell p-1
    // empty (A) or with block j-1 ending exactly at p-1 (B); either way
    // cell p itself is the separator and must be empty.
    for (let p = 0; p < n; p++) {
      if (known[p] === 1) continue;
      for (let j = 0; j <= k; j++) {
        if ((A[p * stride + j] || B[p * stride + j]) && S[(p + 1) * stride + j]) {
          emptyable[p] = 1;
          break;
        }
      }
    }
    for (let p = 0; p < n; p++) {
      const f = fillable[p];
      const e = emptyable[p];
      if (!f && !e) return { status: 1, count: 0 };
      forced[p] = f && !e ? 1 : !f && e ? 0 : -1;
    }
    return { status: 0, count };
  }

  return { solve };
}

// ---------------------------------------------------------------------
// Puzzle parsing.
// ---------------------------------------------------------------------
export function parsePuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const parts = lines[0].trim().split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const clue = (l) => {
    const t = l.trim();
    return t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

// ---------------------------------------------------------------------
// Solve one puzzle. Returns an Int8Array grid (W*H, -1/0/1).
// ---------------------------------------------------------------------
function solvePuzzle(puz) {
  const { W, H, rows, cols } = puz;
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const cl of rows) if (cl.length > maxK) maxK = cl.length;
  for (const cl of cols) if (cl.length > maxK) maxK = cl.length;
  const ls = createLineSolver(maxN, maxK, W * H > BIG_PUZZLE_CELLS ? BIG_PUZZLE_LINE_SOLVE_CAP : PER_PUZZLE_LINE_SOLVE_CAP);
  const known = new Int8Array(maxN);
  const forced = new Int8Array(maxN);
  const rowCount = new Int32Array(H);
  const colCount = new Int32Array(W);
  let grid = new Int8Array(W * H).fill(-1);
  let nodes = 0;

  // Propagate to a fixed point, starting from the given dirty lines
  // (null = all lines dirty, for a fresh grid).
  // Returns 0 stalled (unknowns may remain), 1 contradiction, 2 budget, 3 solved.
  function propagate(initRows, initCols) {
    const rowQ = [];
    const colQ = [];
    const rowInQ = new Uint8Array(H);
    const colInQ = new Uint8Array(W);
    if (initRows === null) {
      for (let r = 0; r < H; r++) { rowQ.push(r); rowInQ[r] = 1; }
      for (let c = 0; c < W; c++) { colQ.push(c); colInQ[c] = 1; }
    } else {
      for (const r of initRows) { if (!rowInQ[r]) { rowQ.push(r); rowInQ[r] = 1; } }
      for (const c of initCols) { if (!colInQ[c]) { colQ.push(c); colInQ[c] = 1; } }
    }
    let rq = 0;
    let cq = 0;
    while (rq < rowQ.length || cq < colQ.length) {
      while (rq < rowQ.length) {
        const r = rowQ[rq++];
        rowInQ[r] = 0;
        const base = r * W;
        for (let c = 0; c < W; c++) known[c] = grid[base + c];
        const res = ls.solve(W, rows[r], known, forced);
        if (res.status !== 0) return res.status === 1 ? 1 : 2;
        rowCount[r] = res.count;
        for (let c = 0; c < W; c++) {
          if (forced[c] >= 0 && grid[base + c] === -1) {
            grid[base + c] = forced[c];
            if (!colInQ[c]) { colInQ[c] = 1; colQ.push(c); }
          }
        }
      }
      while (cq < colQ.length) {
        const c = colQ[cq++];
        colInQ[c] = 0;
        for (let r = 0; r < H; r++) known[r] = grid[r * W + c];
        const res = ls.solve(H, cols[c], known, forced);
        if (res.status !== 0) return res.status === 1 ? 1 : 2;
        colCount[c] = res.count;
        for (let r = 0; r < H; r++) {
          if (forced[r] >= 0 && grid[r * W + c] === -1) {
            grid[r * W + c] = forced[r];
            if (!rowInQ[r]) { rowInQ[r] = 1; rowQ.push(r); }
          }
        }
      }
    }
    for (let i = 0; i < W * H; i++) if (grid[i] === -1) return 0;
    return 3;
  }

  // Enumerate placements of one line (blocks, current known cells) in
  // lexicographic order of block starts. onPlacement(starts) returns
  // 0 continue, 1 stop (solved), 2 stop (budget). Returns that code, or 0
  // when all placements were tried. Iterative (explicit stack) so deep
  // search trees cannot overflow the JS call stack.
  function enumeratePlacements(n, blocks, knownLine, onPlacement) {
    const k = blocks.length;
    if (k === 0) {
      // Single placement: all empty. Only reachable if line is already forced.
      return onPlacement(new Int32Array(0));
    }
    const suf = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) suf[j] = suf[j + 1] + blocks[j] + 1;
    const ps0e = new Int32Array(n + 1);
    const ps1e = new Int32Array(n + 1);
    for (let i = 0; i < n; i++) {
      ps0e[i + 1] = ps0e[i] + (knownLine[i] === 0 ? 1 : 0);
      ps1e[i + 1] = ps1e[i] + (knownLine[i] === 1 ? 1 : 0);
    }
    const starts = new Int32Array(k);
    const nextS = new Int32Array(k);
    const minS = new Int32Array(k);
    let stopCode = 0;
    let j = 0;
    minS[0] = 0;
    nextS[0] = 0;
    while (j >= 0) {
      const b = blocks[j];
      const maxStart = n - (suf[j] - 1);
      let s = -1;
      while (nextS[j] <= maxStart) {
        const st = nextS[j]++;
        if (ps0e[st + b] - ps0e[st] !== 0) continue;
        if (ps1e[st] - ps1e[minS[j]] !== 0) continue; // gap must hold no filled cell
        if (j === k - 1 && ps1e[n] - ps1e[st + b] !== 0) continue; // trailing gap
        s = st;
        break;
      }
      if (s === -1) { j--; continue; } // no start for this block: backtrack
      starts[j] = s;
      if (j === k - 1) {
        stopCode = onPlacement(starts);
        if (stopCode !== 0) return stopCode;
      } else {
        j++;
        minS[j] = s + b + 1;
        nextS[j] = minS[j];
      }
    }
    return stopCode;
  }

  function applyPlacement(g, isRow, idx, blocks, starts) {
    if (isRow) {
      const base = idx * W;
      for (let c = 0; c < W; c++) g[base + c] = 0;
      for (let j = 0; j < blocks.length; j++) {
        const s = starts[j];
        for (let p = s; p < s + blocks[j]; p++) g[base + p] = 1;
      }
    } else {
      for (let r = 0; r < H; r++) g[r * W + idx] = 0;
      for (let j = 0; j < blocks.length; j++) {
        const s = starts[j];
        for (let p = s; p < s + blocks[j]; p++) g[p * W + idx] = 1;
      }
    }
  }

  // Probe a list of cells: for each unknown cell, try both values with full
  // propagation. If one value contradicts, the cell is forced to the other
  // value. Passes repeat until a pass forces nothing. The grid is left at a
  // propagation fixed point.
  // Returns { status: 0 done | 1 contradiction | 2 budget | 3 solved,
  //           forced: whether any cell was forced }.
  // allowance caps the extra line solves this call may spend.
  function probeCells(cells, allowance) {
    const startSolves = globalLineSolves;
    let forcedAny = false;
    for (;;) {
      let forcedThisPass = false;
      for (let ci = 0; ci < cells.length; ci++) {
        const r = cells[ci][0];
        const c = cells[ci][1];
        if (grid[r * W + c] !== -1) continue;
        if (globalLineSolves - startSolves > allowance) {
          return { status: 0, forced: forcedAny };
        }
        for (let v = 1; v >= 0; v--) {
          const saved = grid;
          const g2 = grid.slice();
          g2[r * W + c] = v;
          grid = g2;
          const pr = propagate([r], [c]);
          grid = saved;
          if (pr === 1) {
            grid[r * W + c] = 1 - v;
            const pr2 = propagate([r], [c]);
            if (pr2 === 1) return { status: 1, forced: true };
            if (pr2 === 3) return { status: 3, forced: true };
            if (pr2 === 2) return { status: 2, forced: true };
            forcedAny = true;
            forcedThisPass = true;
            break;
          }
          if (pr === 3) { grid = g2; return { status: 3, forced: true }; }
          if (pr === 2) return { status: 2, forced: forcedAny };
        }
      }
      if (!forcedThisPass) break;
    }
    return { status: 0, forced: forcedAny };
  }

  function unknownCellsOfLine(isRow, idx) {
    const cells = [];
    if (isRow) {
      const base = idx * W;
      for (let c = 0; c < W; c++) if (grid[base + c] === -1) cells.push([idx, c]);
    } else {
      for (let r = 0; r < H; r++) if (grid[r * W + idx] === -1) cells.push([r, idx]);
    }
    return cells;
  }

  function allUnknownCells() {
    const cells = [];
    for (let i = 0; i < W * H; i++) {
      if (grid[i] === -1) cells.push([Math.floor(i / W), i % W]);
    }
    return cells;
  }

  // Returns 0 solved, 1 exhausted, 2 budget. dirtyRows/dirtyCols describe
  // which lines changed since the parent node's fixed point (null = all).
  // depth is capped: past MAX_DEPTH the subtree is abandoned (backtrack),
  // which also bounds the JS call stack on pathological descents.
  function search(dirtyRows, dirtyCols, depth) {
    nodes++;
    if (nodes > PER_PUZZLE_NODE_CAP) return 2;
    if (depth > 1200) return 1;
    const pr = propagate(dirtyRows, dirtyCols);
    if (pr === 3) return 0;
    if (pr === 1) return 1;
    if (pr === 2) return 2;
    // Stalled. At the root, probe every unknown cell once: for a
    // (near-)unique puzzle this often collapses the search outright.
    if (depth === 0) {
      const probe = probeCells(allUnknownCells(), 200000);
      if (probe.status === 3) return 0;
      if (probe.status === 1) return 1;
      if (probe.status === 2) return 2;
      if (probe.forced) return search([], [], depth);
    }
    // Stalled: pick the line with the fewest placements > 1. Before
    // branching on a line with many placements, probe its unknown cells:
    // a probe contradiction forces cells propagation alone missed, which
    // keeps the search shallow. Probing repeats (re-picking the line) while
    // it forces cells, bounded by a per-node probe budget.
    // NOTE: placement counts go stale for a line a placement branch just
    // fully set (it is never re-solved, so its count stays >1), so the pick
    // must only consider lines that still hold an unknown cell, checked
    // against the grid itself.
    let bestIsRow = true;
    let bestIdx = -1;
    let bestCount = 0;
    const probeStartSolves = globalLineSolves;
    let probedKey = '';
    for (;;) {
      bestIdx = -1;
      bestCount = 0;
      for (let r = 0; r < H; r++) {
        if (rowCount[r] <= 1) continue;
        let hasUnknown = false;
        const base = r * W;
        for (let c = 0; c < W; c++) { if (grid[base + c] === -1) { hasUnknown = true; break; } }
        if (!hasUnknown) continue;
        if (bestIdx === -1 || rowCount[r] < bestCount) {
          bestIsRow = true; bestIdx = r; bestCount = rowCount[r];
        }
      }
      for (let c = 0; c < W; c++) {
        if (colCount[c] <= 1) continue;
        let hasUnknown = false;
        for (let r = 0; r < H; r++) { if (grid[r * W + c] === -1) { hasUnknown = true; break; } }
        if (!hasUnknown) continue;
        if (bestIdx === -1 || colCount[c] < bestCount) {
          bestIsRow = false; bestIdx = c; bestCount = colCount[c];
        }
      }
      if (bestIdx === -1) {
        // No line reports >1 placements but unknowns remain: fall back to the
        // first line with an unknown cell (defensive; should not happen).
        for (let r = 0; r < H && bestIdx === -1; r++) {
          for (let c = 0; c < W; c++) {
            if (grid[r * W + c] === -1) { bestIsRow = true; bestIdx = r; break; }
          }
        }
        if (bestIdx === -1) return 0; // no unknowns after all
        break;
      }
      if (bestCount <= 8) break; // few placements: branch on them directly
      const key = (bestIsRow ? 'r' : 'c') + bestIdx;
      if (key === probedKey) break; // already probed this line at this state
      if (globalLineSolves - probeStartSolves > 60000) break; // node probe budget
      probedKey = key;
      const probe = probeCells(unknownCellsOfLine(bestIsRow, bestIdx), 20000);
      if (probe.status === 3) return 0;
      if (probe.status === 1) return 1;
      if (probe.status === 2) return 2;
      if (!probe.forced) break; // probing found nothing: branch now
      // Probing forced cells; the grid is at a fixed point: re-pick.
    }
    const n = bestIsRow ? W : H;
    const blocks = bestIsRow ? rows[bestIdx] : cols[bestIdx];
    const knownLine = new Int8Array(n);
    if (bestIsRow) {
      const base = bestIdx * W;
      for (let c = 0; c < W; c++) knownLine[c] = grid[base + c];
    } else {
      for (let r = 0; r < H; r++) knownLine[r] = grid[r * W + bestIdx];
    }
    if (bestCount > 8) {
      // Too many placements to enumerate: binary branch on one unknown cell
      // of the branch line, the one whose crossing line is most constrained
      // (smallest placement count), so propagation bites hardest.
      let cellR = -1;
      let cellC = -1;
      let cellScore = Infinity;
      if (bestIsRow) {
        const r = bestIdx;
        for (let c = 0; c < W; c++) {
          if (grid[r * W + c] === -1) {
            const sc = bestCount * colCount[c];
            if (sc < cellScore) { cellScore = sc; cellR = r; cellC = c; }
          }
        }
      } else {
        const c = bestIdx;
        for (let r = 0; r < H; r++) {
          if (grid[r * W + c] === -1) {
            const sc = rowCount[r] * bestCount;
            if (sc < cellScore) { cellScore = sc; cellR = r; cellC = c; }
          }
        }
      }
      if (cellR === -1) return 1; // no unknown cell on the branch line
      for (let v = 1; v >= 0; v--) {
        const saved = grid;
        const g2 = grid.slice();
        g2[cellR * W + cellC] = v;
        grid = g2;
        const r = search([cellR], [cellC], depth + 1);
        if (r === 0) return 0;
        grid = saved;
        if (r === 2) return 2;
      }
      return 1;
    }
    const code = enumeratePlacements(n, blocks, knownLine, (starts) => {
      const saved = grid;
      const g2 = grid.slice();
      applyPlacement(g2, bestIsRow, bestIdx, blocks, starts);
      grid = g2;
      // The branch line itself is now fully set; only its crossing lines
      // can change.
      let dr = null;
      let dc = null;
      if (bestIsRow) {
        dr = [];
        dc = [];
        for (let c = 0; c < W; c++) dc.push(c);
      } else {
        dr = [];
        dc = [];
        for (let r = 0; r < H; r++) dr.push(r);
      }
      const r = search(dr, dc, depth + 1);
      if (r === 0) return 1; // solved: keep grid = g2
      grid = saved;
      return r === 2 ? 2 : 0;
    });
    if (code === 1) return 0;
    if (code === 2) return 2;
    return 1;
  }

  const result = search(null, null, 0);
  if (result !== 0) {
    // Budget exhausted or (unexpectedly) search failed: re-propagate from a
    // clean slate so the fallback grid is at least fully line-consistent
    // where propagation can prove it. Deterministic: same input, same grid.
    grid = new Int8Array(W * H).fill(-1);
    propagate(null, null);
  }
  return grid;
}

// ---------------------------------------------------------------------
// Driver: i001..i010 in order, one shared global work budget.
// ---------------------------------------------------------------------
function main() {
  for (let k = 1; k <= 10; k++) {
    const id = 'i' + String(k).padStart(3, '0');
    let puz = null;
    try {
      puz = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    } catch {
      puz = null;
    }
    const outDir = join(OUTPUT_DIR, id);
    mkdirSync(outDir, { recursive: true });
    if (puz === null) continue; // no input: nothing we can answer with
    const grid = solvePuzzle(puz);
    const lines = [];
    for (let r = 0; r < puz.H; r++) {
      let s = '';
      const base = r * puz.W;
      for (let c = 0; c < puz.W; c++) s += grid[base + c] === 1 ? '#' : '.';
      lines.push(s);
    }
    writeFileSync(join(outDir, 'solution.txt'), lines.join('\n') + '\n');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main();
}
