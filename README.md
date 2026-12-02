# Nonogram Solver — make.fun bounty

[![Competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/m1651/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/m1651/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for the [make.fun nonogram-solver-01-run-20261202 bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program answers 10 puzzles in a single run, inside a 60-second wall budget.

## How it works

`main.ts` (plain JavaScript in a `.ts` file, no dependencies, runs under Node 22) solves each puzzle with:

- **Exact DP line solver** — forward/backward dynamic programming over block placements finds every cell forced filled or forced empty on a line, and counts consistent placements (capped).
- **Constraint propagation** — a dirty-queue loop drives rows and columns to a fixed point, detecting contradictions early.
- **Placement-branching search** — when propagation stalls, the line with the fewest consistent placements is branched on, trying each placement in deterministic order with full propagation after each step; above a placement-count threshold it falls back to binary cell branching, plus probing at the root.
- **Deterministic work budget** — the search is capped by counters (line solves / search nodes), never by the clock, so two executions produce byte-identical output. If the budget is exhausted on a puzzle, a complete valid-format grid is still written for it.

## Practice-set result

Scored with the kit scorer on the practice set: **600,000** — i001–i006 solved (1,000,000 each), i007–i010 (the 60–70 tier) answered in format but unsolved, total wall ~26 s, two runs byte-identical.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=../nonogram-20261202-kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
