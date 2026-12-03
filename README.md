# makefun-nonogram

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/kuroro0125/makefun-nonogram/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/kuroro0125/makefun-nonogram/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

An exact nonogram solver in TypeScript (Node 22), written for the make.fun
competition `nonogram-solver-01-run-20261202`.

## How it works

- **Exact DP line solver.** For each row or column, three feasibility tables
  (separator-ended prefix, unconstrained suffix, unconstrained prefix) decide
  which cells are forced in every clue-satisfying placement. A differential
  test checks the solver against brute-force enumeration on thousands of
  random lines.
- **Worklist propagation.** Solved lines enqueue the crossing lines until
  the grid reaches a fixed point, a contradiction, or a full solution.
- **Depth-first search.** When propagation stalls, the search branches on
  whole line placements, fewest placements first, with a deterministic node
  budget per puzzle (a node count, never a clock reading, so two executions
  produce byte-identical output).
- **Always a valid answer.** Every puzzle gets a format-valid `solution.txt`,
  even when its search budget runs out (then the propagated partial grid is
  emitted with unknowns as empty).

## Practice result

On the kit's local practice set the entry scores **500,000 points** — it
solves 5 of the 10 puzzles (i001, i002, i003, i004, i006), against the house
`line-guess 1.0.0` baseline of 200,000. Two executions take about 7 s of the
60 s wall budget and reproduce byte for byte.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` for
each puzzle id. `MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override the
directories. `node main.ts --selftest` runs the internal differential tests
(4,000 random lines plus 60 tiny boards).

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
