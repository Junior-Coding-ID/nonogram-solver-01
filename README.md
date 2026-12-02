# Nonogram Solver

![Bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Junior-Coding-ID/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Junior-Coding-ID/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Exact nonogram solver for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202):
one program answers 10 instances in a single run.

## Method

- Exact DP line solver (forward/backward counting) — only forced cells are fixed.
- FNV-1a line-solve cache with full-key verification.
- Incremental DFS with trail-based undo, selective lookahead (K=16),
  full probing (depth ≤ 2), probe-best branching, Luby restarts (base 64),
  root binary learning (top-6), and a work-budgeted P0–P3 scheduler.
- Fully deterministic: no clock, no randomness, no environment input.
  Every decision is driven by a work counter, so two runs are byte-identical.

## Run

```sh
node /bot/main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

Practice score: **600,000** (6/10 instances solved, all 10 answered, passed=1).
Small instances (≤50 a side) solve; the 60–70 tier is the open frontier.

## License

MIT — see [LICENSE](LICENSE).
