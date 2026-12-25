# The first failure of Lin-DP for prefix networks with integer arrival times

GitHub user dIHlHIb · 25 December 2026 · [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Prior work and question

[Lin, Jiang, Sheng and Young (DAC 2024)](https://doi.org/10.1145/3649329.3655935)
give a dynamic program for parallel prefix circuits. [Romanov and Kaplun,
arXiv:2612.23095v1, Section 8](https://arxiv.org/pdf/2612.23095v1#page=16)
state an exactness premise for Lin-DP, namely that “for every nonuniform integer
profile and every integer budget $D$, Lin-DP returns the exact value
$s_{\le}(D)$ and an optimal budget witness”. Their bounded-span front
theorem assumes this property. Their conclusion leaves its proof open.

## Result

**The first failure is at eight inputs.** The paper proves exactness for
widths 2 through 7 for all integer arrival times and budgets. At deadline 7
with arrivals `(5,4,3,2,0,0,1,6)`, the optimum is **14 gates** and Lin-DP
needs **15**. Both networks can meet the deadline. The smaller one uses
the first two inputs together for output 3 and separately for output 4.
The context retained by Lin-DP cannot recover those separate inputs once
it has grouped them.

This query is the first feasible delay and has front deficiency 2. It is
among the queries for which Section 8 uses Lin-DP. Prepending a new input
at the old deadline and increasing the deadline by one preserves the gap,
giving an example at every larger width. These results have hand proofs
on pages 1–4.

A finite check on page 5 classifies all width-eight failures. Write
`w[i] = D - a[i]`, numbering inputs from 1. Exactly the following
allowances give a failure, always 14 versus 15.

```text
(w[1], w[2], w[3], w[4]) = (2, 3, 4, 5)
w[5] >= 7     w[6] >= 7     w[7] >= 6     w[8] = 1
```

## Reproduce the checks

From this directory run the following command with Python 3.9 or newer.
It uses only the standard library, runs in one process and needs no
network access. A reference run took about five seconds.

```sh
python3 check.py
```

[The checker](check.py) includes the tests. It exits with an error on a
failed check and prints `All checks passed.` on success.

- Replay [the witness](witness.txt) and obtain output times
  `5 6 7 6 7 7 6 7`. Line *r* lists the one-based starts of row *r*,
  including the diagonal. Consecutive starts *u*, *v* specify the join
  of intervals [*u*, *v* − 1] and [*v*, *r*].
- Enumerate every valid row matrix at widths 2 through 8. Compute each
  input's longest path to any output. At width eight there are 332,632
  matrices and 2,971 distinct vectors. Exactly one 14-gate matrix meets
  the stated deadline and none smaller does.
- Independently construct every permitted Lin-DP trace. Match its gates
  and splits to a matrix. At width eight there are 1,011 traces and 429
  distinct final-tree depth vectors. For each matrix vector, ask if a
  trace fits it at no greater cost. Only the vector
  `(2,3,4,5,7,7,6,1)` at cost 14 is missed. Monotonicity and the
  one-coordinate tests in the paper extend this check to unbounded
  arrivals.
- Recompute selected queries with an absolute-time recurrence that
  evaluates old products directly. Tests cover infeasibility, uniform
  inputs, common shifts, relaxed allowances, and the width-9 and width-10
  constructions, with Lin-DP costs 23 and 32.

To rebuild the paper, run `pdflatex paper.tex` twice with Latin Modern,
amsmath, booktabs, xcolor, geometry and hyperref installed.

## Limits

The objective is the budget minimum in equation (11) of Romanov and
Kaplun. Their ordered matrix model requires each row to follow its active
starts, with unit gate delay, free inputs and unlimited reuse. The proof
does not model transistor costs, wires, fanout constraints or physical
timing.

The precise recurrence is on page 1. We use the right-context deadline
*d* − 1 from [Lin et al., Section 3.5 and Figure 4](https://shijulin.github.io/files/966_Camera_Ready_Paper.pdf#page=4)
with the input bounds of Section 3.7. The final *d* printed in Section 3.7
can violate the required strict order of context bounds. The checks use
our own implementation. They make no claim about a particular software
release, its defaults or independent fallback solvers.

The counterexample rules out the universal premise. Theorem 14 remains
a conditional result. Neither the complexity of alternative algorithms
nor the frequency of failures follows from these examples. The padding
construction has growing arrival span. Exhaustive enumeration stops at
eight inputs.

## Review and license

Proofs, programs and text were produced with heavy use of AI systems.
One independent AI review re-derived the proofs. No human expert or journal
has reviewed them.

[MIT for code and CC BY 4.0 for text and witness data](LICENSE).
Citation metadata is in [CITATION.cff](CITATION.cff).

## Partial Lean proof

Lean proves that Lin-DP is exact at widths 2 through 7 for all integer arrival times and budgets, and that at width 8 the example above has optimum 14 while Lin-DP needs 15. So the first failure is at eight inputs. The classification of all width-eight failures, the examples at larger widths and the front statements are **not** proved in Lean.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. It takes a few seconds. See [STATUS.md](STATUS.md) for the statement comparison and the theorems that rely on native evaluation.
