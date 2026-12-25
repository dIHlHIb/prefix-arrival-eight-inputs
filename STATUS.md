# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| Lin-DP is exact for widths 2 through 7, for all integer arrivals and budgets, including infeasible ones | **PROVED in full** by `throughSeven` in [First.lean](lean/First.lean) |
| Arrivals (5,4,3,2,0,0,1,6) at deadline 7 have optimum 14 and Lin-DP cost 15 | **PROVED in full** by `atEight` |
| The first failure is at eight inputs | **PROVED in full** by `firstFailure` |
| Hand proof of exactness (paper, §§3–4), forced tree and context table (§2) | **NOT covered** as arguments. Lean reaches the same conclusions by enumerating all matrices and traces |
| Soundness of every trace at every width | **PROVED in part**: only for widths 2 through 7, by enumeration |
| This is the first feasible delay, with front deficiency 2 | **NOT covered** |
| Classification of all width-eight failures, always 14 against 15, minimum span six | **NOT covered** |
| A failure at every larger width, and the costs 23 and 32 at widths 9 and 10 | **NOT covered** |
| Counts of matrices, vectors and traces in the table of §5, output times of the witness file | **NOT covered** as statements |

## Reading the statements

Indices start at zero, so input 1 of the paper is index 0.

* `networks n` lists every matrix of the model at width n. A row for endpoint r is built backwards from the free cell r. From a cell starting at k > 0 it may continue to any start i of the already completed row k−1, which is the paper's condition that [i, k−1] is available. This adds the gate that joins [i, k−1] and [k, r]. The row is finished when it reaches start 0.
* Each entry is a `Plan`: its list of gates and, for each input, the largest number of gates on a path to any output. With unit gate delay, all outputs meet deadline D exactly when input i arrives by D minus its number. `fits` tests this in integers.
* `lin n` lists every trace of the recurrence on page 1. `traces l n d c` has n possible cuts, so n+1 fresh inputs starting at l. Deadlines are stored as slacks measured from D: a block due at p has slack D−p. Both children get slack d+1. `choices c` keeps the whole context (j = m), or, for j < m with b_j > b_{j−1}+1, keeps the first j blocks and lowers the last slack by one. A trace lists one gate for the parent and j gates for the charge, so its cost is the length of the list. The leaf test is `fits`.
* `attainable space a D b` says that some plan of cost at most b meets deadline D with arrivals a. `throughSeven` states that `networks n` and `lin n` agree on this for every b. Equal answers for every b mean equal minima, with no plan on either side in the infeasible case. The theorem has no hypothesis beyond 2 ≤ n ≤ 7. For a list a whose length is not n, both sides are false.
* `exactCost space a D b` says that cost b is attainable and cost b−1 is not. `atEight` states this with 14 for all matrices and 15 for all traces.

`covered` compares the two lists at one width. Every trace must equal a matrix, with the same gates in the same order and the same depths. Every matrix must have a trace of no greater cost and no greater depth at each input. `exactOf` turns this finite comparison into the statement for all integer arrivals and budgets. No bound on the arrival times is used.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

`transfer`, `exactOf`, `test_spec` and `possible_spec` are checked by the Lean kernel and use only `propext` and `Quot.sound`. The finite enumerations in `coverage` and `atEight` use `native_decide`. Therefore **`Prefix.coverage`, `Prefix.throughSeven`, `Prefix.atEight` and `Prefix.firstFailure` depend on `Lean.ofReduceBool`**, which means trusting the Lean compiler and runtime for these computations. The Python checker is not used.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
