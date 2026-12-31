# The Lean proof

Lean 4.37.1 with Mathlib v4.37.1. No `sorry`, no `native_decide`, axioms `propext`, `Classical.choice` and `Quot.sound` only.

## What to read to trust the statement

Positions are `Fin n`, so they count from 0. These definitions fix the meaning of the theorem:

* `Allowed`, `IsUpShift`, `IsBad`, `numBad` in `NonadjacentSwaps/Basic.lean`,
* `numCycles` and `IsProductOf` in `NonadjacentSwaps/Main.lean`,
* `applySwaps` in `NonadjacentSwaps/Sorting.lean`,
* `cycleFactorsFinset` from Mathlib: the set of cycles of length at least 2, each as a permutation that fixes all other points.

In natural numbers `(b + 1) / 2` is b/2 rounded up. The subtraction `n - numCycles p` is not cut off at 0, since `cost_add_numCycles` shows `numCycles p ≤ n`.

## Theorems

* `sorting_formula`: for `n ≥ 5` the least length of a list of allowed swaps that sorts the row `p`.
* `distance_formula`: the same for writing `p` as a product of allowed transpositions.
* `F_le`, `F_eq_max_iff`: the formula gives at most `n + 1`, with equality exactly if all cycles are bad and their number is odd.
* `F_finRotate`: the shift by one reaches `n + 1`.

## Files, in the order of the text

* `Basic.lean`: definitions, cycles as lists, how a cycle splits.
* `Cut.lean`: what a swap does to the cycles of `p`.
* `Lower.lean`: statement (A), `F_le_step`.
* `Strike.lean`: the lemma of case 1, `exists_strike`.
* `Main.lean`: cases 1 to 4, statement (B) as `improvable`, `distance_formula`.
* `Sorting.lean`: the form about rows, the corollary.
* `Values.lean`: prints the formula, computed from these definitions, for all rows with n = 5 and 6. Not part of the proof. `code/check.py` compares the values with a search.

## Build

    lake exe cache get
    lake build
    lake env lean NonadjacentSwaps/Values.lean > ../values.txt
