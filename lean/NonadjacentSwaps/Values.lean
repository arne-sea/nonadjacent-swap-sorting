import NonadjacentSwaps.Main
open Equiv Equiv.Perm
namespace NonadjacentSwaps
/- Values of the formula, computed from the definitions of the Lean theorem, for a comparison with the search in Python. -/
instance {n : ℕ} (m M : Fin n) (σ : Perm (Fin n)) : Decidable (IsUpShift m M σ) := by
  unfold IsUpShift; infer_instance
instance {n : ℕ} : DecidablePred (IsBad (n := n)) := fun σ => by unfold IsBad; infer_instance
def value {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  n - numCycles p + 2 * (((p.cycleFactorsFinset.filter IsBad).card + 1) / 2)
theorem value_eq {n : ℕ} (p : Perm (Fin n)) :
    value p = n - numCycles p + 2 * ((numBad p + 1) / 2) := by
  unfold value numBad; congr!
/-- all permutations as products (0 j₀)(1 j₁)... -/
def allPerms (n : ℕ) : List (Perm (Fin n)) :=
  (List.finRange n).foldl (fun L i => L.flatMap fun p => (List.finRange n).filterMap fun j =>
    if i ≤ j then some (p * swap i j) else none) [1]
#eval do
  for n in [5, 6] do
    for p in allPerms n do
      IO.println s!"V {(List.finRange n).map fun x => (p x : ℕ)} {value p}"
end NonadjacentSwaps
