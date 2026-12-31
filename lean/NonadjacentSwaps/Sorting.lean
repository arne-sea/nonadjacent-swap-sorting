import NonadjacentSwaps.Main
import Mathlib.GroupTheory.Perm.Fin
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

/-- The row `a` after the swaps in `l`, first swap first. A row is given by its entry `a x` at every position `x`. -/
def applySwaps (a : Fin n → Fin n) (l : List (Fin n × Fin n)) : Fin n → Fin n :=
  l.foldl (fun b t => fun x => b (swap t.1 t.2 x)) a

theorem applySwaps_eq (p : Perm (Fin n)) (l : List (Fin n × Fin n)) :
    applySwaps p l = ⇑(p * (l.map fun t => swap t.1 t.2).prod) := by
  induction l generalizing p with
  | nil => simp [applySwaps]
  | cons t l ih =>
    have := ih (p * swap t.1 t.2)
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [← this]; rfl

/-- **Theorem, sorting form.** For `n ≥ 5` the least number of swaps of entries at positions `i, j` with
`|i - j| ≥ 2` that sort the row `p` is `n - c(p) + 2 ⌈b(p) / 2⌉`. -/
theorem sorting_formula (h5 : 5 ≤ n) (p : Perm (Fin n)) :
    IsLeast {k | ∃ l : List (Fin n × Fin n), (∀ t ∈ l, Allowed t.1 t.2) ∧
      (∀ x, applySwaps p l x = x) ∧ l.length = k} (n - numCycles p + 2 * ((numBad p + 1) / 2)) := by
  have key : {k | ∃ l : List (Fin n × Fin n), (∀ t ∈ l, Allowed t.1 t.2) ∧
      (∀ x, applySwaps p l x = x) ∧ l.length = k} = {k | IsProductOf p k} := by
    have hrev : ∀ l : List (Fin n × Fin n), ((l.reverse).map fun t => swap t.1 t.2).prod =
        ((l.map fun t => swap t.1 t.2).prod)⁻¹ := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih => rw [List.map_reverse] at ih; simp [ih]
    ext k
    constructor
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨l.reverse, fun t ht => h1 t (by simpa using ht), ?_, by simpa using h3⟩
      have : p * (l.map fun t => swap t.1 t.2).prod = 1 := by
        ext x; rw [← applySwaps_eq, h2]; rfl
      rw [hrev]; exact (eq_inv_of_mul_eq_one_left this).symm
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨l.reverse, fun t ht => h1 t (by simpa using ht), fun x => ?_, by simpa using h3⟩
      rw [applySwaps_eq, hrev, h2]; simp
  rw [key]; exact distance_formula h5 p

theorem numBad_le_numCycles (p : Perm (Fin n)) : numBad p ≤ numCycles p := by
  classical
  unfold numBad numCycles
  exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)

/-- **Corollary.** No row needs more than `n + 1` swaps. -/
theorem F_le (p : Perm (Fin n)) : n - numCycles p + 2 * ((numBad p + 1) / 2) ≤ n + 1 := by
  have h1 := cost_add_numCycles p
  have h2 := numBad_le_numCycles p
  omega

/-- The value `n + 1` is attained exactly if all cycles are bad and their number is odd. -/
theorem F_eq_max_iff (p : Perm (Fin n)) :
    n - numCycles p + 2 * ((numBad p + 1) / 2) = n + 1 ↔ numBad p = numCycles p ∧ Odd (numCycles p) := by
  have h1 := cost_add_numCycles p
  have h2 := numBad_le_numCycles p
  rw [Nat.odd_iff]; omega

/-- The bound `n + 1` is attained by the shift by one. -/
theorem F_finRotate (h2 : 2 ≤ n) :
    n - numCycles (finRotate n) + 2 * ((numBad (finRotate n) + 1) / 2) = n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hc : (finRotate (k + 2)).IsCycle := isCycle_finRotate
  have hb : IsBad (finRotate (k + 2)) := by
    refine ⟨0, Fin.last (k + 1), Or.inl (isUpShift_of_cycle hc ?_ ?_ ?_)⟩
    · simp [Fin.lt_def]
    · simp
    · intro x _ hx
      exact coe_finRotate_of_ne_last hx.ne
  have h1 := cost_add_numCycles (finRotate (k + 2))
  have h3 : cost (finRotate (k + 2)) = k + 1 := by
    unfold cost
    rw [hc.cycleFactorsFinset_eq_singleton, Finset.sum_singleton]
    have : (finRotate (k + 2)).supportFinset = Finset.univ := by
      ext x; simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true]
      obtain ⟨m, M, -, h⟩ := hb.block
      have h0 := (h 0).1 (by simp)
      have hl := (h (Fin.last (k + 1))).1 (by simp)
      exact (h x).2 ⟨h0.1.trans (Fin.zero_le x), (Fin.le_last x).trans hl.2⟩
    rw [this]; simp
  rw [numBad_of_isCycle hc, bad_of hb]; omega

end NonadjacentSwaps

#print axioms NonadjacentSwaps.sorting_formula
#print axioms NonadjacentSwaps.F_le
#print axioms NonadjacentSwaps.F_eq_max_iff
#print axioms NonadjacentSwaps.F_finRotate
