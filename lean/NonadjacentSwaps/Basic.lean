import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

/-- Positions `i` and `j` may be swapped: they differ by at least 2. -/
def Allowed (i j : Fin n) : Prop := (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i

/-- `σ` is the shift `m → m+1 → ... → M → m` and fixes everything else. -/
def IsUpShift (m M : Fin n) (σ : Perm (Fin n)) : Prop :=
  m < M ∧ (∀ x, m ≤ x → x < M → (σ x : ℕ) = x + 1) ∧ σ M = m ∧ ∀ x, x < m ∨ M < x → σ x = x

/-- A bad cycle: a shift by one, up or down, on a block of at least two consecutive positions. -/
def IsBad (σ : Perm (Fin n)) : Prop := ∃ m M, IsUpShift m M σ ∨ IsUpShift m M σ⁻¹

open scoped Classical in
/-- Number of bad cycles of `p`. -/
noncomputable def numBad (p : Perm (Fin n)) : ℕ := (p.cycleFactorsFinset.filter IsBad).card

/-- Sum of (length - 1) over the cycles of length at least 2. -/
def cost (p : Perm (Fin n)) : ℕ := ∑ τ ∈ p.cycleFactorsFinset, (τ.supportFinset.card - 1)

noncomputable def F (p : Perm (Fin n)) : ℕ := cost p + 2 * ((numBad p + 1) / 2)

theorem app_inv (p : Perm (Fin n)) (x : Fin n) : p (p⁻¹ x) = x := p.apply_symm_apply x
theorem inv_app (p : Perm (Fin n)) (x : Fin n) : p⁻¹ (p x) = x := p.symm_apply_apply x

theorem Allowed.symm {i j : Fin n} (h : Allowed i j) : Allowed j i := Or.symm h

theorem IsBad.inv {σ : Perm (Fin n)} (h : IsBad σ) : IsBad σ⁻¹ := by
  obtain ⟨m, M, h⟩ := h
  exact ⟨m, M, by rw [inv_inv]; exact h.symm⟩

theorem isBad_inv {σ : Perm (Fin n)} : IsBad σ⁻¹ ↔ IsBad σ :=
  ⟨fun h => by simpa using h.inv, IsBad.inv⟩

theorem not_isBad_one : ¬ IsBad (1 : Perm (Fin n)) := by
  rintro ⟨m, M, h | h⟩ <;> · have := h.2.2.1; have := h.1; simp_all

theorem cost_mul {f g : Perm (Fin n)} (h : f.Disjoint g) : cost (f * g) = cost f + cost g := by
  unfold cost
  rw [h.cycleFactorsFinset_mul_eq_union, Finset.sum_union h.disjoint_cycleFactorsFinset]

theorem numBad_mul {f g : Perm (Fin n)} (h : f.Disjoint g) :
    numBad (f * g) = numBad f + numBad g := by
  classical
  unfold numBad
  rw [h.cycleFactorsFinset_mul_eq_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h.disjoint_cycleFactorsFinset

/-- Cost and badness of the cycle given by a list without repetition. -/
theorem cost_formPerm {l : List (Fin n)} (hl : l.Nodup) : cost l.formPerm = l.length - 1 := by
  rcases Nat.lt_or_ge l.length 2 with h | h
  · have : l.formPerm = 1 := (List.formPerm_eq_one_iff _ hl).2 (by omega)
    rw [this]; simp [cost]; omega
  · have hc := List.isCycle_formPerm hl h
    unfold cost
    rw [hc.cycleFactorsFinset_eq_singleton, Finset.sum_singleton,
      List.supportFinset_formPerm_of_nodup l hl (by rintro x rfl; simp at h),
      List.toFinset_card_of_nodup hl]

open scoped Classical in
theorem numBad_formPerm {l : List (Fin n)} (hl : l.Nodup) :
    numBad l.formPerm = if IsBad l.formPerm then 1 else 0 := by
  rcases Nat.lt_or_ge l.length 2 with h | h
  · have : l.formPerm = 1 := (List.formPerm_eq_one_iff _ hl).2 (by omega)
    rw [this, ite_eq_right not_isBad_one]; simp [numBad]
  · have hc := List.isCycle_formPerm hl h
    unfold numBad
    rw [hc.cycleFactorsFinset_eq_singleton, Finset.filter_singleton]
    split_ifs <;> simp

theorem F_inv (p : Perm (Fin n)) : F p⁻¹ = F p := by
  classical
  have key : p⁻¹.cycleFactorsFinset = p.cycleFactorsFinset.image (·⁻¹) := by
    ext τ
    simp only [Finset.mem_image, mem_cycleFactorsFinset_iff]
    have aux : ∀ (p τ : Perm (Fin n)), (τ.IsCycle ∧ ∀ a ∈ τ.supportFinset, τ a = p a) →
        (τ⁻¹.IsCycle ∧ ∀ a ∈ τ⁻¹.supportFinset, τ⁻¹ a = p⁻¹ a) := by
      rintro p τ ⟨h1, h2⟩
      refine ⟨h1.inv, fun a ha => ?_⟩
      have h3 : τ⁻¹ a ∈ τ.supportFinset := by
        rw [mem_supportFinset_iff] at ha ⊢
        intro h; apply ha; simpa using h.symm
      have := h2 _ h3
      rw [eq_inv_iff_eq, ← this]; simp
    constructor
    · intro h; exact ⟨τ⁻¹, by simpa using aux _ _ h, inv_inv _⟩
    · rintro ⟨σ, h, rfl⟩; exact aux _ _ h
  have inj : Set.InjOn (fun x : Perm (Fin n) => x⁻¹) (p.cycleFactorsFinset : Set _) :=
    fun a _ b _ h => inv_injective h
  unfold F cost numBad
  rw [key, Finset.sum_image inj, Finset.filter_image, Finset.card_image_of_injective _ inv_injective]
  simp [isBad_inv]

/-- The key identity: splitting a cycle by a transposition. -/
theorem formPerm_split (l₁ l₂ : List (Fin n)) (i j : Fin n) (h : (l₁ ++ [i] ++ (l₂ ++ [j])).Nodup) :
    (l₁ ++ [i] ++ (l₂ ++ [j])).formPerm * swap i j = (l₁ ++ [i]).formPerm * (l₂ ++ [j]).formPerm := by
  have concat : ∀ (l₁ : List (Fin n)) (y : Fin n) (l : List (Fin n)),
      (l₁ ++ [i] ++ y :: l).formPerm = (l₁ ++ [i]).formPerm * swap i y * (y :: l).formPerm := by
    intro l₁ y l
    induction l₁ with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp [mul_assoc]
      | cons b t => simp only [List.cons_append, List.formPerm_cons_cons] at ih ⊢; rw [ih]; simp only [mul_assoc]
  obtain ⟨y, l, hy⟩ : ∃ y l, l₂ ++ [j] = y :: l := by cases l₂ <;> simp
  have hQi : (l₂ ++ [j]).formPerm i = i := by
    apply List.formPerm_apply_of_notMem
    intro hi
    exact (List.nodup_append.1 h).2.2 i (by simp) i hi rfl
  have hQj : (l₂ ++ [j]).formPerm j = y := by
    cases l₂ with
    | nil => simp at hy ⊢; exact hy.1
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hy
      rw [← hy.1]
      simp
  have hs : swap i y * (l₂ ++ [j]).formPerm = (l₂ ++ [j]).formPerm * swap i j := by
    have := Equiv.mul_swap_eq_swap_mul (l₂ ++ [j]).formPerm i j
    rw [hQi, hQj] at this; exact this.symm
  rw [hy, concat, ← hy, mul_assoc _ (swap i y), hs]
  simp [mul_assoc]

end NonadjacentSwaps
