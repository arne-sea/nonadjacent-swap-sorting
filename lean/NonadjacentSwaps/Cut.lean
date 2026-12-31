import NonadjacentSwaps.Basic
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

open scoped Classical in
noncomputable def bad (σ : Perm (Fin n)) : ℕ := if IsBad σ then 1 else 0

theorem bad_le_one (σ : Perm (Fin n)) : bad σ ≤ 1 := by unfold bad; split_ifs <;> simp
theorem bad_of {σ : Perm (Fin n)} (h : IsBad σ) : bad σ = 1 := by unfold bad; simp [h]
theorem bad_of_not {σ : Perm (Fin n)} (h : ¬ IsBad σ) : bad σ = 0 := by unfold bad; simp [h]
theorem numBad_formPerm' {l : List (Fin n)} (hl : l.Nodup) : numBad l.formPerm = bad l.formPerm := by
  classical
  rw [numBad_formPerm hl]; unfold bad; congr

/-- The cycle of `i` as a list ending in `i`. -/
theorem exists_list (p : Perm (Fin n)) (i : Fin n) : ∃ l : List (Fin n), (l ++ [i]).Nodup ∧
    (l ++ [i]).formPerm = p.cycleOf i ∧ ∀ y, y ∈ l ++ [i] ↔ p.SameCycle i y := by
  by_cases hi : p i = i
  · refine ⟨[], by simp, ?_, fun y => ?_⟩
    · rw [(cycleOf_eq_one_iff p).2 hi]; simp
    · constructor
      · intro h; simp at h; subst h; exact SameCycle.refl _ _
      · intro h; have := h.eq_of_left hi; simp [this]
  · have hi' : i ∈ p.supportFinset := by simpa using hi
    obtain ⟨t, ht⟩ : ∃ t, toList p i = i :: t := by
      have h0 := toList_getElem_zero p i hi'
      cases h : toList p i with
      | nil => exact absurd hi' ((toList_eq_nil_iff).1 h)
      | cons a t => simp [h] at h0; exact ⟨t, by rw [h0]⟩
    have hnd := nodup_toList p i
    have hrot : (i :: t) ~r (t ++ [i]) := ⟨1, by simp⟩
    rw [ht] at hnd
    refine ⟨t, hrot.nodup_iff.1 hnd, ?_, fun y => ?_⟩
    · rw [← List.formPerm_eq_of_isRotated hnd hrot, ← ht, formPerm_toList]
    · rw [← hrot.mem_iff, ← ht, mem_toList_iff]; simp [hi']

/-- `p` without the cycle of `i`. -/
theorem exists_rest (p : Perm (Fin n)) (i : Fin n) : ∃ r : Perm (Fin n), p = r * p.cycleOf i ∧
    (∀ y, p.SameCycle i y → r y = y) ∧ ∀ y, ¬ p.SameCycle i y → r y = p y := by
  refine ⟨p * (p.cycleOf i)⁻¹, (inv_mul_cancel_right _ _).symm, fun y hy => ?_, fun y hy => ?_⟩
  · rw [cycleOf_inv, Perm.mul_apply, SameCycle.cycleOf_apply (by simpa using hy)]; simp
  · rw [cycleOf_inv, Perm.mul_apply, cycleOf_apply_of_not_sameCycle (by simpa using hy)]

theorem formPerm_eq_one_or_isCycle {l : List (Fin n)} (hl : l.Nodup) :
    l.formPerm = 1 ∨ l.formPerm.IsCycle := by
  rcases Nat.lt_or_ge l.length 2 with h | h
  · exact Or.inl ((List.formPerm_eq_one_iff _ hl).2 (by omega))
  · exact Or.inr (List.isCycle_formPerm hl h)

theorem formPerm_eq_one_of_fix {l : List (Fin n)} (hl : l.Nodup) {x : Fin n} (hx : x ∈ l)
    (h : l.formPerm x = x) : l.formPerm = 1 :=
  (List.formPerm_eq_one_iff _ hl).2 ((List.formPerm_apply_mem_eq_self_iff _ hl x hx).1 h)

theorem disjoint_formPerm {l : List (Fin n)} {r : Perm (Fin n)} (h : ∀ y ∈ l, r y = y) :
    r.Disjoint l.formPerm := by
  intro y
  by_cases hy : y ∈ l
  · exact Or.inl (h y hy)
  · exact Or.inr (List.formPerm_apply_of_notMem hy)

/-- What a swap inside one cycle does. -/
theorem split_data (p : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) (hs : p.SameCycle j i) :
    ∃ A B : Perm (Fin n), cost (p * swap i j) + 1 = cost p ∧
      numBad (p * swap i j) + bad (p.cycleOf j) = numBad p + bad A + bad B ∧
      A i = p j ∧ B j = p i ∧ A.Disjoint B ∧ (∀ y, A y ≠ y → A y = (p * swap i j) y) ∧
      (∀ y, B y ≠ y → B y = (p * swap i j) y) ∧
      (A = 1 ∨ A.IsCycle) ∧ (B = 1 ∨ B.IsCycle) ∧ (A i = i → A = 1) ∧ (B j = j → B = 1) ∧
      p.cycleOf j * swap i j = A * B := by
  obtain ⟨l, hl, hlp, hmem⟩ := exists_list p j
  obtain ⟨r, hr, hr1, hr2⟩ := exists_rest p j
  have hil : i ∈ l := by
    have := (hmem i).2 hs; simpa [hij] using this
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hil
  have hform : l₁ ++ i :: l₂ ++ [j] = l₁ ++ [i] ++ (l₂ ++ [j]) := by simp
  rw [hform] at hl hlp hmem
  have hsp := formPerm_split l₁ l₂ i j hl
  have hn := List.nodup_append.1 hl
  have hdAB : (l₁ ++ [i]).formPerm.Disjoint (l₂ ++ [j]).formPerm := by
    apply disjoint_formPerm
    intro y hy
    apply List.formPerm_apply_of_notMem
    intro hy'; exact hn.2.2 y hy' y hy rfl
  have hrA : ∀ y ∈ l₁ ++ [i], r y = y := fun y hy => hr1 y ((hmem y).1 (List.mem_append_left _ hy))
  have hrB : ∀ y ∈ l₂ ++ [j], r y = y := fun y hy => hr1 y ((hmem y).1 (List.mem_append_right _ hy))
  have hrC := disjoint_formPerm (l := l₁ ++ [i] ++ (l₂ ++ [j])) (r := r)
    (fun y hy => hr1 y ((hmem y).1 hy))
  have hrAB : r.Disjoint ((l₁ ++ [i]).formPerm * (l₂ ++ [j]).formPerm) :=
    (disjoint_formPerm hrA).mul_right (disjoint_formPerm hrB)
  have hq : p * swap i j = r * ((l₁ ++ [i]).formPerm * (l₂ ++ [j]).formPerm) := by
    rw [← hsp, hlp, ← mul_assoc, ← hr]
  have hiB : i ∉ l₂ ++ [j] := fun h => hn.2.2 i (by simp) i h rfl
  have hjA : j ∉ l₁ ++ [i] := fun h => hn.2.2 j h j (by simp) rfl
  have hAq : ∀ y ∈ l₁ ++ [i], (l₁ ++ [i]).formPerm y = (p * swap i j) y := by
    intro y hy
    have h1 : (l₂ ++ [j]).formPerm y = y :=
      List.formPerm_apply_of_notMem fun h => hn.2.2 y hy y h rfl
    rw [hq, Perm.mul_apply, Perm.mul_apply, h1, hrA _ (List.formPerm_apply_mem_of_mem hy)]
  have hBq : ∀ y ∈ l₂ ++ [j], (l₂ ++ [j]).formPerm y = (p * swap i j) y := by
    intro y hy
    have h2 := List.formPerm_apply_mem_of_mem hy
    have h1 : (l₁ ++ [i]).formPerm ((l₂ ++ [j]).formPerm y) = (l₂ ++ [j]).formPerm y :=
      List.formPerm_apply_of_notMem fun h => hn.2.2 _ h _ h2 rfl
    rw [hq, Perm.mul_apply, Perm.mul_apply, h1, hrB _ h2]
  refine ⟨(l₁ ++ [i]).formPerm, (l₂ ++ [j]).formPerm, ?_, ?_, ?_, ?_, hdAB, ?_, ?_,
    formPerm_eq_one_or_isCycle hn.1, formPerm_eq_one_or_isCycle hn.2.1,
    formPerm_eq_one_of_fix hn.1 (by simp), formPerm_eq_one_of_fix hn.2.1 (by simp),
    by rw [← hlp, hsp]⟩
  · conv_rhs => rw [hr, ← hlp]
    rw [hq, cost_mul hrAB, cost_mul hdAB, cost_mul hrC, cost_formPerm hl, cost_formPerm hn.1,
      cost_formPerm hn.2.1]
    simp; omega
  · conv_rhs => rw [hr, ← hlp]
    rw [hq, numBad_mul hrAB, numBad_mul hdAB, numBad_mul hrC, numBad_formPerm' hl,
      numBad_formPerm' hn.1, numBad_formPerm' hn.2.1, ← hlp]
    omega
  · rw [hAq i (by simp)]; simp
  · rw [hBq j (by simp)]; simp
  · intro y hy; exact hAq y (List.mem_of_formPerm_apply_ne hy)
  · intro y hy; exact hBq y (List.mem_of_formPerm_apply_ne hy)

/-- What a swap between two cycles does. -/
theorem join_data (p : Perm (Fin n)) {i j : Fin n} (hs : ¬ p.SameCycle i j) :
    cost (p * swap i j) = cost p + 1 ∧
      numBad (p * swap i j) + bad (p.cycleOf i) + bad (p.cycleOf j) =
        numBad p + bad (p.cycleOf i * p.cycleOf j * swap i j) := by
  obtain ⟨l₁, hl₁, hp₁, hm₁⟩ := exists_list p i
  obtain ⟨l₂, hl₂, hp₂, hm₂⟩ := exists_list p j
  have hdis : ∀ y, p.SameCycle i y → ¬ p.SameCycle j y := fun y h1 h2 => hs (h1.trans h2.symm)
  have hl : (l₁ ++ [i] ++ (l₂ ++ [j])).Nodup := by
    rw [List.nodup_append]
    refine ⟨hl₁, hl₂, ?_⟩
    rintro a ha b hb rfl
    exact hdis a ((hm₁ a).1 ha) ((hm₂ a).1 hb)
  obtain ⟨r, hr⟩ : ∃ r, p = r * (p.cycleOf i * p.cycleOf j) := ⟨p * (p.cycleOf i * p.cycleOf j)⁻¹, (inv_mul_cancel_right _ _).symm⟩
  have hsp := formPerm_split l₁ l₂ i j hl
  rw [hp₁, hp₂] at hsp
  have hD : p.cycleOf i * p.cycleOf j * swap i j = (l₁ ++ [i] ++ (l₂ ++ [j])).formPerm := by
    rw [← hsp]; simp [mul_assoc]
  have hrfix : ∀ y ∈ l₁ ++ [i] ++ (l₂ ++ [j]), r y = y := by
    intro y hy
    have e : r (p.cycleOf i (p.cycleOf j (p⁻¹ y))) = y := by
      have := congrArg (fun f : Perm (Fin n) => f (p⁻¹ y)) hr
      simp only [Perm.mul_apply] at this
      rw [← this]; simp
    rcases List.mem_append.1 hy with h | h
    · have h1 := (hm₁ y).1 h
      have h2 : p.SameCycle i (p⁻¹ y) := by simpa using h1
      rw [cycleOf_apply_of_not_sameCycle (hdis _ h2), SameCycle.cycleOf_apply h2] at e
      simpa using e
    · have h1 := (hm₂ y).1 h
      have h2 : p.SameCycle j (p⁻¹ y) := by simpa using h1
      rw [SameCycle.cycleOf_apply h2] at e
      have h3 : ¬ p.SameCycle i y := fun h' => hdis y h' h1
      rw [app_inv, cycleOf_apply_of_not_sameCycle h3] at e
      exact e
  have hdAB : (p.cycleOf i).Disjoint (p.cycleOf j) := by
    intro y
    by_cases h : p.SameCycle i y
    · exact Or.inr (cycleOf_apply_of_not_sameCycle (hdis y h))
    · exact Or.inl (cycleOf_apply_of_not_sameCycle h)
  have hrC := disjoint_formPerm hrfix
  have hrAB : r.Disjoint (p.cycleOf i * p.cycleOf j) := by
    rw [← hp₁, ← hp₂]
    exact (disjoint_formPerm fun y hy => hrfix y (List.mem_append_left _ hy)).mul_right
      (disjoint_formPerm fun y hy => hrfix y (List.mem_append_right _ hy))
  have hq : p * swap i j = r * (p.cycleOf i * p.cycleOf j * swap i j) := by
    conv_lhs => rw [hr]
    simp [mul_assoc]
  constructor
  · rw [hq, hD, cost_mul hrC]
    conv_rhs => rw [hr]
    rw [cost_mul hrAB, cost_mul hdAB, ← hp₁, ← hp₂, cost_formPerm hl, cost_formPerm hl₁, cost_formPerm hl₂]
    simp; omega
  · have e : numBad p = numBad r + (bad (p.cycleOf i) + bad (p.cycleOf j)) := by
      conv_lhs => rw [hr]
      rw [numBad_mul hrAB, numBad_mul hdAB, ← hp₁, ← hp₂, numBad_formPerm' hl₁, numBad_formPerm' hl₂]
    rw [e, hq, hD, numBad_mul hrC, numBad_formPerm' hl]
    omega

end NonadjacentSwaps
