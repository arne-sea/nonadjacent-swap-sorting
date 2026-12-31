import NonadjacentSwaps.Lower
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

/-- `C` with the point `v` struck out of its cycle. -/
def del (C : Perm (Fin n)) (v : Fin n) : Perm (Fin n) := C * swap (C⁻¹ v) v

theorem del_self (C : Perm (Fin n)) (v : Fin n) : del C v v = v := by simp [del]

theorem del_pred {C : Perm (Fin n)} {u v : Fin n} (h : C u = v) : del C v u = C v := by
  have : C⁻¹ v = u := by rw [inv_eq_iff_eq]; exact h.symm
  simp [del, this]

theorem del_other {C : Perm (Fin n)} {v y : Fin n} (h1 : y ≠ v) (h2 : C y ≠ v) : del C v y = C y := by
  have : y ≠ C⁻¹ v := by intro e; apply h2; rw [e]; simp
  unfold del; rw [Perm.mul_apply, swap_apply_of_ne_of_ne this h1]

theorem del_inv (C : Perm (Fin n)) (v : Fin n) : (del C v)⁻¹ = del C⁻¹ v := by
  unfold del
  rw [Equiv.mul_swap_eq_swap_mul C⁻¹]
  simp [swap_comm]

theorem del_left (C : Perm (Fin n)) (v : Fin n) : swap v (C v) * C = del C v := by
  unfold del
  rw [Equiv.mul_swap_eq_swap_mul C]; simp

/-- A good cycle has a point that is far from its predecessor. -/
theorem exists_long {C : Perm (Fin n)} (hC : C.IsCycle) (hb : ¬ IsBad C) :
    ∃ x, C x ≠ x ∧ Allowed (C⁻¹ x) x := by
  by_contra hno
  have hno' : ∀ y, C y ≠ y → ¬ Allowed (C⁻¹ y) y := fun y hy h => hno ⟨y, hy, h⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, C m ≠ m ∧ ∀ y, C y ≠ y → m ≤ y := by
    obtain ⟨x, hx, -⟩ := hC
    obtain ⟨m, hm, h⟩ := Finset.exists_min_image (C.supportFinset) id ⟨x, by simpa using hx⟩
    exact ⟨m, by simpa using hm, fun y hy => h y (by simpa using hy)⟩
  have h1 := hno' (C m) (fun e => hm (C.injective e))
  have h2 := hno' m hm
  have h3 : C m ≠ m := hm
  have h4 : C⁻¹ m ≠ m := (inv_apply_ne_iff C m).2 hm
  have h5 := hmin (C m) (fun e => hm (C.injective e))
  have h6 := hmin (C⁻¹ m) (by rw [app_inv]; exact h4.symm)
  rw [inv_app] at h1
  simp only [Allowed, Fin.le_def] at h1 h2 h5 h6
  have h7 : (C m : ℕ) ≠ m := fun e => h3 (Fin.ext e)
  have h8 : (C⁻¹ m : ℕ) ≠ m := fun e => h4 (Fin.ext e)
  have e : C⁻¹ m = C m := Fin.ext (by omega)
  apply hb
  refine ⟨m, C m, Or.inl (isUpShift_of_cycle hC ?_ ?_ ?_)⟩
  · simp only [Fin.lt_def]; omega
  · rw [← e]; simp
  · intro x hx hx'
    simp only [Fin.lt_def, Fin.le_def] at hx hx'
    have : x = m := Fin.ext (by omega)
    subst this; omega

/-- If striking `x` leaves the up shift on `[m, M]`, another point can be struck instead. -/
theorem strike_aux {C : Perm (Fin n)} (hC : C.IsCycle) (hb : ¬ IsBad C) {x m M : Fin n}
    (hx : C x ≠ x) (h : IsUpShift m M (del C x)) :
    ∃ v, C v ≠ v ∧ (Allowed (C⁻¹ v) v ∨ Allowed v (C v)) ∧ ¬ IsBad (del C v) := by
  obtain ⟨u, hu⟩ : ∃ u, C u = x := ⟨C⁻¹ x, by simp⟩
  have hux : u ≠ x := by rintro rfl; exact hx hu
  have hdu : del C x u = C x := del_pred hu
  have hmM := h.1
  have hxout : ¬ (m ≤ x ∧ x ≤ M) := fun hh => h.apply_ne hh.1 hh.2 (del_self C x)
  have hoth : ∀ y, y ≠ x → y ≠ u → C y = del C x y := fun y h1 h2 =>
    (del_other h1 (fun e => h2 (C.injective (e.trans hu.symm)))).symm
  have hmov : ∀ y, m ≤ y → y ≤ M → C y ≠ y := by
    intro y h1 h2
    have hyx : y ≠ x := by rintro rfl; exact hxout ⟨h1, h2⟩
    by_cases hyu : y = u
    · subst hyu; rw [hu]; exact hyx.symm
    · rw [hoth y hyx hyu]; exact h.apply_ne h1 h2
  have huin : m ≤ u ∧ u ≤ M := by
    by_contra hout
    have hfix : del C x u = u := by
      by_contra hne; exact hout ((h.apply_ne_iff u).1 hne)
    have hxu : C x = u := by rw [← hdu, hfix]
    have orb : ∀ k : ℕ, (C ^ k) x = x ∨ (C ^ k) x = u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with e | e <;> rw [e]
        · exact Or.inr hxu
        · exact Or.inl hu
    obtain ⟨k, hk⟩ := hC.exists_pow_eq hx (hmov m le_rfl hmM.le)
    rcases orb k with e | e <;> rw [hk] at e
    · exact hxout ⟨e.le, e ▸ hmM.le⟩
    · exact hout ⟨e.le, e ▸ hmM.le⟩
  have hstep : ∀ y, m ≤ y → y < M → y ≠ u → (C y : ℕ) = y + 1 := by
    intro y h1 h2 h3
    have hyx : y ≠ x := by rintro rfl; exact hxout ⟨h1, h2.le⟩
    rw [hoth y hyx h3]; exact h.2.1 y h1 h2
  have hfixout : ∀ y, y ≠ x → (y < m ∨ M < y) → C y = y := by
    intro y h1 h2
    have h3 : y ≠ u := by
      rintro rfl
      rcases h2 with h2 | h2
      · exact absurd huin.1 (not_le.2 h2)
      · exact absurd huin.2 (not_le.2 h2)
    rw [hoth y h1 h3]; exact h.2.2.2 y h2
  have hxm : x ≠ m := by rintro rfl; exact hxout ⟨le_rfl, hmM.le⟩
  have hxM : x ≠ M := by rintro rfl; exact hxout ⟨hmM.le, le_rfl⟩
  have hxout' : (x : ℕ) < m ∨ (M : ℕ) < x := by
    rw [not_and_or, not_le, not_le] at hxout; exact hxout
  have hmM' : (m : ℕ) < M := hmM
  by_cases huM : u = M
  · -- `x` stands between `M` and `m`
    subst huM
    have hCx : C x = m := by rw [← hdu]; exact h.2.2.1
    have hCxinv : C⁻¹ m = x := by rw [inv_eq_iff_eq]; exact hCx.symm
    have hCm : (C m : ℕ) = m + 1 := hstep m le_rfl hmM hmM.ne
    have hne1 : (x : ℕ) ≠ u + 1 := by
      intro e
      apply hb
      refine ⟨m, x, Or.inl (isUpShift_of_cycle hC ?_ hCx ?_)⟩
      · simp only [Fin.lt_def]; omega
      · intro y h1 h2
        simp only [Fin.lt_def] at h2
        by_cases hyM : y = u
        · subst hyM; rw [hu]; exact e
        · have : (y : ℕ) ≠ u := fun e' => hyM (Fin.ext e')
          exact hstep y h1 (by simp only [Fin.lt_def]; omega) hyM
    have hne2 : (x : ℕ) + 1 ≠ m := by
      intro e
      apply hb
      refine ⟨x, u, Or.inl (isUpShift_of_cycle hC ?_ hu ?_)⟩
      · simp only [Fin.lt_def]; omega
      · intro y h1 h2
        simp only [Fin.le_def] at h1
        by_cases hyx : y = x
        · subst hyx; rw [hCx]; exact e.symm
        · have : (y : ℕ) ≠ x := fun e' => hyx (Fin.ext e')
          exact hstep y (by simp only [Fin.le_def]; omega) h2 h2.ne
    have hdx : del C m x ≠ x := by
      rw [del_pred hCx]; intro e; rw [e] at hCm; omega
    have hdM : del C m u ≠ u := by
      rw [del_other hmM.ne' (by rw [hu]; exact hxm), hu]; exact hxM
    refine ⟨m, hmov m le_rfl hmM.le, Or.inl ?_, ?_⟩
    · rw [hCxinv]; unfold Allowed; omega
    · rcases hxout' with hh | hh
      · exact not_isBad_of_gap (a := x) (b := m) (c := u) hh hmM hdx (del_self C m) hdM
      · have hlt : (u : ℕ) + 1 < n := by omega
        have hfix : C ⟨u + 1, hlt⟩ = ⟨u + 1, hlt⟩ :=
          hfixout _ (fun e => hne1 (by rw [← e])) (Or.inr (by simp [Fin.lt_def]))
        refine not_isBad_of_gap (a := u) (b := ⟨u + 1, hlt⟩) (c := x) (by simp [Fin.lt_def])
          (by simp only [Fin.lt_def]; omega) hdM ?_ hdx
        have hbm : (⟨u + 1, hlt⟩ : Fin n) ≠ m := by
          intro e; have := congrArg Fin.val e; simp at this; omega
        rw [del_other hbm (by rw [hfix]; exact hbm), hfix]
  · -- `x` stands between `u` and `u + 1`, so `C M = m`
    have huM' : (u : ℕ) < M := by
      have := huin.2; simp only [Fin.le_def] at this
      have : (u : ℕ) ≠ M := fun e => huM (Fin.ext e)
      omega
    have hmu : (m : ℕ) ≤ u := huin.1
    have hCM : C M = m := by rw [hoth M hxM.symm (Ne.symm huM)]; exact h.2.2.1
    have hCMinv : C⁻¹ m = M := by rw [inv_eq_iff_eq]; exact hCM.symm
    have hCx : (C x : ℕ) = u + 1 := by rw [← hdu]; exact h.2.1 u huin.1 huM'
    have hCmM : (M : ℕ) = m + 1 ∨ C m ≠ M := by
      by_cases e : m = u
      · right; rw [e, hu]; exact hxM
      · by_cases e' : (M : ℕ) = m + 1
        · exact Or.inl e'
        · right; intro e''
          have := hstep m le_rfl hmM e
          rw [e''] at this; exact e' this
    by_cases h3 : (M : ℕ) = m + 1
    · -- three points: m → x → M → m
      have hum : u = m := Fin.ext (by omega)
      subst hum
      have hCxM : C x = M := Fin.ext (by omega)
      have i1 : C⁻¹ x = u := by rw [inv_eq_iff_eq]; exact hu.symm
      have i2 : C⁻¹ M = x := by rw [inv_eq_iff_eq]; exact hCxM.symm
      have hne1 : (x : ℕ) ≠ M + 1 := by
        intro e
        apply hb
        refine ⟨u, x, Or.inr (isUpShift_of_cycle hC.inv ?_ i1 ?_)⟩
        · simp only [Fin.lt_def]; omega
        · intro y h1 h2
          simp only [Fin.lt_def, Fin.le_def] at h1 h2
          by_cases hy : y = u
          · subst hy; rw [hCMinv]; exact h3
          · have : (y : ℕ) ≠ u := fun e' => hy (Fin.ext e')
            have hyM : y = M := Fin.ext (by omega)
            subst hyM; rw [i2]; exact e
      have hne2 : (x : ℕ) + 1 ≠ u := by
        intro e
        apply hb
        refine ⟨x, M, Or.inr (isUpShift_of_cycle hC.inv ?_ i2 ?_)⟩
        · simp only [Fin.lt_def]; omega
        · intro y h1 h2
          simp only [Fin.lt_def, Fin.le_def] at h1 h2
          by_cases hy : y = x
          · subst hy; rw [i1]; exact e.symm
          · have : (y : ℕ) ≠ x := fun e' => hy (Fin.ext e')
            have hyu : y = u := Fin.ext (by omega)
            subst hyu; rw [hCMinv]; exact h3
      have hdM : del C u M ≠ M := by rw [del_pred hCM, hu]; exact hxM
      have hdx : del C u x ≠ x := by
        rw [del_other hxm (by rw [hCxM]; exact hmM.ne'), hCxM]; exact hxM.symm
      refine ⟨u, hmov u le_rfl hmM.le, Or.inr ?_, ?_⟩
      · rw [hu]; unfold Allowed; omega
      · rcases hxout' with hh | hh
        · exact not_isBad_of_gap (a := x) (b := u) (c := M) hh hmM hdx (del_self C u) hdM
        · have hlt : (M : ℕ) + 1 < n := by omega
          have hfix : C ⟨M + 1, hlt⟩ = ⟨M + 1, hlt⟩ :=
            hfixout _ (fun e => hne1 (by rw [← e])) (Or.inr (by simp [Fin.lt_def]))
          refine not_isBad_of_gap (a := M) (b := ⟨M + 1, hlt⟩) (c := x) (by simp [Fin.lt_def])
            (by simp only [Fin.lt_def]; omega) hdM ?_ hdx
          have hbm : (⟨M + 1, hlt⟩ : Fin n) ≠ u := by
            intro e; have := congrArg Fin.val e; simp at this; omega
          rw [del_other hbm (by rw [hfix]; exact hbm), hfix]
    · have hCmM' : C m ≠ M := hCmM.resolve_left h3
      have hCm : C m ≠ m := hmov m le_rfl hmM.le
      rcases hxout' with hh | hh
      · refine ⟨m, hCm, Or.inl ?_, ?_⟩
        · rw [hCMinv]; unfold Allowed; omega
        · refine not_isBad_of_gap (a := x) (b := m) (c := M) hh hmM ?_ (del_self C m) ?_
          · rw [del_other hxm (fun e => by rw [e] at hCx; omega)]; exact hx
          · rw [del_pred hCM]; exact hCmM'
      · refine ⟨M, hmov M hmM.le le_rfl, Or.inr ?_, ?_⟩
        · rw [hCM]; unfold Allowed; omega
        · refine not_isBad_of_gap (a := m) (b := M) (c := x) hmM hh ?_ (del_self C M) ?_
          · rw [del_other hmM.ne hCmM']; exact hCm
          · by_cases e : C x = M
            · rw [del_pred e, hCM]; exact hxm.symm
            · rw [del_other hxM e]; exact hx

/-- Every good cycle has a point that can be struck by an allowed swap and leaves a good cycle. -/
theorem exists_strike {C : Perm (Fin n)} (hC : C.IsCycle) (hb : ¬ IsBad C) :
    ∃ v, C v ≠ v ∧ (Allowed (C⁻¹ v) v ∨ Allowed v (C v)) ∧ ¬ IsBad (del C v) := by
  obtain ⟨x, hx, hlong⟩ := exists_long hC hb
  by_cases h : IsBad (del C x)
  · obtain ⟨m, M, h | h⟩ := h
    · exact strike_aux hC hb hx h
    · rw [del_inv] at h
      obtain ⟨v, h1, h2, h3⟩ := strike_aux hC.inv (fun h' => hb (isBad_inv.1 h'))
        ((inv_apply_ne_iff C x).2 hx) h
      refine ⟨v, (inv_apply_ne_iff C v).1 h1, ?_, ?_⟩
      · rw [inv_inv] at h2
        exact h2.symm.imp Allowed.symm Allowed.symm
      · rw [← del_inv, isBad_inv] at h3; exact h3
  · exact ⟨x, hx, Or.inl hlong, h⟩

end NonadjacentSwaps
