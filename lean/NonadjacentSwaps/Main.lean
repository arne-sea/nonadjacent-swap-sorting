import NonadjacentSwaps.Strike
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

/-- Some allowed swap lowers `F`. -/
def Improvable (p : Perm (Fin n)) : Prop :=
  ∃ i j, Allowed i j ∧ (F (p * swap i j) + 1 ≤ F p ∨ F (swap i j * p) + 1 ≤ F p)

theorem Improvable.of_inv {p : Perm (Fin n)} (h : Improvable p⁻¹) : Improvable p := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨i, j, hij, ?_⟩
  have e1 : F (p⁻¹ * swap i j) = F (swap i j * p) := by rw [← F_inv]; simp
  have e2 : F (swap i j * p⁻¹) = F (p * swap i j) := by rw [← F_inv]; simp
  rw [e1, e2, F_inv] at h
  exact h.symm

/-- Case 1: a good cycle of length at least 2. -/
theorem improvable_of_good {p C : Perm (Fin n)} (hCp : C ∈ p.cycleFactorsFinset) (hb : ¬ IsBad C) :
    Improvable p := by
  have hC := (mem_cycleFactorsFinset_iff.1 hCp).1
  obtain ⟨v, hv, hal, hdel⟩ := exists_strike hC hb
  have hCe : C = p.cycleOf v := cycle_is_cycleOf (by simpa using hv) hCp
  have hCv : C v = p v := by rw [hCe]; exact cycleOf_apply_self p v
  have hCi : C⁻¹ v = p⁻¹ v := by rw [hCe, cycleOf_inv]; exact cycleOf_apply_self p⁻¹ v
  have hij : p⁻¹ v ≠ v := by rw [← hCi]; exact (inv_apply_ne_iff C v).2 hv
  have hs : p.SameCycle v (p⁻¹ v) := by simp [SameCycle.refl]
  obtain ⟨A, B, h1, h2, -, hB, -, -, -, -, -, -, hB1, hAB⟩ := split_data p hij hs
  have hB' : B = 1 := hB1 (by rw [hB]; simp)
  have hA : A = del C v := by
    rw [hB', mul_one] at hAB; rw [← hAB, ← hCe]; unfold del; rw [hCi]
  rw [← hCe, bad_of_not hb, hB', bad_of_not not_isBad_one, hA, bad_of_not hdel] at h2
  have hF : F (p * swap (p⁻¹ v) v) + 1 ≤ F p := by unfold F; omega
  rcases hal with h | h
  · exact ⟨p⁻¹ v, v, hCi ▸ h, Or.inl hF⟩
  · refine ⟨v, p v, hCv ▸ h, Or.inr ?_⟩
    rw [del_left]; exact hF

/-- Case 2: two bad cycles, the first to the left of the second. -/
theorem improvable_of_two_aux {p I J : Perm (Fin n)} (hI : I ∈ p.cycleFactorsFinset)
    (hJ : J ∈ p.cycleFactorsFinset) (hbI : IsBad I) (hbJ : IsBad J) {m s s' M : Fin n}
    (hms : m < s) (hsM : s' < M) (hss : s < s')
    (hbl : ∀ x, I x ≠ x ↔ m ≤ x ∧ x ≤ s) (hbl' : ∀ x, J x ≠ x ↔ s' ≤ x ∧ x ≤ M) : Improvable p := by
  have hIm : I m ≠ m := (hbl m).2 ⟨le_rfl, hms.le⟩
  have hJM : J M ≠ M := (hbl' M).2 ⟨hsM.le, le_rfl⟩
  have hIe : I = p.cycleOf m := cycle_is_cycleOf (by simpa using hIm) hI
  have hJe : J = p.cycleOf M := cycle_is_cycleOf (by simpa using hJM) hJ
  have hns : ¬ p.SameCycle m M := by
    intro h
    have h1 : I M = p M := by rw [hIe]; exact h.cycleOf_apply
    have h2 : J M = p M := by rw [hJe]; exact cycleOf_apply_self p M
    have h3 : I M ≠ M := by rw [h1, ← h2]; exact hJM
    exact absurd ((hbl M).1 h3).2 (not_le.2 (hss.trans hsM))
  obtain ⟨h1, h2⟩ := join_data p hns
  rw [← hIe, ← hJe, bad_of hbI, bad_of hbJ] at h2
  have hJM' := (hbl' (J M)).1 (fun e => hJM (J.injective e))
  have hIm' := (hbl (I m)).1 (fun e => hIm (I.injective e))
  have hDm : (I * J * swap m M) m = J M := by
    simp only [Perm.mul_apply, swap_apply_left]
    by_contra hne
    exact absurd ((hbl _).1 hne).2 (not_le.2 (hss.trans_le hJM'.1))
  have hDM : (I * J * swap m M) M = I m := by
    simp only [Perm.mul_apply, swap_apply_right]
    congr 1
    by_contra hne
    exact absurd ((hbl' _).1 hne).1 (not_le.2 (hms.trans hss))
  have hD : ¬ IsBad (I * J * swap m M) := by
    generalize I * J * swap m M = D at hDm hDM
    simp only [Fin.lt_def, Fin.le_def] at hms hsM hss hJM' hIm'
    rintro ⟨a, b, h | h⟩
    · have hM : D M ≠ M := by rw [hDM]; intro e; rw [e] at hIm'; omega
      have hm : D m ≠ m := by rw [hDm]; intro e; rw [e] at hJM'; omega
      have a1 := (h.apply_ne_iff M).1 hM
      have a2 := (h.apply_ne_iff m).1 hm
      simp only [Fin.le_def] at a1 a2
      have := h.2.1 m a2.1 (by simp only [Fin.lt_def]; omega)
      rw [hDm] at this; omega
    · have hinv : D⁻¹ (I m) = M := by rw [inv_eq_iff_eq]; exact hDM.symm
      have hM : D⁻¹ M ≠ M := by
        rw [inv_apply_ne_iff, hDM]; intro e; rw [e] at hIm'; omega
      have he : D⁻¹ (I m) ≠ I m := by rw [hinv]; intro e; rw [← e] at hIm'; omega
      have a1 := (h.apply_ne_iff M).1 hM
      have a2 := (h.apply_ne_iff _).1 he
      simp only [Fin.le_def] at a1 a2
      have := h.2.1 (I m) a2.1 (by simp only [Fin.lt_def]; omega)
      rw [hinv] at this; omega
  rw [bad_of_not hD] at h2
  refine ⟨m, M, Or.inl ?_, Or.inl ?_⟩
  · simp only [Fin.lt_def] at *; omega
  · unfold F; omega

theorem improvable_of_two {p I J : Perm (Fin n)} (hI : I ∈ p.cycleFactorsFinset)
    (hJ : J ∈ p.cycleFactorsFinset) (hne : I ≠ J) (hbI : IsBad I) (hbJ : IsBad J) : Improvable p := by
  have hd : I.Disjoint J := cycleFactorsFinset_pairwise_disjoint p hI hJ hne
  obtain ⟨m, s, hms, hbl⟩ := hbI.block
  obtain ⟨s', M, hsM, hbl'⟩ := hbJ.block
  rcases lt_or_ge s s' with h | h
  · exact improvable_of_two_aux hI hJ hbI hbJ hms hsM h hbl hbl'
  · have h' : M < m := by
      by_contra hc
      rw [not_lt] at hc
      rcases le_total m s' with h1 | h1
      · rcases hd s' with e | e
        · exact (hbl s').2 ⟨h1, h⟩ e
        · exact (hbl' s').2 ⟨le_rfl, hsM.le⟩ e
      · rcases hd m with e | e
        · exact (hbl m).2 ⟨le_rfl, hms.le⟩ e
        · exact (hbl' m).2 ⟨h1, hc⟩ e
    exact improvable_of_two_aux hJ hI hbJ hbI hsM hms h' hbl' hbl

theorem numBad_of_isCycle {p : Perm (Fin n)} (hc : p.IsCycle) : numBad p = bad p := by
  classical
  unfold numBad bad
  rw [hc.cycleFactorsFinset_eq_singleton, Finset.filter_singleton]
  split_ifs <;> simp

/-- Joining the only bad cycle with a fixed point to a good cycle. -/
theorem improvable_of_join {p : Perm (Fin n)} (hc : p.IsCycle) (hb : IsBad p) {a x : Fin n}
    (hal : Allowed a x) (ha : p a ≠ a) (hx : p x = x) (hD : ¬ IsBad (p * swap a x)) :
    Improvable p := by
  have hns : ¬ p.SameCycle a x := by
    intro h; have := h.eq_of_right hx; subst this; exact ha hx
  obtain ⟨h1, h2⟩ := join_data p hns
  rw [hc.cycleOf_eq ha, (cycleOf_eq_one_iff p).2 hx, mul_one, bad_of hb, bad_of_not not_isBad_one,
    bad_of_not hD, numBad_of_isCycle hc, bad_of hb] at h2
  refine ⟨a, x, hal, Or.inl ?_⟩
  unfold F; rw [numBad_of_isCycle hc, bad_of hb]; omega

/-- Cases 3 and 4: `p` is a single up shift. -/
theorem improvable_of_up (h5 : 5 ≤ n) {p : Perm (Fin n)} (hc : p.IsCycle) {m M : Fin n}
    (h : IsUpShift m M p) : Improvable p := by
  have hb : IsBad p := ⟨m, M, Or.inl h⟩
  have hmM : (m : ℕ) < M := h.1
  have hpM : p M = m := h.2.2.1
  have hpm : (p m : ℕ) = m + 1 := h.2.1 m le_rfl h.1
  have val : ∀ a x y : Fin n, y ≠ a → y ≠ x → (p * swap a x) y = p y := by
    intro a x y h1 h2; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have vala : ∀ a x : Fin n, (p * swap a x) a = p x := by intro a x; simp
  have valx : ∀ a x : Fin n, (p * swap a x) x = p a := by intro a x; simp
  by_cases c1 : 2 ≤ (m : ℕ)
  · -- fixed point 0 with a gap to the block
    have h0 : 0 < n := by omega
    have hx : p ⟨0, h0⟩ = ⟨0, h0⟩ := h.2.2.2 _ (Or.inl (by simp only [Fin.lt_def]; omega))
    have hg : (m : ℕ) - 1 < n := by omega
    have hgf : p ⟨m - 1, hg⟩ = ⟨m - 1, hg⟩ := h.2.2.2 _ (Or.inl (by simp only [Fin.lt_def]; omega))
    refine improvable_of_join hc hb (a := M) (x := ⟨0, h0⟩) (Or.inr (by simp; omega))
      (h.apply_ne h.1.le le_rfl) hx ?_
    refine not_isBad_of_gap (a := ⟨0, h0⟩) (b := ⟨m - 1, hg⟩) (c := m) ?_ ?_ ?_ ?_ ?_
    · simp only [Fin.lt_def]; omega
    · simp only [Fin.lt_def]; omega
    · rw [valx, hpM]; intro e; have := congrArg Fin.val e; simp at this; omega
    · rw [val _ _ _ ?_ ?_, hgf]
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · intro e; have := congrArg Fin.val e; simp at this; omega
    · rw [val _ _ _ h.1.ne ?_]
      · exact h.apply_ne le_rfl h.1.le
      · intro e; have := congrArg Fin.val e; simp at this; omega
  by_cases c2 : (M : ℕ) + 3 ≤ n
  · -- fixed point n - 1 with a gap to the block
    have hl : n - 1 < n := by omega
    have hx : p ⟨n - 1, hl⟩ = ⟨n - 1, hl⟩ := h.2.2.2 _ (Or.inr (by simp only [Fin.lt_def]; omega))
    have hg : (M : ℕ) + 1 < n := by omega
    have hgf : p ⟨M + 1, hg⟩ = ⟨M + 1, hg⟩ := h.2.2.2 _ (Or.inr (by simp only [Fin.lt_def]; omega))
    refine improvable_of_join hc hb (a := m) (x := ⟨n - 1, hl⟩) (Or.inl (by simp; omega))
      (h.apply_ne le_rfl h.1.le) hx ?_
    refine not_isBad_of_gap (a := M) (b := ⟨M + 1, hg⟩) (c := ⟨n - 1, hl⟩) ?_ ?_ ?_ ?_ ?_
    · simp only [Fin.lt_def]; omega
    · simp only [Fin.lt_def]; omega
    · rw [val _ _ _ h.1.ne' ?_]
      · exact h.apply_ne h.1.le le_rfl
      · intro e; have := congrArg Fin.val e; simp at this; omega
    · rw [val _ _ _ ?_ ?_, hgf]
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · intro e; have := congrArg Fin.val e; simp at this; omega
    · rw [valx]; intro e; rw [e] at hpm; simp at hpm; omega
  -- now the block has at least three points
  by_cases c3 : (M : ℕ) + 1 < n
  · set x : Fin n := ⟨M + 1, c3⟩ with hxdef
    have hxv : (x : ℕ) = M + 1 := rfl
    have hx : p x = x := h.2.2.2 _ (Or.inr (by simp only [Fin.lt_def]; omega))
    refine improvable_of_join hc hb (a := m) (x := x) (Or.inl (by omega))
      (h.apply_ne le_rfl h.1.le) hx ?_
    have e1 : (p * swap m x) m = x := by rw [vala, hx]
    have e2 : (p * swap m x) x = p m := valx m x
    generalize p * swap m x = D at e1 e2
    have n1 : D m ≠ m := by rw [e1]; intro e; rw [e] at hxv; omega
    have n2 : D x ≠ x := by rw [e2]; intro e; rw [e] at hpm; omega
    rintro ⟨a, b, g | g⟩
    · have a1 := (g.apply_ne_iff m).1 n1
      have a2 := (g.apply_ne_iff x).1 n2
      simp only [Fin.le_def] at a1 a2
      have := g.2.1 m a1.1 (by simp only [Fin.lt_def]; omega)
      rw [e1] at this; omega
    · have i2 : D⁻¹ (p m) = x := by rw [inv_eq_iff_eq]; exact e2.symm
      have n3 : D⁻¹ (p m) ≠ p m := by rw [i2]; intro e; rw [← e] at hpm; omega
      have a1 := (g.apply_ne_iff _).1 n3
      have a2 := (g.apply_ne_iff x).1 ((inv_apply_ne_iff D x).2 n2)
      simp only [Fin.le_def] at a1 a2
      have := g.2.1 (p m) a1.1 (by simp only [Fin.lt_def]; omega)
      rw [i2] at this; omega
  by_cases c4 : 1 ≤ (m : ℕ)
  · have hxl : (m : ℕ) - 1 < n := by omega
    have hal : (m : ℕ) + 1 < n := by omega
    set x : Fin n := ⟨m - 1, hxl⟩ with hxdef
    set a : Fin n := ⟨m + 1, hal⟩ with hadef
    have hxv : (x : ℕ) = m - 1 := rfl
    have hav : (a : ℕ) = m + 1 := rfl
    have hx : p x = x := h.2.2.2 _ (Or.inl (by simp only [Fin.lt_def]; omega))
    have hpa : (p a : ℕ) = a + 1 :=
      h.2.1 a (by simp only [Fin.le_def]; omega) (by simp only [Fin.lt_def]; omega)
    have hpm' : p m = a := Fin.ext (by omega)
    refine improvable_of_join hc hb (a := a) (x := x) (Or.inr (by omega))
      (by intro e; rw [e] at hpa; omega) hx ?_
    have e1 : (p * swap a x) x = p a := valx a x
    have e2 : (p * swap a x) m = a := by
      rw [val _ _ _ ?_ ?_, hpm']
      · intro e; have := congrArg Fin.val e; omega
      · intro e; have := congrArg Fin.val e; omega
    have e3 : (p * swap a x) M = m := by
      rw [val _ _ _ ?_ ?_, hpM]
      · intro e; have := congrArg Fin.val e; omega
      · intro e; have := congrArg Fin.val e; omega
    generalize p * swap a x = D at e1 e2 e3
    have n1 : D x ≠ x := by rw [e1]; intro e; rw [e] at hpa; omega
    have n2 : D m ≠ m := by rw [e2]; intro e; rw [e] at hav; omega
    have n3 : D M ≠ M := by rw [e3]; exact h.1.ne
    rintro ⟨c, d, g | g⟩
    · have a1 := (g.apply_ne_iff x).1 n1
      have a2 := (g.apply_ne_iff m).1 n2
      simp only [Fin.le_def] at a1 a2
      have := g.2.1 x a1.1 (by simp only [Fin.lt_def]; omega)
      rw [e1] at this; omega
    · have i2 : D⁻¹ a = m := by rw [inv_eq_iff_eq]; exact e2.symm
      have n4 : D⁻¹ a ≠ a := by rw [i2]; intro e; rw [← e] at hav; omega
      have a1 := (g.apply_ne_iff a).1 n4
      have a2 := (g.apply_ne_iff M).1 ((inv_apply_ne_iff D M).2 n3)
      simp only [Fin.le_def] at a1 a2
      have := g.2.1 a a1.1 (by simp only [Fin.lt_def]; omega)
      rw [i2] at this; omega
  -- Case 4: all positions
  have hm0 : (m : ℕ) = 0 := by omega
  have k0 : 0 < n := by omega
  have k1 : 1 < n := by omega
  have k2 : 2 < n := by omega
  have k3 : 3 < n := by omega
  have p0 : p ⟨0, k0⟩ = ⟨1, k1⟩ := Fin.ext (by
    rw [h.2.1 _ (by simp only [Fin.le_def]; omega) (by simp only [Fin.lt_def]; omega)])
  have p2 : p ⟨2, k2⟩ = ⟨3, k3⟩ := Fin.ext (by
    rw [h.2.1 _ (by simp only [Fin.le_def]; omega) (by simp only [Fin.lt_def]; omega)])
  have hij : (⟨0, k0⟩ : Fin n) ≠ ⟨2, k2⟩ := by simp
  have hs : p.SameCycle ⟨2, k2⟩ ⟨0, k0⟩ := hc.sameCycle (by rw [p2]; simp) (by rw [p0]; simp)
  obtain ⟨A, B, h1, h2, hA, hB, hd, -⟩ := split_data p hij hs
  rw [p2] at hA
  rw [p0] at hB
  have hA1 : A ⟨1, k1⟩ = ⟨1, k1⟩ := by
    rcases hd ⟨1, k1⟩ with e | e
    · exact e
    · exfalso
      have := B.injective (hB.trans e.symm); simp at this
  have hbA : ¬ IsBad A := by
    refine not_isBad_of_gap (a := ⟨0, k0⟩) (b := ⟨1, k1⟩) (c := ⟨3, k3⟩) (by simp [Fin.lt_def])
      (by simp [Fin.lt_def]) (by rw [hA]; simp) hA1 ?_
    intro e
    have := A.injective (hA.trans e.symm); simp at this
  have hbB := bad_le_one B
  rw [hc.cycleOf_eq (by rw [p2]; simp), numBad_of_isCycle hc, bad_of hb, bad_of_not hbA] at h2
  refine ⟨⟨0, k0⟩, ⟨2, k2⟩, Or.inl (by simp), Or.inl ?_⟩
  unfold F
  rw [numBad_of_isCycle hc, bad_of hb]; omega

/-- (B): for `n ≥ 5` every `p ≠ 1` can be improved. -/
theorem improvable (h5 : 5 ≤ n) {p : Perm (Fin n)} (hp : p ≠ 1) : Improvable p := by
  by_cases h1 : ∃ C ∈ p.cycleFactorsFinset, ¬ IsBad C
  · obtain ⟨C, hC, hb⟩ := h1; exact improvable_of_good hC hb
  have hall : ∀ C ∈ p.cycleFactorsFinset, IsBad C := fun C hC => by
    by_contra hb; exact h1 ⟨C, hC, hb⟩
  by_cases h2 : ∃ I ∈ p.cycleFactorsFinset, ∃ J ∈ p.cycleFactorsFinset, I ≠ J
  · obtain ⟨I, hI, J, hJ, hne⟩ := h2
    exact improvable_of_two hI hJ hne (hall I hI) (hall J hJ)
  obtain ⟨C, hC⟩ : p.cycleFactorsFinset.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, cycleFactorsFinset_eq_empty_iff]; exact hp
  have hsing : p.cycleFactorsFinset = {C} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hC, fun D hD => by by_contra hne; exact h2 ⟨D, hD, C, hC, hne⟩⟩
  obtain ⟨hc, rfl⟩ := cycleFactorsFinset_eq_singleton_iff.1 hsing
  obtain ⟨m, M, h | h⟩ := hall p hC
  · exact improvable_of_up h5 hc h
  · exact (improvable_of_up h5 hc.inv h).of_inv

/-- `p` is a product of `k` allowed swaps. -/
def IsProductOf (p : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ l : List (Fin n × Fin n), (∀ t ∈ l, Allowed t.1 t.2) ∧
    (l.map fun t => swap t.1 t.2).prod = p ∧ l.length = k

theorem F_one : F (1 : Perm (Fin n)) = 0 := by simp [F, cost, numBad]

theorem F_le_of_isProductOf {p : Perm (Fin n)} {k : ℕ} (h : IsProductOf p k) : F p ≤ k := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  induction l using List.reverseRecOn with
  | nil => simp [F_one]
  | append_singleton l t ih =>
    have h1 := ih fun s hs => hl s (List.mem_append_left _ hs)
    have h2 := F_le_step ((l ++ [t]).map fun t => swap t.1 t.2).prod (hl t (by simp))
    have h3 : ((l ++ [t]).map fun t => swap t.1 t.2).prod * swap t.1 t.2 =
        (l.map fun t => swap t.1 t.2).prod := by simp [mul_assoc]
    rw [h3] at h2
    simp only [List.length_append, List.length_singleton]; omega

theorem IsProductOf.mul_right {p : Perm (Fin n)} {k : ℕ} {i j : Fin n} (hij : Allowed i j)
    (h : IsProductOf (p * swap i j) k) : IsProductOf p (k + 1) := by
  obtain ⟨l, hl, h1, h2⟩ := h
  refine ⟨l ++ [(i, j)], ?_, ?_, by simp [h2]⟩
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hl t h
    · simp at h; subst h; exact hij
  · simp [h1, mul_assoc]

theorem IsProductOf.mul_left {p : Perm (Fin n)} {k : ℕ} {i j : Fin n} (hij : Allowed i j)
    (h : IsProductOf (swap i j * p) k) : IsProductOf p (k + 1) := by
  obtain ⟨l, hl, h1, h2⟩ := h
  refine ⟨(i, j) :: l, ?_, ?_, by simp [h2]⟩
  · intro t ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact hij
    · exact hl t h
  · simp [h1, ← mul_assoc]

theorem exists_isProductOf (h5 : 5 ≤ n) : ∀ (N : ℕ) (p : Perm (Fin n)), F p ≤ N →
    ∃ k ≤ F p, IsProductOf p k := by
  intro N
  induction N with
  | zero =>
    intro p hp
    by_cases h1 : p = 1
    · subst h1; exact ⟨0, by simp, [], by simp, by simp, rfl⟩
    · obtain ⟨i, j, -, h | h⟩ := improvable h5 h1 <;> omega
  | succ N ih =>
    intro p hp
    by_cases h1 : p = 1
    · subst h1; exact ⟨0, by simp, [], by simp, by simp, rfl⟩
    · obtain ⟨i, j, hij, h | h⟩ := improvable h5 h1
      · obtain ⟨k, hk, hw⟩ := ih (p * swap i j) (by omega)
        exact ⟨k + 1, by omega, hw.mul_right hij⟩
      · obtain ⟨k, hk, hw⟩ := ih (swap i j * p) (by omega)
        exact ⟨k + 1, by omega, hw.mul_left hij⟩

/-- Number of cycles of `p`, fixed points counted. -/
def numCycles (p : Perm (Fin n)) : ℕ :=
  p.cycleFactorsFinset.card + (Finset.univ.filter fun x => p x = x).card

theorem cost_add_numCycles (p : Perm (Fin n)) : cost p + numCycles p = n := by
  have h1 : cost p + p.cycleFactorsFinset.card = p.supportFinset.card := by
    rw [← sum_cycleType, cycleType_def]
    unfold cost
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ hτ
    have := (mem_cycleFactorsFinset_iff.1 hτ).1.two_le_card_supportFinset
    simp only [Function.comp_apply]; omega
  have h2 : p.supportFinset.card + (Finset.univ.filter fun x => p x = x).card = n := by
    have h3 : p.supportFinset = Finset.univ.filter fun x => ¬ p x = x := by ext x; simp
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun x => p x = x)
    rw [h3]; simp at h4 ⊢; omega
  unfold numCycles; omega

/-- **Theorem.** For `n ≥ 5` the least number of allowed swaps whose product is `p`
is `n - c(p) + 2 ⌈b(p) / 2⌉`. (In `ℕ`, `(b + 1) / 2` is `⌈b / 2⌉`.) -/
theorem distance_formula (h5 : 5 ≤ n) (p : Perm (Fin n)) :
    IsLeast {k | IsProductOf p k} (n - numCycles p + 2 * ((numBad p + 1) / 2)) := by
  have hF : n - numCycles p + 2 * ((numBad p + 1) / 2) = F p := by
    have := cost_add_numCycles p; unfold F; omega
  rw [hF]
  refine ⟨?_, fun k hk => F_le_of_isProductOf hk⟩
  obtain ⟨k, hk, hw⟩ := exists_isProductOf h5 _ p le_rfl
  have := F_le_of_isProductOf hw
  have e : k = F p := le_antisymm hk this
  exact e ▸ hw

end NonadjacentSwaps

#print axioms NonadjacentSwaps.distance_formula
