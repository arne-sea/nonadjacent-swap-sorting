import NonadjacentSwaps.Cut
open Equiv Equiv.Perm

namespace NonadjacentSwaps
variable {n : ℕ}

/-- A cycle that runs `M → m → m+1 → ... → M` is the up shift. -/
theorem isUpShift_of_cycle {G : Perm (Fin n)} (hG : G.IsCycle) {m M : Fin n} (hmM : m < M)
    (h1 : G M = m) (h2 : ∀ x, m ≤ x → x < M → (G x : ℕ) = x + 1) : IsUpShift m M G := by
  refine ⟨hmM, h2, h1, ?_⟩
  have orb : ∀ k : ℕ, m ≤ (G ^ k) M ∧ (G ^ k) M ≤ M := by
    intro k
    induction k with
    | zero => simp [hmM.le]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih.2.lt_or_eq with h | h
      · have := h2 _ ih.1 h
        have a1 := ih.1
        simp only [Fin.le_def, Fin.lt_def] at *
        omega
      · rw [h, h1]; exact ⟨le_rfl, hmM.le⟩
  intro x hx
  by_contra hne
  obtain ⟨k, hk⟩ := hG.exists_pow_eq (x := M) (y := x) (by rw [h1]; exact hmM.ne) hne
  have := orb k
  rw [hk] at this
  rcases hx with h | h
  · exact absurd this.1 (not_le.2 h)
  · exact absurd this.2 (not_le.2 h)

theorem IsUpShift.apply_ne {m M : Fin n} {σ : Perm (Fin n)} (h : IsUpShift m M σ) {x : Fin n}
    (h1 : m ≤ x) (h2 : x ≤ M) : σ x ≠ x := by
  intro e
  rcases h2.lt_or_eq with h3 | h3
  · have := h.2.1 x h1 h3; rw [e] at this; omega
  · subst h3; have := h.2.2.1; rw [e] at this; exact h.1.ne this.symm

theorem IsUpShift.apply_ne_iff {m M : Fin n} {σ : Perm (Fin n)} (h : IsUpShift m M σ) (x : Fin n) :
    σ x ≠ x ↔ m ≤ x ∧ x ≤ M := by
  constructor
  · intro hx
    by_contra hc
    apply hx; apply h.2.2.2
    rw [not_and_or, not_le, not_le] at hc
    exact hc
  · rintro ⟨a, b⟩; exact h.apply_ne a b

theorem inv_apply_ne_iff (σ : Perm (Fin n)) (x : Fin n) : σ⁻¹ x ≠ x ↔ σ x ≠ x := by
  rw [Ne, Ne, inv_eq_iff_eq, eq_comm]

/-- The support of a bad cycle is a block. -/
theorem IsBad.block {σ : Perm (Fin n)} (h : IsBad σ) :
    ∃ m M : Fin n, m < M ∧ ∀ x, σ x ≠ x ↔ m ≤ x ∧ x ≤ M := by
  obtain ⟨m, M, h | h⟩ := h
  · exact ⟨m, M, h.1, h.apply_ne_iff⟩
  · exact ⟨m, M, h.1, fun x => by rw [← inv_apply_ne_iff, h.apply_ne_iff]⟩

/-- A permutation with a gap in its support is not a bad cycle. -/
theorem not_isBad_of_gap {σ : Perm (Fin n)} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (ha : σ a ≠ a) (hb : σ b = b) (hc : σ c ≠ c) : ¬ IsBad σ := by
  intro h
  obtain ⟨m, M, -, h⟩ := h.block
  exact ((h b).2 ⟨((h a).1 ha).1.trans hab.le, hbc.le.trans ((h c).1 hc).2⟩) hb

/-- Splitting a bad cycle by an allowed swap leaves a bad cycle. -/
theorem split_bad (C A B q : Perm (Fin n)) {i j : Fin n} (hij : (i : ℕ) + 2 ≤ j)
    (hC : IsBad C) (hCi : C i ≠ i) (hCj : C j ≠ j)
    (hq : ∀ y, C y ≠ y → y ≠ i → y ≠ j → q y = C y)
    (hAi : A i = C j) (hBj : B j = C i)
    (hA : ∀ y, A y ≠ y → A y = q y) (hB : ∀ y, B y ≠ y → B y = q y)
    (hAc : A = 1 ∨ A.IsCycle) (hBc : B = 1 ∨ B.IsCycle) : IsBad A ∨ IsBad B := by
  obtain ⟨m, M, h | h⟩ := hC
  · right
    have hi := (h.apply_ne_iff i).1 hCi
    have hj := (h.apply_ne_iff j).1 hCj
    have hiM : i < M := by simp only [Fin.lt_def, Fin.le_def] at *; omega
    have e1 := h.2.1 i hi.1 hiM
    have hBj' : (B j : ℕ) = i + 1 := by rw [hBj]; exact e1
    have hBne : B j ≠ j := by intro e; rw [e] at hBj'; omega
    have hBcyc : B.IsCycle := by
      rcases hBc with h1 | h1
      · rw [h1] at hBne; simp at hBne
      · exact h1
    -- the chain i+1, ..., j-1
    have chain : ∀ k : ℕ, ∀ x : Fin n, (x : ℕ) = i + 1 + k → x < j → B x ≠ x ∧ (B x : ℕ) = x + 1 := by
      intro k
      induction k with
      | zero =>
        intro x hx hxj
        have hxe : B j = x := Fin.ext (by omega)
        have hne : B x ≠ x := by
          intro e; rw [← hxe] at e; exact hBne (B.injective e)
        refine ⟨hne, ?_⟩
        rw [hB x hne, hq x]
        · apply h.2.1 <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · apply h.apply_ne <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · intro e; rw [e] at hx; omega
        · exact hxj.ne
      | succ k ih =>
        intro x hx hxj
        have hy : (i : ℕ) + 1 + k < n := by omega
        obtain ⟨h1, h2⟩ := ih ⟨i + 1 + k, hy⟩ rfl (by simp only [Fin.lt_def] at *; omega)
        have hxe : B ⟨i + 1 + k, hy⟩ = x := Fin.ext (by rw [h2, hx]; simp; omega)
        have hne : B x ≠ x := by
          intro e; rw [← hxe] at e; exact h1 (B.injective e)
        refine ⟨hne, ?_⟩
        rw [hB x hne, hq x]
        · apply h.2.1 <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · apply h.apply_ne <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · intro e; rw [e] at hx; omega
        · exact hxj.ne
    have hbd : (i : ℕ) + 1 < n := by omega
    refine ⟨⟨i + 1, hbd⟩, j, Or.inl (isUpShift_of_cycle hBcyc ?_ (Fin.ext hBj') ?_)⟩
    · simp only [Fin.lt_def]; omega
    · intro x hx hxj
      refine (chain (x - (i + 1)) x ?_ hxj).2
      simp only [Fin.le_def] at hx; omega
  · left
    -- here `C` goes down; `A⁻¹` runs i → i+1 → ... → j-1 → i
    have hC' : ∀ x, C x ≠ x ↔ m ≤ x ∧ x ≤ M := fun x => by rw [← inv_apply_ne_iff, h.apply_ne_iff]
    have hdown : ∀ x, m < x → x ≤ M → (C x : ℕ) + 1 = x := by
      intro x hx hxM
      have hb : (x : ℕ) - 1 < n := by omega
      have h1 : C⁻¹ ⟨x - 1, hb⟩ = x := by
        apply Fin.ext
        rw [h.2.1]
        · simp only [Fin.lt_def] at hx; simp; omega
        · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · simp only [Fin.lt_def, Fin.le_def] at *; omega
      rw [inv_eq_iff_eq] at h1
      rw [← h1]; simp only [Fin.lt_def] at hx; simp; omega
    have hi := (hC' i).1 hCi
    have hj := (hC' j).1 hCj
    have hAi' : (A i : ℕ) + 1 = j := by
      rw [hAi]; apply hdown _ _ hj.2; simp only [Fin.lt_def, Fin.le_def] at *; omega
    have hAne : A i ≠ i := by intro e; rw [e] at hAi'; omega
    have hAcyc : A.IsCycle := by
      rcases hAc with h1 | h1
      · rw [h1] at hAne; simp at hAne
      · exact h1
    have chain : ∀ k : ℕ, ∀ x : Fin n, (x : ℕ) + 1 + k = j → i < x → A x ≠ x ∧ (A x : ℕ) + 1 = x := by
      intro k
      induction k with
      | zero =>
        intro x hx hxi
        have hxe : A i = x := Fin.ext (by omega)
        have hne : A x ≠ x := by
          intro e; rw [← hxe] at e; exact hAne (A.injective e)
        refine ⟨hne, ?_⟩
        rw [hA x hne, hq x]
        · apply hdown <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · apply (hC' x).2; constructor <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · exact hxi.ne'
        · intro e; rw [e] at hx; omega
      | succ k ih =>
        intro x hx hxi
        have hy : (x : ℕ) + 1 < n := by omega
        obtain ⟨h1, h2⟩ := ih ⟨x + 1, hy⟩ (by simp; omega) (by simp only [Fin.lt_def] at *; omega)
        have hxe : A ⟨x + 1, hy⟩ = x := Fin.ext (by simp at h2; omega)
        have hne : A x ≠ x := by
          intro e; apply h1; have := A.injective (e.trans hxe.symm)
          rw [hxe]; exact this
        refine ⟨hne, ?_⟩
        rw [hA x hne, hq x]
        · apply hdown <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · apply (hC' x).2; constructor <;> · simp only [Fin.lt_def, Fin.le_def] at *; omega
        · exact hxi.ne'
        · intro e; rw [e] at hx; omega
    have hbd : (j : ℕ) - 1 < n := by omega
    refine ⟨i, ⟨j - 1, hbd⟩, Or.inr (isUpShift_of_cycle hAcyc.inv ?_ ?_ ?_)⟩
    · simp only [Fin.lt_def]; omega
    · rw [inv_eq_iff_eq]; apply Fin.ext; simp; omega
    · intro x hx hxj
      simp only [Fin.lt_def, Fin.le_def] at hx hxj
      have hb : (x : ℕ) + 1 < n := by omega
      have := (chain (j - 1 - (x + 1)) ⟨x + 1, hb⟩ (by simp; omega) (by simp only [Fin.lt_def]; omega)).2
      have e : A ⟨x + 1, hb⟩ = x := Fin.ext (by simpa using this)
      have : A⁻¹ x = ⟨x + 1, hb⟩ := by rw [inv_eq_iff_eq]; exact e.symm
      rw [this]

theorem cycleOf_ne {p : Perm (Fin n)} {i y : Fin n} (h : p.cycleOf i y ≠ y) :
    p.SameCycle i y ∧ p.cycleOf i y = p y := by
  by_cases hs : p.SameCycle i y
  · exact ⟨hs, hs.cycleOf_apply⟩
  · exact absurd (cycleOf_apply_of_not_sameCycle hs) h

/-- (A): one allowed swap lowers `F` by at most 1. -/
theorem F_le_step (p : Perm (Fin n)) {i j : Fin n} (h : Allowed i j) :
    F p ≤ F (p * swap i j) + 1 := by
  wlog hlt : (i : ℕ) + 2 ≤ j generalizing i j
  · rw [swap_comm]; exact this h.symm (h.resolve_left hlt)
  have hij : i ≠ j := by rintro rfl; omega
  by_cases hs : p.SameCycle i j
  · obtain ⟨A, B, h1, h2, hAi, hBj, -, hA, hB, hAc, hBc, -⟩ := split_data p hij hs.symm
    have hbad : bad (p.cycleOf j) ≤ bad A + bad B := by
      by_cases hC : IsBad (p.cycleOf j)
      · have hpi : p.cycleOf j i = p i := hs.symm.cycleOf_apply
        have hpj : p.cycleOf j j = p j := cycleOf_apply_self p j
        have hne : ∀ x, p.SameCycle j x → p.cycleOf j x ≠ x := by
          intro x hx hfix
          rw [hx.cycleOf_apply] at hfix
          have := hx.symm.eq_of_left hfix
          subst this
          exact hij (hs.eq_of_right hfix)
        have := split_bad (p.cycleOf j) A B (p * swap i j) hlt hC (hne i hs.symm)
          (hne j (SameCycle.refl _ _))
          (fun y hy hyi hyj => by
            rw [(cycleOf_ne hy).2, Perm.mul_apply, swap_apply_of_ne_of_ne hyi hyj])
          (by rw [hAi, hpj]) (by rw [hBj, hpi]) hA hB hAc hBc
        rw [bad_of hC]
        rcases this with h | h <;> rw [bad_of h] <;> omega
      · rw [bad_of_not hC]; omega
    unfold F; omega
  · obtain ⟨h1, h2⟩ := join_data p hs
    have a1 := bad_le_one (p.cycleOf i)
    have a2 := bad_le_one (p.cycleOf j)
    unfold F; omega

end NonadjacentSwaps
