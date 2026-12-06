import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25613 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (col : ℕ → ℕ → Fin 3),
  ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) →
  (∀ i j0 j1 : ℕ, i + 1 < R → j0 ≤ j1 → j1 < C → (∀ j : ℕ, j0 ≤ j → j < j1 → d i j ≠ 0) →
     (col (i + 1) j0 = col i j0 + 1 ↔ col (i + 1) j1 = col i j1 + 1)) ∧
  (∀ j i0 i1 : ℕ, j + 1 < C → i0 ≤ i1 → i1 < R → (∀ i : ℕ, i0 ≤ i → i < i1 → d i j ≠ 0) →
     (col i0 (j + 1) = col i0 j + 1 ↔ col i1 (j + 1) = col i1 j + 1)) := by
  intro R C d col
  rintro ⟨hhor, hver, hdiag⟩
  have hsq_h : ∀ (a b c e x : Fin 3),
      a ≠ b → c ≠ e → a ≠ c → b ≠ e → x ≠ 0 →
      (x = 1 → a ≠ e) → (x = 2 → b ≠ c) →
      (c = a + 1 ↔ e = b + 1) := by decide
  have hsq_v : ∀ (a b c e x : Fin 3),
      a ≠ b → c ≠ e → a ≠ c → b ≠ e → x ≠ 0 →
      (x = 1 → a ≠ e) → (x = 2 → b ≠ c) →
      (b = a + 1 ↔ e = c + 1) := by decide
  constructor
  · intro i j0 j1 hi hle hj1 hall
    induction j1 with
    | zero =>
      have : j0 = 0 := by omega
      subst this; exact Iff.rfl
    | succ j1 ih =>
      by_cases h0 : j0 = j1 + 1
      · subst h0; exact Iff.rfl
      · have hprev := ih (by omega) (by omega) (fun j h1 h2 => hall j h1 (by omega))
        have hstep := hsq_h (col i j1) (col i (j1 + 1)) (col (i + 1) j1) (col (i + 1) (j1 + 1)) (d i j1)
          (hhor i j1 (by omega) hj1) (hhor (i + 1) j1 hi hj1)
          (hver i j1 hi (by omega)) (hver i (j1 + 1) hi hj1)
          (hall j1 (by omega) (by omega))
          (hdiag i j1 hi hj1).1 (hdiag i j1 hi hj1).2
        exact hprev.trans hstep
  · intro j i0 i1 hj hle hi1 hall
    induction i1 with
    | zero =>
      have : i0 = 0 := by omega
      subst this; exact Iff.rfl
    | succ i1 ih =>
      by_cases h0 : i0 = i1 + 1
      · subst h0; exact Iff.rfl
      · have hprev := ih (by omega) (by omega) (fun i h1 h2 => hall i h1 (by omega))
        have hstep := hsq_v (col i1 j) (col i1 (j + 1)) (col (i1 + 1) j) (col (i1 + 1) (j + 1)) (d i1 j)
          (hhor i1 j (by omega) hj) (hhor (i1 + 1) j hi1 hj)
          (hver i1 j hi1 (by omega)) (hver i1 (j + 1) hi1 hj)
          (hall i1 (by omega) (by omega))
          (hdiag i1 j hi1 hj).1 (hdiag i1 j hi1 hj).2
        exact hprev.trans hstep
