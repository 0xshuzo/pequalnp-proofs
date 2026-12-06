import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25630 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (col : ℕ → ℕ → Fin 3),
  (((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   ∃ h : ℕ → ℕ → ℤ,
     (∀ i j : ℕ, i < R → j < C → h i j % 3 = ((col i j).val : ℤ)) ∧
     (∀ i j : ℕ, i < R → j + 1 < C → |h i (j + 1) - h i j| = 1) ∧
     (∀ i j : ℕ, i + 1 < R → j < C → |h (i + 1) j - h i j| = 1) ∧
     (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → h i j ≠ h (i + 1) (j + 1)) ∧
       (d i j = 2 → h i (j + 1) ≠ h (i + 1) j))) := by
  intro R C d col
  constructor
  · rintro ⟨hhor, hver, hdiag⟩
    let step : Fin 3 → Fin 3 → ℤ := fun a b => if (b.val + 3 - a.val) % 3 = 1 then 1 else -1
    have hstep_abs : ∀ a b : Fin 3, |step a b| = 1 := by decide
    have hstep_mod : ∀ a b : Fin 3, a ≠ b → ((a.val : ℤ) + step a b) % 3 = (b.val : ℤ) := by decide
    have hstep_sq : ∀ a b c e : Fin 3, a ≠ b → b ≠ e → a ≠ c → c ≠ e →
        step a b + step b e = step a c + step c e := by decide
    let h : ℕ → ℕ → ℤ := fun i j =>
      ((col 0 0).val : ℤ) +
        (∑ a ∈ Finset.range i, step (col a 0) (col (a + 1) 0)) +
        (∑ b ∈ Finset.range j, step (col i b) (col i (b + 1)))
    have hmod0 : ∀ i, i < R → 0 < C → h i 0 % 3 = ((col i 0).val : ℤ) := by
      intro i
      induction i with
      | zero =>
        intro _ _
        dsimp only [h]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have := (col 0 0).isLt
        omega
      | succ i ih =>
        intro hi hC
        have hprev := ih (by omega) hC
        have hdiff : h (i + 1) 0 = h i 0 + step (col i 0) (col (i + 1) 0) := by
          dsimp only [h]
          simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_succ]
          ring
        have hst := hstep_mod (col i 0) (col (i + 1) 0) (hver i 0 hi hC)
        rw [hdiff]
        omega
    have hmod : ∀ i j, i < R → j < C → h i j % 3 = ((col i j).val : ℤ) := by
      intro i j hi hj
      induction j with
      | zero => exact hmod0 i hi (by omega)
      | succ j ih =>
        have hprev := ih (by omega)
        have hdiff : h i (j + 1) = h i j + step (col i j) (col i (j + 1)) := by
          dsimp only [h]
          rw [Finset.sum_range_succ]
          ring
        have hst := hstep_mod (col i j) (col i (j + 1)) (hhor i j hi hj)
        rw [hdiff]
        omega
    have hstep_v : ∀ i j, i + 1 < R → j < C →
        h (i + 1) j - h i j = step (col i j) (col (i + 1) j) := by
      intro i j hi hj
      induction j with
      | zero =>
        dsimp only [h]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_succ]
        ring
      | succ j ih =>
        have hprev := ih (by omega)
        have h1 : h (i + 1) (j + 1) = h (i + 1) j + step (col (i + 1) j) (col (i + 1) (j + 1)) := by
          dsimp only [h]; rw [Finset.sum_range_succ (fun b => step (col (i + 1) b) (col (i + 1) (b + 1))) j]; ring
        have h2 : h i (j + 1) = h i j + step (col i j) (col i (j + 1)) := by
          dsimp only [h]; rw [Finset.sum_range_succ]; ring
        have hsq := hstep_sq (col i j) (col i (j + 1)) (col (i + 1) j) (col (i + 1) (j + 1))
          (hhor i j (by omega) hj) (hver i (j + 1) hi hj)
          (hver i j hi (by omega)) (hhor (i + 1) j hi hj)
        linarith
    refine ⟨h, hmod, ?_, ?_, ?_⟩
    · intro i j _ _
      have hdiff : h i (j + 1) - h i j = step (col i j) (col i (j + 1)) := by
        dsimp only [h]; rw [Finset.sum_range_succ]; ring
      rw [hdiff]
      exact hstep_abs _ _
    · intro i j hi hj
      rw [hstep_v i j hi hj]
      exact hstep_abs _ _
    · intro i j hi hj
      refine ⟨?_, ?_⟩
      · intro hd1 heq
        have hm1 := hmod i j (by omega) (by omega)
        have hm2 := hmod (i + 1) (j + 1) hi hj
        rw [heq] at hm1
        have hval : (col i j).val = (col (i + 1) (j + 1)).val := by omega
        exact (hdiag i j hi hj).1 hd1 (Fin.ext hval)
      · intro hd2 heq
        have hm1 := hmod i (j + 1) (by omega) hj
        have hm2 := hmod (i + 1) j hi (by omega)
        rw [heq] at hm1
        have hval : (col i (j + 1)).val = (col (i + 1) j).val := by omega
        exact (hdiag i j hi hj).2 hd2 (Fin.ext hval)
  · rintro ⟨h, hmod, hhor, hver, hdiag⟩
    have hne1 : ∀ x y : ℤ, |y - x| = 1 → x % 3 ≠ y % 3 := by
      intro x y habs
      have h1 : y - x = 1 ∨ y - x = -1 := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hpos | hneg
        · exact Or.inl hpos
        · exact Or.inr hneg
      rcases h1 with h1 | h1 <;> omega
    have hne2 : ∀ x m y : ℤ, |m - x| = 1 → |y - m| = 1 → x ≠ y → x % 3 ≠ y % 3 := by
      intro x m y h1 h2 hne
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with ha | ha <;>
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with hb | hb <;> omega
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj heq
      have h1 := hne1 (h i j) (h i (j + 1)) (hhor i j hi hj)
      rw [hmod i j hi (by omega), hmod i (j + 1) hi hj, heq] at h1
      exact h1 rfl
    · intro i j hi hj heq
      have h1 := hne1 (h i j) (h (i + 1) j) (hver i j hi hj)
      rw [hmod i j (by omega) hj, hmod (i + 1) j hi hj, heq] at h1
      exact h1 rfl
    · intro i j hi hj
      refine ⟨?_, ?_⟩
      · intro hd1 heq
        have h1 := hne2 (h i j) (h i (j + 1)) (h (i + 1) (j + 1))
          (hhor i j (by omega) hj) (hver i (j + 1) hi hj) ((hdiag i j hi hj).1 hd1)
        rw [hmod i j (by omega) (by omega), hmod (i + 1) (j + 1) hi hj, heq] at h1
        exact h1 rfl
      · intro hd2 heq
        have h1 := hne2 (h i (j + 1)) (h i j) (h (i + 1) j)
          (by rw [abs_sub_comm]; exact hhor i j (by omega) hj)
          (hver i j hi (by omega)) ((hdiag i j hi hj).2 hd2)
        rw [hmod i (j + 1) (by omega) hj, hmod (i + 1) j hi (by omega), heq] at h1
        exact h1 rfl
