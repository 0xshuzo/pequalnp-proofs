import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25597 : ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b →
  ((∃ col : ℕ → ℕ → Fin 3,
      (∀ i j : ℕ, i < a → j < b → col i j ≠ col ((i + 1) % a) j) ∧
      (∀ i j : ℕ, i < a → j + 1 < b → col i j ≠ col i (j + 1)) ∧
      (∀ i : ℕ, i < a → col i (b - 1) ≠ col ((a - i) % a) 0)) ↔ a % 2 = 0) := by
  intro a b ha hb
  constructor
  · rintro ⟨col, hrow, hcol, hwrap⟩
    let s : Fin 3 → Fin 3 → ℤ := fun x y => if y.val = (x.val + 1) % 3 then 1 else -1
    have hs_anti : ∀ x y : Fin 3, x ≠ y → s y x = -s x y := by decide
    have hs_sq : ∀ x0 x1 x2 x3 : Fin 3, x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x0 →
        s x0 x1 + s x1 x2 + s x2 x3 + s x3 x0 = 0 := by decide
    have hs_pm : ∀ x y : Fin 3, s x y = 1 ∨ s x y = -1 := by decide
    have hshift_sum : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.range a, f ((i + 1) % a) = ∑ i ∈ Finset.range a, f i := by
      intro f
      refine Finset.sum_bij (fun i _ => (i + 1) % a) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) ?_ ?_ (fun _ _ => rfl)
      · intro i1 hi1 i2 hi2 heq
        have h1 : i1 < a := Finset.mem_range.mp hi1
        have h2 : i2 < a := Finset.mem_range.mp hi2
        by_cases c1 : i1 + 1 < a <;> by_cases c2 : i2 + 1 < a
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
        · have : i2 + 1 = a := by omega
          rw [Nat.mod_eq_of_lt c1, this, Nat.mod_self] at heq; omega
        · have : i1 + 1 = a := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt c2] at heq; omega
        · omega
      · intro k hk
        have hk' : k < a := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · refine ⟨a - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [show a - 1 + 1 = a by omega, Nat.mod_self, hk0]
        · refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk']
    let W : ℕ → ℤ := fun j => ∑ i ∈ Finset.range a, s (col i j) (col ((i + 1) % a) j)
    have hW_step : ∀ j, j + 1 < b → W j = W (j + 1) := by
      intro j hj
      have hterm : ∀ i ∈ Finset.range a,
          (s (col i j) (col ((i + 1) % a) j) - s (col i (j + 1)) (col ((i + 1) % a) (j + 1))) +
          (s (col ((i + 1) % a) j) (col ((i + 1) % a) (j + 1)) - s (col i j) (col i (j + 1))) = 0 := by
        intro i hi
        have hi' : i < a := Finset.mem_range.mp hi
        have hi1 : (i + 1) % a < a := Nat.mod_lt _ (by omega)
        have hsq := hs_sq (col i j) (col ((i + 1) % a) j) (col ((i + 1) % a) (j + 1)) (col i (j + 1))
          (hrow i j hi' (by omega)) (hcol ((i + 1) % a) j hi1 hj)
          (Ne.symm (hrow i (j + 1) hi' (by omega))) (Ne.symm (hcol i j hi' hj))
        have ha1 := hs_anti (col i (j + 1)) (col ((i + 1) % a) (j + 1)) (hrow i (j + 1) hi' (by omega))
        have ha2 := hs_anti (col i j) (col i (j + 1)) (hcol i j hi' hj)
        linarith
      have hsum0 := Finset.sum_eq_zero hterm
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hshift_sum (fun i => s (col i j) (col i (j + 1))), sub_self, add_zero] at hsum0
      dsimp only [W]
      linarith
    have hW_eq : ∀ j, j < b → W j = W 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [← hW_step j hj, ih (by omega)]
    have hW_bm1 : W (b - 1) = W 0 := hW_eq (b - 1) (by omega)
    have hW_wrap : W (b - 1) + W 0 = 0 := by
      have hr1_eq : ∀ i, i < a → (a - (i + 1) % a) % a = a - 1 - i := by
        intro i hi
        by_cases hlast : i + 1 < a
        · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
        · have : i + 1 = a := by omega
          rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      have hr0_eq : ∀ i, i < a → ((a - 1 - i) + 1) % a = (a - i) % a := by
        intro i hi
        rw [show a - 1 - i + 1 = a - i by omega]
      have hterm : ∀ i ∈ Finset.range a,
          (s (col i (b - 1)) (col ((i + 1) % a) (b - 1)) +
           s (col (a - 1 - i) 0) (col ((a - 1 - i + 1) % a) 0)) +
          (s (col ((i + 1) % a) (b - 1)) (col ((a - (i + 1) % a) % a) 0) -
           s (col i (b - 1)) (col ((a - i) % a) 0)) = 0 := by
        intro i hi
        have hi' : i < a := Finset.mem_range.mp hi
        have hi1 : (i + 1) % a < a := Nat.mod_lt _ (by omega)
        have hsq := hs_sq (col i (b - 1)) (col ((i + 1) % a) (b - 1))
          (col (a - 1 - i) 0) (col ((a - i) % a) 0)
          (hrow i (b - 1) hi' (by omega))
          (by rw [← hr1_eq i hi']; exact hwrap ((i + 1) % a) hi1)
          (by rw [← hr0_eq i hi']; exact hrow (a - 1 - i) 0 (by omega) (by omega))
          (Ne.symm (hwrap i hi'))
        have ha := hs_anti (col i (b - 1)) (col ((a - i) % a) 0) (hwrap i hi')
        rw [hr1_eq i hi', hr0_eq i hi']
        linarith
      have hsum0 := Finset.sum_eq_zero hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hshift_sum (fun i => s (col i (b - 1)) (col ((a - i) % a) 0)), sub_self, add_zero] at hsum0
      have hrev : ∑ i ∈ Finset.range a, s (col (a - 1 - i) 0) (col ((a - 1 - i + 1) % a) 0) = W 0 := by
        dsimp only [W]
        refine Finset.sum_bij (fun i _ => a - 1 - i) (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) ?_ ?_ (fun _ _ => rfl)
        · intro i1 hi1 i2 hi2 heq
          have h1 := Finset.mem_range.mp hi1
          have h2 := Finset.mem_range.mp hi2
          omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨a - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hrev] at hsum0
      exact hsum0
    have hW0_zero : W 0 = 0 := by linarith
    have hpar : ∀ k : ℕ, (∑ i ∈ Finset.range k, s (col i 0) (col ((i + 1) % a) 0)) % 2 = (k : ℤ) % 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        rcases hs_pm (col k 0) (col ((k + 1) % a) 0) with h1 | hm1
        · rw [h1]; omega
        · rw [hm1]; omega
    have ha_par := hpar a
    change W 0 % 2 = (a : ℤ) % 2 at ha_par
    rw [hW0_zero] at ha_par
    omega
  · intro ha_even
    by_cases hb_even : b % 2 = 0
    · refine ⟨fun i j => ⟨(i + j) % 2, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hi _ heq
        have hv : (i + j) % 2 = ((i + 1) % a + j) % 2 := congrArg Fin.val heq
        by_cases h1 : i + 1 < a
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have : i + 1 = a := by omega
          rw [this, Nat.mod_self] at hv; omega
      · intro i j _ _ heq
        have hv : (i + j) % 2 = (i + (j + 1)) % 2 := congrArg Fin.val heq
        omega
      · intro i hi heq
        have hv : (i + (b - 1)) % 2 = ((a - i) % a + 0) % 2 := congrArg Fin.val heq
        by_cases hi0 : i = 0
        · rw [hi0, Nat.sub_zero, Nat.mod_self] at hv; omega
        · have hsub : a - i < a := by omega
          rw [Nat.mod_eq_of_lt hsub] at hv; omega
    · let col : ℕ → ℕ → Fin 3 := fun i j =>
        if j + 2 < b then ⟨(i + j) % 2, by omega⟩
        else if j + 2 = b then ⟨1 + i % 2, by omega⟩
        else if i % 2 = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩
      refine ⟨col, ?_, ?_, ?_⟩
      · intro i j hi hj heq
        have hpar_i : (i + 1) % a % 2 = 1 - i % 2 := by
          by_cases h1 : i + 1 < a
          · rw [Nat.mod_eq_of_lt h1]; omega
          · have : i + 1 = a := by omega
            rw [this, Nat.mod_self]; omega
        dsimp only [col] at heq
        split_ifs at heq <;> { have hv := congrArg Fin.val heq; dsimp only at hv; omega }
      · intro i j hi hj heq
        dsimp only [col] at heq
        split_ifs at heq <;> { have hv := congrArg Fin.val heq; dsimp only at hv; omega }
      · intro i hi heq
        have hpar_r : (a - i) % a % 2 = i % 2 := by
          by_cases hi0 : i = 0
          · rw [hi0, Nat.sub_zero, Nat.mod_self]
          · have hsub : a - i < a := by omega
            rw [Nat.mod_eq_of_lt hsub]; omega
        dsimp only [col] at heq
        split_ifs at heq <;> { have hv := congrArg Fin.val heq; dsimp only at hv; omega }
