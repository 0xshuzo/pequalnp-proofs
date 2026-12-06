import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27172

def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 7), (0, 13), (1, 5), (1, 6), (2, 14), (2, 16), (2, 17), (3, 11), (3, 12), (3, 15), (3, 18), (4, 8), (4, 9), (4, 11), (4, 15), (5, 6), (5, 12), (5, 14), (5, 18), (6, 10), (7, 10), (7, 13), (8, 12), (8, 16), (8, 17), (9, 14), (9, 16), (9, 18), (10, 13), (10, 17), (11, 12), (11, 15), (15, 18)]

lemma no_col_norm (col : ℕ → Fin 3) (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    (hc3 : col 3 = 0) (hc11 : col 11 = 1) (hc15 : col 15 = 2) : False := by
  have he : ∀ u v, (u, v) ∈ edges → col u ≠ col v := fun u v h => hcol (u, v) h
  have hc4 : col 4 = 0 := by
    have h1 := he 4 11 (by decide); have h2 := he 4 15 (by decide)
    rw [hc11] at h1; rw [hc15] at h2
    omega
  have hc12 : col 12 = 2 := by
    have h1 := (he 11 12 (by decide)).symm; have h2 := (he 3 12 (by decide)).symm
    rw [hc11] at h1; rw [hc3] at h2
    omega
  have hc8 : col 8 = 1 := by
    have h1 := (he 4 8 (by decide)).symm; have h2 := he 8 12 (by decide)
    rw [hc4] at h1; rw [hc12] at h2
    omega
  have hc18 : col 18 = 1 := by
    have h1 := (he 3 18 (by decide)).symm; have h2 := (he 15 18 (by decide)).symm
    rw [hc3] at h1; rw [hc15] at h2
    omega
  have hc5 : col 5 = 0 := by
    have h1 := he 5 12 (by decide); have h2 := he 5 18 (by decide)
    rw [hc12] at h1; rw [hc18] at h2
    omega
  have hc9 : col 9 = 2 := by
    have h1 := he 9 18 (by decide); have h2 := (he 4 9 (by decide)).symm
    rw [hc18] at h1; rw [hc4] at h2
    omega
  have hc14 : col 14 = 1 := by
    have h1 := (he 9 14 (by decide)).symm; have h2 := (he 5 14 (by decide)).symm
    rw [hc9] at h1; rw [hc5] at h2
    omega
  have hc16 : col 16 = 0 := by
    have h1 := (he 8 16 (by decide)).symm; have h2 := (he 9 16 (by decide)).symm
    rw [hc8] at h1; rw [hc9] at h2
    omega
  have hc2 : col 2 = 2 := by
    have h1 := he 2 16 (by decide); have h2 := he 2 14 (by decide)
    rw [hc16] at h1; rw [hc14] at h2
    omega
  have hc17 : col 17 = 0 := by
    have h1 := (he 8 17 (by decide)).symm; have h2 := (he 2 17 (by decide)).symm
    rw [hc8] at h1; rw [hc2] at h2
    omega
  rcases (by omega : col 10 = 0 ∨ col 10 = 1 ∨ col 10 = 2) with hc10 | hc10 | hc10
  ·
    have h := he 10 17 (by decide); rw [hc10, hc17] at h; exact h rfl
  ·
    have hc6 : col 6 = 2 := by
      have h1 := he 6 10 (by decide); have h2 := (he 5 6 (by decide)).symm
      rw [hc10] at h1; rw [hc5] at h2
      omega
    have hc1 : col 1 = 1 := by
      have h1 := he 1 5 (by decide); have h2 := he 1 6 (by decide)
      rw [hc5] at h1; rw [hc6] at h2
      omega
    rcases (by omega : col 0 = 0 ∨ col 0 = 1 ∨ col 0 = 2) with hc0 | hc0 | hc0
    ·
      have hc7 : col 7 = 2 := by
        have h1 := (he 0 7 (by decide)).symm; have h2 := he 7 10 (by decide)
        rw [hc0] at h1; rw [hc10] at h2
        omega
      have h0 := (he 0 13 (by decide)).symm; have h1 := (he 10 13 (by decide)).symm; have h2 := (he 7 13 (by decide)).symm
      rw [hc0] at h0; rw [hc10] at h1; rw [hc7] at h2; omega
    ·
      have h := he 0 1 (by decide); rw [hc0, hc1] at h; exact h rfl
    ·
      have hc7 : col 7 = 0 := by
        have h1 := (he 0 7 (by decide)).symm; have h2 := he 7 10 (by decide)
        rw [hc0] at h1; rw [hc10] at h2
        omega
      have h0 := (he 7 13 (by decide)).symm; have h1 := (he 10 13 (by decide)).symm; have h2 := (he 0 13 (by decide)).symm
      rw [hc7] at h0; rw [hc10] at h1; rw [hc0] at h2; omega
  ·
    have hc6 : col 6 = 1 := by
      have h1 := he 6 10 (by decide); have h2 := (he 5 6 (by decide)).symm
      rw [hc10] at h1; rw [hc5] at h2
      omega
    have hc1 : col 1 = 2 := by
      have h1 := he 1 5 (by decide); have h2 := he 1 6 (by decide)
      rw [hc5] at h1; rw [hc6] at h2
      omega
    rcases (by omega : col 0 = 0 ∨ col 0 = 1 ∨ col 0 = 2) with hc0 | hc0 | hc0
    ·
      have hc7 : col 7 = 1 := by
        have h1 := (he 0 7 (by decide)).symm; have h2 := he 7 10 (by decide)
        rw [hc0] at h1; rw [hc10] at h2
        omega
      have h0 := (he 0 13 (by decide)).symm; have h1 := (he 7 13 (by decide)).symm; have h2 := (he 10 13 (by decide)).symm
      rw [hc0] at h0; rw [hc7] at h1; rw [hc10] at h2; omega
    ·
      have hc7 : col 7 = 0 := by
        have h1 := (he 0 7 (by decide)).symm; have h2 := he 7 10 (by decide)
        rw [hc0] at h1; rw [hc10] at h2
        omega
      have h0 := (he 7 13 (by decide)).symm; have h1 := (he 0 13 (by decide)).symm; have h2 := (he 10 13 (by decide)).symm
      rw [hc7] at h0; rw [hc0] at h1; rw [hc10] at h2; omega
    ·
      have h := he 0 1 (by decide); rw [hc0, hc1] at h; exact h rfl

lemma perm_exists (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ f : Fin 3 → Fin 3, (∀ x y, x ≠ y → f x ≠ f y) ∧ f a = 0 ∧ f b = 1 ∧ f c = 2 := by
  refine ⟨fun x => if x = a then 0 else if x = b then 1 else 2, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; dsimp only; split_ifs <;> omega
  · simp
  · simp [hab.symm]
  · simp [hac.symm, hbc.symm]

end PEqualNP.Outside.L_lib_27172

theorem PEqualNP.Outside.L_lib_27172 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 13), (1, 5), (1, 6), (2, 14), (2, 16), (2, 17), (3, 11), (3, 12), (3, 15), (3, 18), (4, 8), (4, 9), (4, 11), (4, 15), (5, 6), (5, 12), (5, 14), (5, 18), (6, 10), (7, 10), (7, 13), (8, 12), (8, 16), (8, 17), (9, 14), (9, 16), (9, 18), (10, 13), (10, 17), (11, 12), (11, 15), (15, 18)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, hcol⟩
  have h3_11 : col 3 ≠ col 11 := hcol (3, 11) (by decide)
  have h3_15 : col 3 ≠ col 15 := hcol (3, 15) (by decide)
  have h11_15 : col 11 ≠ col 15 := hcol (11, 15) (by decide)
  rcases PEqualNP.Outside.L_lib_27172.perm_exists (col 3) (col 11) (col 15) h3_11 h3_15 h11_15 with ⟨f, hf, h0, h1, h2⟩
  exact PEqualNP.Outside.L_lib_27172.no_col_norm (fun v => f (col v)) (fun e he => hf _ _ (hcol e he)) h0 h1 h2
