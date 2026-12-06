import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26206 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have hfin : ∀ c : Fin 7 → Fin 3,
      c 0 = c 1 ∨ c 0 = c 2 ∨ c 0 = c 3 ∨ c 0 = c 4 ∨ c 1 = c 2 ∨ c 1 = c 3 ∨
      c 1 = c 5 ∨ c 2 = c 4 ∨ c 2 = c 5 ∨ c 3 = c 6 ∨ c 4 = c 6 ∨ c 5 = c 6 := by
    decide +kernel
  have h := hfin (fun i => col i.val)
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact hcol (0, 1) (by simp) h
  · exact hcol (0, 2) (by simp) h
  · exact hcol (0, 3) (by simp) h
  · exact hcol (0, 4) (by simp) h
  · exact hcol (1, 2) (by simp) h
  · exact hcol (1, 3) (by simp) h
  · exact hcol (1, 5) (by simp) h
  · exact hcol (2, 4) (by simp) h
  · exact hcol (2, 5) (by simp) h
  · exact hcol (3, 6) (by simp) h
  · exact hcol (4, 6) (by simp) h
  · exact hcol (5, 6) (by simp) h
