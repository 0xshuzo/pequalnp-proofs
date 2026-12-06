import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27458_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  fin_cases x <;> fin_cases y <;> simp at h
  · exact ⟨![0, 1, 2], by decide, rfl, rfl⟩
  · exact ⟨![0, 2, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 0, 2], by decide, rfl, rfl⟩
  · exact ⟨![2, 0, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 2, 0], by decide, rfl, rfl⟩
  · exact ⟨![2, 1, 0], by decide, rfl, rfl⟩

end PEqualNP.Outside.L_lib_27458_aux

open PEqualNP.Outside.L_lib_27458_aux in
theorem PEqualNP.Outside.L_lib_27458 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 12), (0, 18), (0, 36), (1, 11), (1, 21), (1, 31), (2, 5), (2, 6), (2, 20), (3, 4), (3, 30), (3, 34), (4, 8), (4, 14), (4, 36), (5, 13), (5, 17), (5, 32), (6, 11), (6, 13), (6, 22), (7, 11), (7, 13), (7, 15), (7, 25), (8, 29), (8, 34), (8, 37), (9, 15), (9, 20), (9, 25), (10, 11), (10, 21), (10, 29), (11, 12), (11, 14), (11, 26), (11, 30), (11, 32), (11, 34), (11, 35), (11, 36), (11, 37), (12, 24), (13, 28), (14, 29), (15, 17), (15, 32), (16, 21), (16, 26), (16, 29), (16, 37), (17, 20), (18, 19), (18, 24), (18, 30), (19, 23), (19, 31), (20, 22), (20, 33), (21, 27), (22, 23), (23, 28), (23, 33), (24, 31), (24, 35), (25, 28), (25, 33), (26, 27), (27, 31), (27, 35), (28, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h0 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have h1 : col 0 ≠ col 12 := h (0, 12) (by simp)
  have h2 : col 0 ≠ col 18 := h (0, 18) (by simp)
  have h3 : col 0 ≠ col 36 := h (0, 36) (by simp)
  have h4 : col 1 ≠ col 11 := h (1, 11) (by simp)
  have h5 : col 1 ≠ col 21 := h (1, 21) (by simp)
  have h6 : col 1 ≠ col 31 := h (1, 31) (by simp)
  have h7 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have h8 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have h9 : col 2 ≠ col 20 := h (2, 20) (by simp)
  have h10 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h11 : col 3 ≠ col 30 := h (3, 30) (by simp)
  have h12 : col 3 ≠ col 34 := h (3, 34) (by simp)
  have h13 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have h14 : col 4 ≠ col 14 := h (4, 14) (by simp)
  have h15 : col 4 ≠ col 36 := h (4, 36) (by simp)
  have h16 : col 5 ≠ col 13 := h (5, 13) (by simp)
  have h17 : col 5 ≠ col 17 := h (5, 17) (by simp)
  have h18 : col 5 ≠ col 32 := h (5, 32) (by simp)
  have h19 : col 6 ≠ col 11 := h (6, 11) (by simp)
  have h20 : col 6 ≠ col 13 := h (6, 13) (by simp)
  have h21 : col 6 ≠ col 22 := h (6, 22) (by simp)
  have h22 : col 7 ≠ col 11 := h (7, 11) (by simp)
  have h23 : col 7 ≠ col 13 := h (7, 13) (by simp)
  have h24 : col 7 ≠ col 15 := h (7, 15) (by simp)
  have h25 : col 7 ≠ col 25 := h (7, 25) (by simp)
  have h26 : col 8 ≠ col 29 := h (8, 29) (by simp)
  have h27 : col 8 ≠ col 34 := h (8, 34) (by simp)
  have h28 : col 8 ≠ col 37 := h (8, 37) (by simp)
  have h29 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have h30 : col 9 ≠ col 20 := h (9, 20) (by simp)
  have h31 : col 9 ≠ col 25 := h (9, 25) (by simp)
  have h32 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have h33 : col 10 ≠ col 21 := h (10, 21) (by simp)
  have h34 : col 10 ≠ col 29 := h (10, 29) (by simp)
  have h35 : col 11 ≠ col 12 := h (11, 12) (by simp)
  have h36 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have h37 : col 11 ≠ col 26 := h (11, 26) (by simp)
  have h38 : col 11 ≠ col 30 := h (11, 30) (by simp)
  have h39 : col 11 ≠ col 32 := h (11, 32) (by simp)
  have h40 : col 11 ≠ col 34 := h (11, 34) (by simp)
  have h41 : col 11 ≠ col 35 := h (11, 35) (by simp)
  have h42 : col 11 ≠ col 36 := h (11, 36) (by simp)
  have h43 : col 11 ≠ col 37 := h (11, 37) (by simp)
  have h44 : col 12 ≠ col 24 := h (12, 24) (by simp)
  have h45 : col 13 ≠ col 28 := h (13, 28) (by simp)
  have h46 : col 14 ≠ col 29 := h (14, 29) (by simp)
  have h47 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have h48 : col 15 ≠ col 32 := h (15, 32) (by simp)
  have h49 : col 16 ≠ col 21 := h (16, 21) (by simp)
  have h50 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have h51 : col 16 ≠ col 29 := h (16, 29) (by simp)
  have h52 : col 16 ≠ col 37 := h (16, 37) (by simp)
  have h53 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have h54 : col 18 ≠ col 19 := h (18, 19) (by simp)
  have h55 : col 18 ≠ col 24 := h (18, 24) (by simp)
  have h56 : col 18 ≠ col 30 := h (18, 30) (by simp)
  have h57 : col 19 ≠ col 23 := h (19, 23) (by simp)
  have h58 : col 19 ≠ col 31 := h (19, 31) (by simp)
  have h59 : col 20 ≠ col 22 := h (20, 22) (by simp)
  have h60 : col 20 ≠ col 33 := h (20, 33) (by simp)
  have h61 : col 21 ≠ col 27 := h (21, 27) (by simp)
  have h62 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have h63 : col 23 ≠ col 28 := h (23, 28) (by simp)
  have h64 : col 23 ≠ col 33 := h (23, 33) (by simp)
  have h65 : col 24 ≠ col 31 := h (24, 31) (by simp)
  have h66 : col 24 ≠ col 35 := h (24, 35) (by simp)
  have h67 : col 25 ≠ col 28 := h (25, 28) (by simp)
  have h68 : col 25 ≠ col 33 := h (25, 33) (by simp)
  have h69 : col 26 ≠ col 27 := h (26, 27) (by simp)
  have h70 : col 27 ≠ col 31 := h (27, 31) (by simp)
  have h71 : col 27 ≠ col 35 := h (27, 35) (by simp)
  have h72 : col 28 ≠ col 32 := h (28, 32) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 1) (col 31) h6
  replace h0 : σ (col 0) ≠ σ (col 3) := fun h' => h0 (hσ h')
  replace h1 : σ (col 0) ≠ σ (col 12) := fun h' => h1 (hσ h')
  replace h2 : σ (col 0) ≠ σ (col 18) := fun h' => h2 (hσ h')
  replace h3 : σ (col 0) ≠ σ (col 36) := fun h' => h3 (hσ h')
  replace h4 : σ (col 1) ≠ σ (col 11) := fun h' => h4 (hσ h')
  replace h5 : σ (col 1) ≠ σ (col 21) := fun h' => h5 (hσ h')
  replace h6 : σ (col 1) ≠ σ (col 31) := fun h' => h6 (hσ h')
  replace h7 : σ (col 2) ≠ σ (col 5) := fun h' => h7 (hσ h')
  replace h8 : σ (col 2) ≠ σ (col 6) := fun h' => h8 (hσ h')
  replace h9 : σ (col 2) ≠ σ (col 20) := fun h' => h9 (hσ h')
  replace h10 : σ (col 3) ≠ σ (col 4) := fun h' => h10 (hσ h')
  replace h11 : σ (col 3) ≠ σ (col 30) := fun h' => h11 (hσ h')
  replace h12 : σ (col 3) ≠ σ (col 34) := fun h' => h12 (hσ h')
  replace h13 : σ (col 4) ≠ σ (col 8) := fun h' => h13 (hσ h')
  replace h14 : σ (col 4) ≠ σ (col 14) := fun h' => h14 (hσ h')
  replace h15 : σ (col 4) ≠ σ (col 36) := fun h' => h15 (hσ h')
  replace h16 : σ (col 5) ≠ σ (col 13) := fun h' => h16 (hσ h')
  replace h17 : σ (col 5) ≠ σ (col 17) := fun h' => h17 (hσ h')
  replace h18 : σ (col 5) ≠ σ (col 32) := fun h' => h18 (hσ h')
  replace h19 : σ (col 6) ≠ σ (col 11) := fun h' => h19 (hσ h')
  replace h20 : σ (col 6) ≠ σ (col 13) := fun h' => h20 (hσ h')
  replace h21 : σ (col 6) ≠ σ (col 22) := fun h' => h21 (hσ h')
  replace h22 : σ (col 7) ≠ σ (col 11) := fun h' => h22 (hσ h')
  replace h23 : σ (col 7) ≠ σ (col 13) := fun h' => h23 (hσ h')
  replace h24 : σ (col 7) ≠ σ (col 15) := fun h' => h24 (hσ h')
  replace h25 : σ (col 7) ≠ σ (col 25) := fun h' => h25 (hσ h')
  replace h26 : σ (col 8) ≠ σ (col 29) := fun h' => h26 (hσ h')
  replace h27 : σ (col 8) ≠ σ (col 34) := fun h' => h27 (hσ h')
  replace h28 : σ (col 8) ≠ σ (col 37) := fun h' => h28 (hσ h')
  replace h29 : σ (col 9) ≠ σ (col 15) := fun h' => h29 (hσ h')
  replace h30 : σ (col 9) ≠ σ (col 20) := fun h' => h30 (hσ h')
  replace h31 : σ (col 9) ≠ σ (col 25) := fun h' => h31 (hσ h')
  replace h32 : σ (col 10) ≠ σ (col 11) := fun h' => h32 (hσ h')
  replace h33 : σ (col 10) ≠ σ (col 21) := fun h' => h33 (hσ h')
  replace h34 : σ (col 10) ≠ σ (col 29) := fun h' => h34 (hσ h')
  replace h35 : σ (col 11) ≠ σ (col 12) := fun h' => h35 (hσ h')
  replace h36 : σ (col 11) ≠ σ (col 14) := fun h' => h36 (hσ h')
  replace h37 : σ (col 11) ≠ σ (col 26) := fun h' => h37 (hσ h')
  replace h38 : σ (col 11) ≠ σ (col 30) := fun h' => h38 (hσ h')
  replace h39 : σ (col 11) ≠ σ (col 32) := fun h' => h39 (hσ h')
  replace h40 : σ (col 11) ≠ σ (col 34) := fun h' => h40 (hσ h')
  replace h41 : σ (col 11) ≠ σ (col 35) := fun h' => h41 (hσ h')
  replace h42 : σ (col 11) ≠ σ (col 36) := fun h' => h42 (hσ h')
  replace h43 : σ (col 11) ≠ σ (col 37) := fun h' => h43 (hσ h')
  replace h44 : σ (col 12) ≠ σ (col 24) := fun h' => h44 (hσ h')
  replace h45 : σ (col 13) ≠ σ (col 28) := fun h' => h45 (hσ h')
  replace h46 : σ (col 14) ≠ σ (col 29) := fun h' => h46 (hσ h')
  replace h47 : σ (col 15) ≠ σ (col 17) := fun h' => h47 (hσ h')
  replace h48 : σ (col 15) ≠ σ (col 32) := fun h' => h48 (hσ h')
  replace h49 : σ (col 16) ≠ σ (col 21) := fun h' => h49 (hσ h')
  replace h50 : σ (col 16) ≠ σ (col 26) := fun h' => h50 (hσ h')
  replace h51 : σ (col 16) ≠ σ (col 29) := fun h' => h51 (hσ h')
  replace h52 : σ (col 16) ≠ σ (col 37) := fun h' => h52 (hσ h')
  replace h53 : σ (col 17) ≠ σ (col 20) := fun h' => h53 (hσ h')
  replace h54 : σ (col 18) ≠ σ (col 19) := fun h' => h54 (hσ h')
  replace h55 : σ (col 18) ≠ σ (col 24) := fun h' => h55 (hσ h')
  replace h56 : σ (col 18) ≠ σ (col 30) := fun h' => h56 (hσ h')
  replace h57 : σ (col 19) ≠ σ (col 23) := fun h' => h57 (hσ h')
  replace h58 : σ (col 19) ≠ σ (col 31) := fun h' => h58 (hσ h')
  replace h59 : σ (col 20) ≠ σ (col 22) := fun h' => h59 (hσ h')
  replace h60 : σ (col 20) ≠ σ (col 33) := fun h' => h60 (hσ h')
  replace h61 : σ (col 21) ≠ σ (col 27) := fun h' => h61 (hσ h')
  replace h62 : σ (col 22) ≠ σ (col 23) := fun h' => h62 (hσ h')
  replace h63 : σ (col 23) ≠ σ (col 28) := fun h' => h63 (hσ h')
  replace h64 : σ (col 23) ≠ σ (col 33) := fun h' => h64 (hσ h')
  replace h65 : σ (col 24) ≠ σ (col 31) := fun h' => h65 (hσ h')
  replace h66 : σ (col 24) ≠ σ (col 35) := fun h' => h66 (hσ h')
  replace h67 : σ (col 25) ≠ σ (col 28) := fun h' => h67 (hσ h')
  replace h68 : σ (col 25) ≠ σ (col 33) := fun h' => h68 (hσ h')
  replace h69 : σ (col 26) ≠ σ (col 27) := fun h' => h69 (hσ h')
  replace h70 : σ (col 27) ≠ σ (col 31) := fun h' => h70 (hσ h')
  replace h71 : σ (col 27) ≠ σ (col 35) := fun h' => h71 (hσ h')
  replace h72 : σ (col 28) ≠ σ (col 32) := fun h' => h72 (hσ h')
  generalize σ (col 0) = a0 at *
  generalize σ (col 1) = a1 at *
  generalize σ (col 2) = a2 at *
  generalize σ (col 3) = a3 at *
  generalize σ (col 4) = a4 at *
  generalize σ (col 5) = a5 at *
  generalize σ (col 6) = a6 at *
  generalize σ (col 7) = a7 at *
  generalize σ (col 8) = a8 at *
  generalize σ (col 9) = a9 at *
  generalize σ (col 10) = a10 at *
  generalize σ (col 11) = a11 at *
  generalize σ (col 12) = a12 at *
  generalize σ (col 13) = a13 at *
  generalize σ (col 14) = a14 at *
  generalize σ (col 15) = a15 at *
  generalize σ (col 16) = a16 at *
  generalize σ (col 17) = a17 at *
  generalize σ (col 18) = a18 at *
  generalize σ (col 19) = a19 at *
  generalize σ (col 20) = a20 at *
  generalize σ (col 21) = a21 at *
  generalize σ (col 22) = a22 at *
  generalize σ (col 23) = a23 at *
  generalize σ (col 24) = a24 at *
  generalize σ (col 25) = a25 at *
  generalize σ (col 26) = a26 at *
  generalize σ (col 27) = a27 at *
  generalize σ (col 28) = a28 at *
  generalize σ (col 29) = a29 at *
  generalize σ (col 30) = a30 at *
  generalize σ (col 31) = a31 at *
  generalize σ (col 32) = a32 at *
  generalize σ (col 33) = a33 at *
  generalize σ (col 34) = a34 at *
  generalize σ (col 35) = a35 at *
  generalize σ (col 36) = a36 at *
  generalize σ (col 37) = a37 at *
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a11 with rfl | rfl | rfl
  exact h4 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  exact h37 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h28 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h61 rfl
  exact h69 rfl
  exact h49 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact h69 rfl
  exact h61 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h66 rfl
  exact h65 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h1 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  exact h38 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  exact h0 rfl
  exact h11 rfl
  exact h2 rfl
  exact h55 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  exact h38 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h15 rfl
  exact h10 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h13 rfl
  exact h0 rfl
  exact h42 rfl
  exact h3 rfl
  exact h43 rfl
  exact h52 rfl
  exact h35 rfl
  exact h44 rfl
  exact h41 rfl
  exact h71 rfl
  exact h37 rfl
  exact h50 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  exact h37 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h10 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h32 rfl
  exact h33 rfl
  exact h70 rfl
  exact h61 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h67 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h59 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h63 rfl
  exact h62 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h45 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  exact h45 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  exact h9 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  exact h60 rfl
  exact h62 rfl
  exact h63 rfl
  exact h59 rfl
  exact h31 rfl
  exact h29 rfl
  exact h67 rfl
  exact h16 rfl
  exact h7 rfl
  exact h39 rfl
  exact h48 rfl
  exact h22 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h39 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  exact h37 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h28 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h61 rfl
  exact h69 rfl
  exact h49 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact h69 rfl
  exact h61 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h66 rfl
  exact h65 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h1 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  exact h38 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  exact h0 rfl
  exact h11 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  exact h38 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h15 rfl
  exact h10 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h13 rfl
  exact h0 rfl
  exact h42 rfl
  exact h3 rfl
  exact h43 rfl
  exact h52 rfl
  exact h35 rfl
  exact h44 rfl
  exact h41 rfl
  exact h71 rfl
  exact h37 rfl
  exact h50 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  exact h37 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h10 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h32 rfl
  exact h33 rfl
  exact h70 rfl
  exact h61 rfl
  exact h25 rfl
  exact h45 rfl
  exact h72 rfl
  exact h16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  exact h45 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h57 rfl
  exact h58 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  exact h60 rfl
  exact h67 rfl
  exact h62 rfl
  exact h63 rfl
  exact h59 rfl
  exact h29 rfl
  exact h30 rfl
  exact h47 rfl
  exact h17 rfl
  exact h7 rfl
  exact h24 rfl
  exact h39 rfl
  exact h18 rfl
  exact h23 rfl
  exact h19 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h23 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h39 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h24 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h47 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  exact h29 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h59 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  exact h62 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h68 rfl
  exact h64 rfl
  exact h31 rfl
  exact h58 rfl
  exact h57 rfl
  exact h21 rfl
  exact h9 rfl
  exact h53 rfl
  exact h8 rfl
  exact h45 rfl
  exact h72 rfl
  exact h48 rfl
  exact h16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  exact h45 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  exact h37 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h28 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h57 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h62 rfl
  exact h21 rfl
  exact h63 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h61 rfl
  exact h69 rfl
  exact h49 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact h69 rfl
  exact h61 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h66 rfl
  exact h65 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h1 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  exact h38 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  exact h0 rfl
  exact h11 rfl
  exact h2 rfl
  exact h55 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  exact h38 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h15 rfl
  exact h10 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h13 rfl
  exact h0 rfl
  exact h42 rfl
  exact h3 rfl
  exact h43 rfl
  exact h52 rfl
  exact h35 rfl
  exact h44 rfl
  exact h41 rfl
  exact h71 rfl
  exact h37 rfl
  exact h50 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  exact h37 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h57 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h59 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h10 rfl
  exact h9 rfl
  exact h7 rfl
  exact h53 rfl
  exact h17 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h10 rfl
  exact h68 rfl
  exact h60 rfl
  exact h31 rfl
  exact h30 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h62 rfl
  exact h21 rfl
  exact h63 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h32 rfl
  exact h33 rfl
  exact h70 rfl
  exact h61 rfl
  exact h67 rfl
  exact h39 rfl
  exact h18 rfl
  exact h20 rfl
  exact h22 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h48 rfl
  exact h39 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h29 rfl
  exact h31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h59 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h68 rfl
  exact h64 rfl
  exact h21 rfl
  exact h9 rfl
  exact h30 rfl
  exact h25 rfl
  exact h45 rfl
  exact h72 rfl
  exact h20 rfl
  exact h8 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h45 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h47 rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h9 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h62 rfl
  exact h63 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h60 rfl
  exact h64 rfl
  exact h59 rfl
  exact h21 rfl
  exact h53 rfl
  exact h67 rfl
  exact h25 rfl
  exact h72 rfl
  exact h16 rfl
  exact h20 rfl
  exact h7 rfl
  exact h8 rfl
  exact h18 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  exact h37 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h28 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  exact h26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  exact h28 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h61 rfl
  exact h69 rfl
  exact h49 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact h69 rfl
  exact h61 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h66 rfl
  exact h65 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h1 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  exact h38 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  exact h0 rfl
  exact h11 rfl
  exact h2 rfl
  exact h55 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  exact h38 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  exact h40 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h10 rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h15 rfl
  exact h10 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h46 rfl
  exact h36 rfl
  exact h14 rfl
  exact h26 rfl
  exact h51 rfl
  exact h13 rfl
  exact h0 rfl
  exact h42 rfl
  exact h3 rfl
  exact h43 rfl
  exact h52 rfl
  exact h35 rfl
  exact h44 rfl
  exact h41 rfl
  exact h71 rfl
  exact h37 rfl
  exact h50 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  exact h37 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  exact h41 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h44 rfl
  exact h35 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h3 rfl
  exact h42 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h13 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  exact h10 rfl
  exact h15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  exact h26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  exact h46 rfl
  exact h13 rfl
  exact h10 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h55 rfl
  exact h2 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h11 rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h14 rfl
  exact h36 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h46 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact h27 rfl
  exact h13 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  exact h43 rfl
  exact h28 rfl
  exact h51 rfl
  exact h50 rfl
  exact h26 rfl
  exact h10 rfl
  exact h40 rfl
  exact h12 rfl
  exact h38 rfl
  exact h56 rfl
  exact h58 rfl
  exact h54 rfl
  exact h1 rfl
  exact h65 rfl
  exact h66 rfl
  exact h32 rfl
  exact h33 rfl
  exact h70 rfl
  exact h61 rfl
  exact h24 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h24 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h59 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h63 rfl
  exact h62 rfl
  exact h9 rfl
  exact h29 rfl
  exact h31 rfl
  exact h45 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  exact h45 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  exact h9 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  exact h60 rfl
  exact h62 rfl
  exact h63 rfl
  exact h59 rfl
  exact h47 rfl
  exact h17 rfl
  exact h67 rfl
  exact h16 rfl
  exact h7 rfl
  exact h48 rfl
  exact h39 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h27 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h37 rfl
  exact h49 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h40 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h52 rfl
  exact h38 rfl
  exact h12 rfl
  exact h10 rfl
  exact h40 rfl
  exact h26 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h51 rfl
  exact h33 rfl
  exact h32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  exact h67 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h68 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h16 rfl
  exact h7 rfl
  exact h60 rfl
  exact h45 rfl
  exact h31 rfl
  exact h29 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h45 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h16 rfl
  exact h72 rfl
  exact h39 rfl
  exact h67 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h29 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  exact h18 rfl
  exact h39 rfl
  exact h63 rfl
  exact h45 rfl
  exact h7 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  exact h57 rfl
  exact h27 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h34 rfl
  exact h32 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h41 rfl
  exact h50 rfl
  exact h49 rfl
  exact h37 rfl
  exact h70 rfl
  exact h61 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h20 rfl
  exact h23 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  exact h25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h38 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h37 rfl
  exact h49 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h38 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h52 rfl
  exact h38 rfl
  exact h12 rfl
  exact h10 rfl
  exact h40 rfl
  exact h26 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h51 rfl
  exact h33 rfl
  exact h32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h38 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h62 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h60 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h29 rfl
  exact h48 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  exact h53 rfl
  exact h47 rfl
  exact h30 rfl
  exact h31 rfl
  exact h59 rfl
  exact h64 rfl
  exact h68 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h34 rfl
  exact h32 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h41 rfl
  exact h50 rfl
  exact h49 rfl
  exact h37 rfl
  exact h70 rfl
  exact h61 rfl
  exact h72 rfl
  exact h45 rfl
  exact h39 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h24 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h8 rfl
  exact h7 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h21 rfl
  exact h59 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h57 rfl
  exact h58 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h67 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h63 rfl
  exact h62 rfl
  exact h30 rfl
  exact h29 rfl
  exact h9 rfl
  exact h17 rfl
  exact h47 rfl
  exact h45 rfl
  exact h18 rfl
  exact h39 rfl
  exact h16 rfl
  exact h22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h23 rfl
  exact h20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h24 rfl
  exact h48 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h59 rfl
  exact h21 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  exact h31 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h62 rfl
  exact h29 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h72 rfl
  exact h45 rfl
  exact h39 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h25 rfl
  exact h67 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h38 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h37 rfl
  exact h49 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h38 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h52 rfl
  exact h38 rfl
  exact h12 rfl
  exact h10 rfl
  exact h40 rfl
  exact h26 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h51 rfl
  exact h33 rfl
  exact h32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h38 rfl
  exact h63 rfl
  exact h57 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h48 rfl
  exact h29 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h31 rfl
  exact h60 rfl
  exact h59 rfl
  exact h68 rfl
  exact h63 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h34 rfl
  exact h32 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h41 rfl
  exact h50 rfl
  exact h49 rfl
  exact h37 rfl
  exact h70 rfl
  exact h61 rfl
  exact h45 rfl
  exact h18 rfl
  exact h39 rfl
  exact h16 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h48 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h67 rfl
  exact h25 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h29 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h59 rfl
  exact h21 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h62 rfl
  exact h30 rfl
  exact h9 rfl
  exact h31 rfl
  exact h72 rfl
  exact h45 rfl
  exact h18 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h45 rfl
  exact h72 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h47 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h9 rfl
  exact h53 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h62 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  exact h60 rfl
  exact h63 rfl
  exact h21 rfl
  exact h59 rfl
  exact h17 rfl
  exact h25 rfl
  exact h67 rfl
  exact h20 rfl
  exact h16 rfl
  exact h8 rfl
  exact h7 rfl
  exact h39 rfl
  exact h24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact h5 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h50 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h27 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h37 rfl
  exact h49 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h34 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h40 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h65 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h65 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h52 rfl
  exact h38 rfl
  exact h12 rfl
  exact h10 rfl
  exact h40 rfl
  exact h26 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h51 rfl
  exact h33 rfl
  exact h32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h71 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h52 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h3 rfl
  exact h42 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  exact h0 rfl
  exact h15 rfl
  exact h42 rfl
  exact h14 rfl
  exact h36 rfl
  exact h10 rfl
  exact h40 rfl
  exact h28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h51 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h14 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h3 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h44 rfl
  exact h66 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h56 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h38 rfl
  exact h2 rfl
  exact h55 rfl
  exact h1 rfl
  exact h35 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h54 rfl
  exact h58 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h55 rfl
  exact h66 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h12 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h62 rfl
  exact h21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h30 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h16 rfl
  exact h20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h18 rfl
  exact h72 rfl
  exact h39 rfl
  exact h45 rfl
  exact h17 rfl
  exact h7 rfl
  exact h47 rfl
  exact h29 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h31 rfl
  exact h25 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h64 rfl
  exact h60 rfl
  exact h68 rfl
  exact h30 rfl
  exact h29 rfl
  exact h59 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h67 rfl
  exact h63 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h68 rfl
  exact h64 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h16 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h53 rfl
  exact h17 rfl
  exact h47 rfl
  exact h7 rfl
  exact h30 rfl
  exact h60 rfl
  exact h20 rfl
  exact h45 rfl
  exact h29 rfl
  exact h25 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h45 rfl
  exact h20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h72 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h7 rfl
  exact h8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h60 rfl
  exact h64 rfl
  exact h68 rfl
  exact h53 rfl
  exact h9 rfl
  exact h47 rfl
  exact h18 rfl
  exact h16 rfl
  exact h39 rfl
  exact h63 rfl
  exact h67 rfl
  exact h57 rfl
  exact h27 rfl
  exact h56 rfl
  exact h2 rfl
  exact h38 rfl
  exact h10 rfl
  exact h0 rfl
  exact h34 rfl
  exact h32 rfl
  exact h15 rfl
  exact h42 rfl
  exact h13 rfl
  exact h46 rfl
  exact h36 rfl
  exact h26 rfl
  exact h43 rfl
  exact h41 rfl
  exact h50 rfl
  exact h49 rfl
  exact h37 rfl
  exact h70 rfl
  exact h61 rfl
  exact h22 rfl
  exact h19 rfl
