import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27682_aux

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

end PEqualNP.Outside.L_lib_27682_aux

set_option maxHeartbeats 4000000 in
open PEqualNP.Outside.L_lib_27682_aux in
theorem PEqualNP.Outside.L_lib_27682 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 27), (0, 34), (0, 40), (1, 4), (1, 33), (1, 39), (1, 45), (2, 4), (2, 26), (2, 39), (2, 44), (3, 8), (3, 30), (3, 45), (3, 55), (3, 56), (4, 13), (4, 29), (4, 42), (5, 23), (5, 32), (5, 40), (5, 52), (6, 26), (6, 42), (6, 44), (6, 49), (7, 16), (7, 30), (7, 33), (7, 48), (8, 32), (8, 34), (8, 52), (8, 53), (9, 16), (9, 20), (9, 45), (10, 16), (10, 26), (10, 27), (10, 30), (10, 45), (11, 20), (11, 45), (11, 50), (12, 18), (12, 40), (12, 51), (13, 25), (13, 43), (13, 44), (14, 15), (14, 26), (14, 47), (14, 49), (14, 50), (14, 55), (15, 17), (15, 31), (15, 35), (15, 55), (16, 37), (17, 30), (17, 48), (17, 56), (18, 21), (18, 34), (18, 39), (18, 56), (19, 24), (19, 25), (19, 26), (19, 45), (20, 37), (20, 43), (20, 51), (21, 36), (21, 50), (21, 51), (21, 52), (21, 54), (21, 56), (22, 24), (22, 27), (22, 45), (22, 46), (23, 30), (23, 32), (24, 33), (24, 41), (25, 29), (25, 41), (26, 35), (27, 39), (28, 31), (28, 45), (28, 46), (29, 45), (30, 39), (31, 47), (31, 48), (32, 34), (32, 38), (33, 37), (33, 46), (34, 54), (35, 39), (35, 56), (36, 40), (36, 52), (37, 41), (38, 40), (38, 45), (40, 53), (40, 54), (41, 43), (42, 45), (42, 50), (43, 50), (44, 50), (45, 47), (45, 49), (46, 48), (47, 50), (48, 55), (51, 52), (51, 53)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.forall_mem_cons, List.forall_mem_nil] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, -⟩ := h
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 8) (col 52) h34
  replace h0 : σ (col 0) ≠ σ (col 8) := fun h' => h0 (hσ h')
  replace h1 : σ (col 0) ≠ σ (col 27) := fun h' => h1 (hσ h')
  replace h2 : σ (col 0) ≠ σ (col 34) := fun h' => h2 (hσ h')
  replace h3 : σ (col 0) ≠ σ (col 40) := fun h' => h3 (hσ h')
  replace h4 : σ (col 1) ≠ σ (col 4) := fun h' => h4 (hσ h')
  replace h5 : σ (col 1) ≠ σ (col 33) := fun h' => h5 (hσ h')
  replace h6 : σ (col 1) ≠ σ (col 39) := fun h' => h6 (hσ h')
  replace h7 : σ (col 1) ≠ σ (col 45) := fun h' => h7 (hσ h')
  replace h8 : σ (col 2) ≠ σ (col 4) := fun h' => h8 (hσ h')
  replace h9 : σ (col 2) ≠ σ (col 26) := fun h' => h9 (hσ h')
  replace h10 : σ (col 2) ≠ σ (col 39) := fun h' => h10 (hσ h')
  replace h11 : σ (col 2) ≠ σ (col 44) := fun h' => h11 (hσ h')
  replace h12 : σ (col 3) ≠ σ (col 8) := fun h' => h12 (hσ h')
  replace h13 : σ (col 3) ≠ σ (col 30) := fun h' => h13 (hσ h')
  replace h14 : σ (col 3) ≠ σ (col 45) := fun h' => h14 (hσ h')
  replace h15 : σ (col 3) ≠ σ (col 55) := fun h' => h15 (hσ h')
  replace h16 : σ (col 3) ≠ σ (col 56) := fun h' => h16 (hσ h')
  replace h17 : σ (col 4) ≠ σ (col 13) := fun h' => h17 (hσ h')
  replace h18 : σ (col 4) ≠ σ (col 29) := fun h' => h18 (hσ h')
  replace h19 : σ (col 4) ≠ σ (col 42) := fun h' => h19 (hσ h')
  replace h20 : σ (col 5) ≠ σ (col 23) := fun h' => h20 (hσ h')
  replace h21 : σ (col 5) ≠ σ (col 32) := fun h' => h21 (hσ h')
  replace h22 : σ (col 5) ≠ σ (col 40) := fun h' => h22 (hσ h')
  replace h23 : σ (col 5) ≠ σ (col 52) := fun h' => h23 (hσ h')
  replace h24 : σ (col 6) ≠ σ (col 26) := fun h' => h24 (hσ h')
  replace h25 : σ (col 6) ≠ σ (col 42) := fun h' => h25 (hσ h')
  replace h26 : σ (col 6) ≠ σ (col 44) := fun h' => h26 (hσ h')
  replace h27 : σ (col 6) ≠ σ (col 49) := fun h' => h27 (hσ h')
  replace h28 : σ (col 7) ≠ σ (col 16) := fun h' => h28 (hσ h')
  replace h29 : σ (col 7) ≠ σ (col 30) := fun h' => h29 (hσ h')
  replace h30 : σ (col 7) ≠ σ (col 33) := fun h' => h30 (hσ h')
  replace h31 : σ (col 7) ≠ σ (col 48) := fun h' => h31 (hσ h')
  replace h32 : σ (col 8) ≠ σ (col 32) := fun h' => h32 (hσ h')
  replace h33 : σ (col 8) ≠ σ (col 34) := fun h' => h33 (hσ h')
  replace h34 : σ (col 8) ≠ σ (col 52) := fun h' => h34 (hσ h')
  replace h35 : σ (col 8) ≠ σ (col 53) := fun h' => h35 (hσ h')
  replace h36 : σ (col 9) ≠ σ (col 16) := fun h' => h36 (hσ h')
  replace h37 : σ (col 9) ≠ σ (col 20) := fun h' => h37 (hσ h')
  replace h38 : σ (col 9) ≠ σ (col 45) := fun h' => h38 (hσ h')
  replace h39 : σ (col 10) ≠ σ (col 16) := fun h' => h39 (hσ h')
  replace h40 : σ (col 10) ≠ σ (col 26) := fun h' => h40 (hσ h')
  replace h41 : σ (col 10) ≠ σ (col 27) := fun h' => h41 (hσ h')
  replace h42 : σ (col 10) ≠ σ (col 30) := fun h' => h42 (hσ h')
  replace h43 : σ (col 10) ≠ σ (col 45) := fun h' => h43 (hσ h')
  replace h44 : σ (col 11) ≠ σ (col 20) := fun h' => h44 (hσ h')
  replace h45 : σ (col 11) ≠ σ (col 45) := fun h' => h45 (hσ h')
  replace h46 : σ (col 11) ≠ σ (col 50) := fun h' => h46 (hσ h')
  replace h47 : σ (col 12) ≠ σ (col 18) := fun h' => h47 (hσ h')
  replace h48 : σ (col 12) ≠ σ (col 40) := fun h' => h48 (hσ h')
  replace h49 : σ (col 12) ≠ σ (col 51) := fun h' => h49 (hσ h')
  replace h50 : σ (col 13) ≠ σ (col 25) := fun h' => h50 (hσ h')
  replace h51 : σ (col 13) ≠ σ (col 43) := fun h' => h51 (hσ h')
  replace h52 : σ (col 13) ≠ σ (col 44) := fun h' => h52 (hσ h')
  replace h53 : σ (col 14) ≠ σ (col 15) := fun h' => h53 (hσ h')
  replace h54 : σ (col 14) ≠ σ (col 26) := fun h' => h54 (hσ h')
  replace h55 : σ (col 14) ≠ σ (col 47) := fun h' => h55 (hσ h')
  replace h56 : σ (col 14) ≠ σ (col 49) := fun h' => h56 (hσ h')
  replace h57 : σ (col 14) ≠ σ (col 50) := fun h' => h57 (hσ h')
  replace h58 : σ (col 14) ≠ σ (col 55) := fun h' => h58 (hσ h')
  replace h59 : σ (col 15) ≠ σ (col 17) := fun h' => h59 (hσ h')
  replace h60 : σ (col 15) ≠ σ (col 31) := fun h' => h60 (hσ h')
  replace h61 : σ (col 15) ≠ σ (col 35) := fun h' => h61 (hσ h')
  replace h62 : σ (col 15) ≠ σ (col 55) := fun h' => h62 (hσ h')
  replace h63 : σ (col 16) ≠ σ (col 37) := fun h' => h63 (hσ h')
  replace h64 : σ (col 17) ≠ σ (col 30) := fun h' => h64 (hσ h')
  replace h65 : σ (col 17) ≠ σ (col 48) := fun h' => h65 (hσ h')
  replace h66 : σ (col 17) ≠ σ (col 56) := fun h' => h66 (hσ h')
  replace h67 : σ (col 18) ≠ σ (col 21) := fun h' => h67 (hσ h')
  replace h68 : σ (col 18) ≠ σ (col 34) := fun h' => h68 (hσ h')
  replace h69 : σ (col 18) ≠ σ (col 39) := fun h' => h69 (hσ h')
  replace h70 : σ (col 18) ≠ σ (col 56) := fun h' => h70 (hσ h')
  replace h71 : σ (col 19) ≠ σ (col 24) := fun h' => h71 (hσ h')
  replace h72 : σ (col 19) ≠ σ (col 25) := fun h' => h72 (hσ h')
  replace h73 : σ (col 19) ≠ σ (col 26) := fun h' => h73 (hσ h')
  replace h74 : σ (col 19) ≠ σ (col 45) := fun h' => h74 (hσ h')
  replace h75 : σ (col 20) ≠ σ (col 37) := fun h' => h75 (hσ h')
  replace h76 : σ (col 20) ≠ σ (col 43) := fun h' => h76 (hσ h')
  replace h77 : σ (col 20) ≠ σ (col 51) := fun h' => h77 (hσ h')
  replace h78 : σ (col 21) ≠ σ (col 36) := fun h' => h78 (hσ h')
  replace h79 : σ (col 21) ≠ σ (col 50) := fun h' => h79 (hσ h')
  replace h80 : σ (col 21) ≠ σ (col 51) := fun h' => h80 (hσ h')
  replace h81 : σ (col 21) ≠ σ (col 52) := fun h' => h81 (hσ h')
  replace h82 : σ (col 21) ≠ σ (col 54) := fun h' => h82 (hσ h')
  replace h83 : σ (col 21) ≠ σ (col 56) := fun h' => h83 (hσ h')
  replace h84 : σ (col 22) ≠ σ (col 24) := fun h' => h84 (hσ h')
  replace h85 : σ (col 22) ≠ σ (col 27) := fun h' => h85 (hσ h')
  replace h86 : σ (col 22) ≠ σ (col 45) := fun h' => h86 (hσ h')
  replace h87 : σ (col 22) ≠ σ (col 46) := fun h' => h87 (hσ h')
  replace h88 : σ (col 23) ≠ σ (col 30) := fun h' => h88 (hσ h')
  replace h89 : σ (col 23) ≠ σ (col 32) := fun h' => h89 (hσ h')
  replace h90 : σ (col 24) ≠ σ (col 33) := fun h' => h90 (hσ h')
  replace h91 : σ (col 24) ≠ σ (col 41) := fun h' => h91 (hσ h')
  replace h92 : σ (col 25) ≠ σ (col 29) := fun h' => h92 (hσ h')
  replace h93 : σ (col 25) ≠ σ (col 41) := fun h' => h93 (hσ h')
  replace h94 : σ (col 26) ≠ σ (col 35) := fun h' => h94 (hσ h')
  replace h95 : σ (col 27) ≠ σ (col 39) := fun h' => h95 (hσ h')
  replace h96 : σ (col 28) ≠ σ (col 31) := fun h' => h96 (hσ h')
  replace h97 : σ (col 28) ≠ σ (col 45) := fun h' => h97 (hσ h')
  replace h98 : σ (col 28) ≠ σ (col 46) := fun h' => h98 (hσ h')
  replace h99 : σ (col 29) ≠ σ (col 45) := fun h' => h99 (hσ h')
  replace h100 : σ (col 30) ≠ σ (col 39) := fun h' => h100 (hσ h')
  replace h101 : σ (col 31) ≠ σ (col 47) := fun h' => h101 (hσ h')
  replace h102 : σ (col 31) ≠ σ (col 48) := fun h' => h102 (hσ h')
  replace h103 : σ (col 32) ≠ σ (col 34) := fun h' => h103 (hσ h')
  replace h104 : σ (col 32) ≠ σ (col 38) := fun h' => h104 (hσ h')
  replace h105 : σ (col 33) ≠ σ (col 37) := fun h' => h105 (hσ h')
  replace h106 : σ (col 33) ≠ σ (col 46) := fun h' => h106 (hσ h')
  replace h107 : σ (col 34) ≠ σ (col 54) := fun h' => h107 (hσ h')
  replace h108 : σ (col 35) ≠ σ (col 39) := fun h' => h108 (hσ h')
  replace h109 : σ (col 35) ≠ σ (col 56) := fun h' => h109 (hσ h')
  replace h110 : σ (col 36) ≠ σ (col 40) := fun h' => h110 (hσ h')
  replace h111 : σ (col 36) ≠ σ (col 52) := fun h' => h111 (hσ h')
  replace h112 : σ (col 37) ≠ σ (col 41) := fun h' => h112 (hσ h')
  replace h113 : σ (col 38) ≠ σ (col 40) := fun h' => h113 (hσ h')
  replace h114 : σ (col 38) ≠ σ (col 45) := fun h' => h114 (hσ h')
  replace h115 : σ (col 40) ≠ σ (col 53) := fun h' => h115 (hσ h')
  replace h116 : σ (col 40) ≠ σ (col 54) := fun h' => h116 (hσ h')
  replace h117 : σ (col 41) ≠ σ (col 43) := fun h' => h117 (hσ h')
  replace h118 : σ (col 42) ≠ σ (col 45) := fun h' => h118 (hσ h')
  replace h119 : σ (col 42) ≠ σ (col 50) := fun h' => h119 (hσ h')
  replace h120 : σ (col 43) ≠ σ (col 50) := fun h' => h120 (hσ h')
  replace h121 : σ (col 44) ≠ σ (col 50) := fun h' => h121 (hσ h')
  replace h122 : σ (col 45) ≠ σ (col 47) := fun h' => h122 (hσ h')
  replace h123 : σ (col 45) ≠ σ (col 49) := fun h' => h123 (hσ h')
  replace h124 : σ (col 46) ≠ σ (col 48) := fun h' => h124 (hσ h')
  replace h125 : σ (col 47) ≠ σ (col 50) := fun h' => h125 (hσ h')
  replace h126 : σ (col 48) ≠ σ (col 55) := fun h' => h126 (hσ h')
  replace h127 : σ (col 51) ≠ σ (col 52) := fun h' => h127 (hσ h')
  replace h128 : σ (col 51) ≠ σ (col 53) := fun h' => h128 (hσ h')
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
  generalize σ (col 38) = a38 at *
  generalize σ (col 39) = a39 at *
  generalize σ (col 40) = a40 at *
  generalize σ (col 41) = a41 at *
  generalize σ (col 42) = a42 at *
  generalize σ (col 43) = a43 at *
  generalize σ (col 44) = a44 at *
  generalize σ (col 45) = a45 at *
  generalize σ (col 46) = a46 at *
  generalize σ (col 47) = a47 at *
  generalize σ (col 48) = a48 at *
  generalize σ (col 49) = a49 at *
  generalize σ (col 50) = a50 at *
  generalize σ (col 51) = a51 at *
  generalize σ (col 52) = a52 at *
  generalize σ (col 53) = a53 at *
  generalize σ (col 54) = a54 at *
  generalize σ (col 55) = a55 at *
  generalize σ (col 56) = a56 at *
  clear hσ
  subst hU
  subst hW
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a51 with rfl | rfl | rfl
  exact h80 rfl
  exact h127 rfl
  rcases fin3 a36 with rfl | rfl | rfl
  exact h78 rfl
  exact h111 rfl
  rcases fin3 a53 with rfl | rfl | rfl
  exact h35 rfl
  rcases fin3 a40 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact h22 rfl
  exact h23 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h32 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h33 rfl
  exact h103 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact h67 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h48 rfl
  exact h47 rfl
  exact h49 rfl
  exact h68 rfl
  exact h21 rfl
  exact h115 rfl
  exact h110 rfl
  exact h128 rfl
  exact h81 rfl
  rcases fin3 a51 with rfl | rfl | rfl
  rcases fin3 a36 with rfl | rfl | rfl
  rcases fin3 a40 with rfl | rfl | rfl
  exact h110 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  exact h3 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h33 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h32 rfl
  exact h103 rfl
  rcases fin3 a56 with rfl | rfl | rfl
  exact h70 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h12 rfl
  exact h16 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h20 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h64 rfl
  exact h66 rfl
  rcases fin3 a38 with rfl | rfl | rfl
  rcases fin3 a45 with rfl | rfl | rfl
  exact h114 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact h42 rfl
  exact h43 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h47 rfl
  exact h48 rfl
  rcases fin3 a53 with rfl | rfl | rfl
  exact h35 rfl
  exact h115 rfl
  rcases fin3 a54 with rfl | rfl | rfl
  rcases fin3 a50 with rfl | rfl | rfl
  rcases fin3 a42 with rfl | rfl | rfl
  exact h119 rfl
  exact h118 rfl
  rcases fin3 a47 with rfl | rfl | rfl
  exact h125 rfl
  exact h122 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h57 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h62 rfl
  exact h58 rfl
  exact h15 rfl
  exact h53 rfl
  exact h59 rfl
  exact h54 rfl
  exact h40 rfl
  exact h55 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h54 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h53 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h58 rfl
  exact h62 rfl
  exact h15 rfl
  exact h59 rfl
  exact h40 rfl
  exact h57 rfl
  rcases fin3 a47 with rfl | rfl | rfl
  rcases fin3 a49 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h77 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h73 rfl
  exact h74 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h94 rfl
  exact h109 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h10 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact h4 rfl
  exact h7 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h18 rfl
  exact h99 rfl
  rcases fin3 a42 with rfl | rfl | rfl
  exact h19 rfl
  exact h119 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  exact h75 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h106 rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h93 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h17 rfl
  exact h50 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  exact h117 rfl
  exact h120 rfl
  exact h51 rfl
  exact h92 rfl
  exact h91 rfl
  exact h112 rfl
  exact h71 rfl
  exact h124 rfl
  exact h65 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h30 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h31 rfl
  exact h106 rfl
  exact h87 rfl
  exact h5 rfl
  exact h25 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h52 rfl
  exact h17 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h126 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  exact h75 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  exact h117 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  exact h91 rfl
  exact h71 rfl
  exact h112 rfl
  exact h106 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h31 rfl
  exact h28 rfl
  exact h30 rfl
  exact h39 rfl
  exact h75 rfl
  exact h105 rfl
  exact h62 rfl
  exact h61 rfl
  exact h15 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h31 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h124 rfl
  exact h87 rfl
  exact h65 rfl
  exact h120 rfl
  exact h51 rfl
  exact h8 rfl
  exact h95 rfl
  exact h1 rfl
  exact h121 rfl
  exact h11 rfl
  exact h108 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact h27 rfl
  exact h24 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h11 rfl
  exact h9 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a42 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h52 rfl
  exact h17 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h126 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h61 rfl
  exact h109 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  exact h75 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  exact h117 rfl
  exact h91 rfl
  exact h112 rfl
  exact h84 rfl
  exact h106 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h31 rfl
  exact h28 rfl
  exact h30 rfl
  exact h39 rfl
  exact h75 rfl
  exact h105 rfl
  exact h62 rfl
  exact h53 rfl
  exact h15 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h31 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h124 rfl
  exact h87 rfl
  exact h65 rfl
  exact h120 rfl
  exact h51 rfl
  exact h8 rfl
  exact h119 rfl
  exact h25 rfl
  exact h95 rfl
  exact h1 rfl
  exact h10 rfl
  exact h121 rfl
  exact h26 rfl
  exact h40 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact h36 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h28 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h105 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h73 rfl
  exact h74 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h84 rfl
  exact h86 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h94 rfl
  exact h109 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h10 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h31 rfl
  exact h106 rfl
  exact h87 rfl
  exact h121 rfl
  exact h11 rfl
  exact h108 rfl
  exact h90 rfl
  exact h71 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact h27 rfl
  exact h24 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h11 rfl
  exact h9 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h31 rfl
  exact h106 rfl
  exact h87 rfl
  exact h90 rfl
  exact h84 rfl
  exact h95 rfl
  exact h1 rfl
  exact h10 rfl
  exact h121 rfl
  exact h26 rfl
  exact h40 rfl
  exact h46 rfl
  exact h44 rfl
  exact h30 rfl
  exact h63 rfl
  exact h75 rfl
  exact h39 rfl
  exact h38 rfl
  exact h37 rfl
  exact h120 rfl
  exact h76 rfl
  exact h123 rfl
  exact h56 rfl
  exact h125 rfl
  exact h55 rfl
  exact h79 rfl
  exact h116 rfl
  exact h82 rfl
  exact h14 rfl
  exact h113 rfl
  exact h104 rfl
  exact h88 rfl
  exact h13 rfl
  exact h89 rfl
  exact h22 rfl
  exact h21 rfl
  exact h83 rfl
  exact h68 rfl
  exact h67 rfl
  exact h2 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact h0 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact h33 rfl
  exact h2 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact h32 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact h49 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a56 with rfl | rfl | rfl
  exact h70 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact h12 rfl
  exact h16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact h20 rfl
  exact h89 rfl
  rcases fin3 a38 with rfl | rfl | rfl
  rcases fin3 a45 with rfl | rfl | rfl
  exact h114 rfl
  rcases fin3 a53 with rfl | rfl | rfl
  exact h35 rfl
  rcases fin3 a50 with rfl | rfl | rfl
  rcases fin3 a42 with rfl | rfl | rfl
  exact h119 rfl
  exact h118 rfl
  rcases fin3 a47 with rfl | rfl | rfl
  exact h125 rfl
  exact h122 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact h57 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h62 rfl
  exact h53 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  exact h100 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h4 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h9 rfl
  exact h54 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact h41 rfl
  exact h1 rfl
  exact h95 rfl
  exact h43 rfl
  exact h40 rfl
  exact h8 rfl
  exact h10 rfl
  exact h19 rfl
  exact h7 rfl
  exact h6 rfl
  exact h13 rfl
  exact h66 rfl
  exact h59 rfl
  exact h58 rfl
  exact h15 rfl
  exact h55 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h58 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact h53 rfl
  exact h62 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact h64 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  exact h100 rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h65 rfl
  exact h126 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact h41 rfl
  exact h43 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact h54 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact h28 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  exact h11 rfl
  exact h121 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a42 with rfl | rfl | rfl
  exact h25 rfl
  exact h119 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h4 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a43 with rfl | rfl | rfl
  exact h51 rfl
  exact h120 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h77 rfl
  rcases fin3 a47 with rfl | rfl | rfl
  exact h55 rfl
  exact h125 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  rcases fin3 a49 with rfl | rfl | rfl
  exact h27 rfl
  exact h123 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a41 with rfl | rfl | rfl
  exact h91 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h50 rfl
  exact h93 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h71 rfl
  exact h73 rfl
  exact h72 rfl
  exact h117 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h5 rfl
  exact h90 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h112 rfl
  exact h63 rfl
  exact h105 rfl
  exact h91 rfl
  exact h117 rfl
  exact h84 rfl
  exact h109 rfl
  exact h108 rfl
  exact h76 rfl
  exact h17 rfl
  exact h52 rfl
  exact h19 rfl
  exact h24 rfl
  exact h26 rfl
  exact h39 rfl
  exact h9 rfl
  exact h10 rfl
  exact h40 rfl
  exact h1 rfl
  exact h95 rfl
  exact h29 rfl
  exact h31 rfl
  exact h7 rfl
  exact h6 rfl
  exact h13 rfl
  exact h66 rfl
  exact h59 rfl
  exact h15 rfl
  exact h57 rfl
  rcases fin3 a47 with rfl | rfl | rfl
  rcases fin3 a49 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact h40 rfl
  exact h43 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact h73 rfl
  exact h74 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h94 rfl
  exact h109 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h9 rfl
  exact h10 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h64 rfl
  exact h66 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact h4 rfl
  exact h7 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact h18 rfl
  exact h99 rfl
  rcases fin3 a42 with rfl | rfl | rfl
  exact h19 rfl
  exact h119 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact h27 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h77 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  exact h75 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h106 rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact h93 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h17 rfl
  exact h50 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  exact h117 rfl
  exact h120 rfl
  exact h51 rfl
  exact h92 rfl
  exact h91 rfl
  exact h112 rfl
  exact h71 rfl
  exact h124 rfl
  exact h65 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h30 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h31 rfl
  exact h106 rfl
  exact h87 rfl
  exact h5 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact h36 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h28 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact h105 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h31 rfl
  exact h106 rfl
  exact h87 rfl
  exact h5 rfl
  exact h63 rfl
  exact h75 rfl
  exact h39 rfl
  exact h38 rfl
  exact h37 rfl
  exact h120 rfl
  exact h76 rfl
  exact h25 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h52 rfl
  exact h17 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h126 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  exact h117 rfl
  exact h91 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h76 rfl
  exact h75 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h36 rfl
  exact h38 rfl
  exact h37 rfl
  exact h63 rfl
  exact h39 rfl
  exact h112 rfl
  exact h71 rfl
  exact h106 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h76 rfl
  exact h75 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h36 rfl
  exact h38 rfl
  exact h37 rfl
  exact h105 rfl
  exact h28 rfl
  exact h39 rfl
  exact h30 rfl
  exact h62 rfl
  exact h61 rfl
  exact h15 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h31 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h124 rfl
  exact h87 rfl
  exact h65 rfl
  exact h120 rfl
  exact h51 rfl
  exact h8 rfl
  exact h121 rfl
  exact h11 rfl
  exact h100 rfl
  exact h13 rfl
  exact h108 rfl
  exact h1 rfl
  exact h41 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact h27 rfl
  exact h24 rfl
  rcases fin3 a44 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact h11 rfl
  exact h9 rfl
  rcases fin3 a39 with rfl | rfl | rfl
  exact h69 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact h42 rfl
  exact h43 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact h64 rfl
  exact h66 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact h85 rfl
  exact h86 rfl
  rcases fin3 a42 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact h19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact h52 rfl
  exact h17 rfl
  rcases fin3 a43 with rfl | rfl | rfl
  rcases fin3 a48 with rfl | rfl | rfl
  rcases fin3 a46 with rfl | rfl | rfl
  exact h124 rfl
  rcases fin3 a55 with rfl | rfl | rfl
  exact h126 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a35 with rfl | rfl | rfl
  exact h61 rfl
  exact h109 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact h90 rfl
  rcases fin3 a41 with rfl | rfl | rfl
  exact h117 rfl
  exact h91 rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h105 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h76 rfl
  exact h75 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h36 rfl
  exact h38 rfl
  exact h37 rfl
  exact h63 rfl
  exact h39 rfl
  exact h112 rfl
  exact h84 rfl
  exact h106 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h31 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a37 with rfl | rfl | rfl
  exact h63 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact h76 rfl
  exact h75 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact h36 rfl
  exact h38 rfl
  exact h37 rfl
  exact h105 rfl
  exact h28 rfl
  exact h39 rfl
  exact h30 rfl
  exact h62 rfl
  exact h53 rfl
  exact h15 rfl
  exact h87 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact h29 rfl
  exact h31 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact h101 rfl
  exact h102 rfl
  rcases fin3 a46 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact h98 rfl
  exact h97 rfl
  exact h96 rfl
  exact h124 rfl
  exact h87 rfl
  exact h65 rfl
  exact h120 rfl
  exact h51 rfl
  exact h8 rfl
  exact h119 rfl
  exact h25 rfl
  exact h1 rfl
  exact h41 rfl
  exact h100 rfl
  exact h13 rfl
  exact h10 rfl
  exact h121 rfl
  exact h26 rfl
  exact h54 rfl
  exact h123 rfl
  exact h56 rfl
  exact h125 rfl
  exact h55 rfl
  exact h79 rfl
  exact h115 rfl
  exact h14 rfl
  exact h104 rfl
  exact h113 rfl
  exact h83 rfl
  exact h47 rfl
  exact h68 rfl
  exact h48 rfl
  exact h21 rfl
  exact h22 rfl
  exact h103 rfl
  exact h3 rfl
  exact h111 rfl
  exact h78 rfl
  exact h127 rfl
  exact h80 rfl
