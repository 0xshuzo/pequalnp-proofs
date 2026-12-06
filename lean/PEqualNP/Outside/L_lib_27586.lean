import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27586

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27586

open PEqualNP.Outside.L_lib_27586 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27586 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 20), (0, 39), (1, 4), (1, 36), (1, 37), (1, 43), (1, 44), (2, 5), (2, 13), (2, 18), (2, 21), (2, 45), (3, 19), (3, 22), (3, 27), (3, 37), (4, 20), (4, 30), (4, 35), (4, 39), (5, 11), (5, 16), (5, 27), (6, 7), (6, 23), (6, 37), (6, 39), (6, 41), (6, 46), (7, 14), (7, 22), (7, 37), (7, 40), (8, 11), (8, 13), (8, 18), (8, 39), (9, 16), (9, 19), (9, 27), (9, 28), (10, 14), (10, 19), (10, 23), (10, 28), (10, 34), (10, 35), (10, 38), (10, 46), (11, 26), (11, 45), (12, 16), (12, 17), (12, 28), (12, 46), (13, 23), (13, 26), (13, 46), (14, 36), (14, 41), (15, 25), (15, 29), (15, 31), (15, 40), (16, 26), (17, 23), (17, 26), (17, 41), (18, 22), (18, 27), (20, 21), (20, 25), (20, 40), (21, 30), (21, 47), (22, 39), (22, 41), (23, 45), (24, 35), (24, 38), (24, 42), (24, 43), (25, 35), (25, 37), (25, 41), (25, 47), (27, 29), (29, 36), (29, 42), (29, 44), (30, 33), (30, 44), (31, 36), (31, 47), (32, 33), (32, 42), (32, 43), (32, 44), (33, 47), (34, 36), (34, 47), (35, 40), (38, 47), (39, 45), (40, 42), (41, 46), (43, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 10 ≠ col 23 := h (10, 23) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 10 = 0 ∧ c 23 = 1 :=
    ⟨fun v => sg (col 10) (col 23) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 20 := hc (0, 20) (by decide)
  have h1 : c 0 ≠ c 39 := hc (0, 39) (by decide)
  have h2 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h3 : c 1 ≠ c 36 := hc (1, 36) (by decide)
  have h4 : c 1 ≠ c 37 := hc (1, 37) (by decide)
  have h5 : c 1 ≠ c 43 := hc (1, 43) (by decide)
  have h6 : c 1 ≠ c 44 := hc (1, 44) (by decide)
  have h7 : c 2 ≠ c 5 := hc (2, 5) (by decide)
  have h8 : c 2 ≠ c 13 := hc (2, 13) (by decide)
  have h9 : c 2 ≠ c 18 := hc (2, 18) (by decide)
  have h10 : c 2 ≠ c 21 := hc (2, 21) (by decide)
  have h11 : c 2 ≠ c 45 := hc (2, 45) (by decide)
  have h12 : c 3 ≠ c 19 := hc (3, 19) (by decide)
  have h13 : c 3 ≠ c 22 := hc (3, 22) (by decide)
  have h14 : c 3 ≠ c 27 := hc (3, 27) (by decide)
  have h15 : c 3 ≠ c 37 := hc (3, 37) (by decide)
  have h16 : c 4 ≠ c 20 := hc (4, 20) (by decide)
  have h17 : c 4 ≠ c 30 := hc (4, 30) (by decide)
  have h18 : c 4 ≠ c 35 := hc (4, 35) (by decide)
  have h19 : c 4 ≠ c 39 := hc (4, 39) (by decide)
  have h20 : c 5 ≠ c 11 := hc (5, 11) (by decide)
  have h21 : c 5 ≠ c 16 := hc (5, 16) (by decide)
  have h22 : c 5 ≠ c 27 := hc (5, 27) (by decide)
  have h23 : c 6 ≠ c 7 := hc (6, 7) (by decide)
  have h24 : c 6 ≠ c 23 := hc (6, 23) (by decide)
  have h25 : c 6 ≠ c 37 := hc (6, 37) (by decide)
  have h26 : c 6 ≠ c 39 := hc (6, 39) (by decide)
  have h27 : c 6 ≠ c 41 := hc (6, 41) (by decide)
  have h28 : c 6 ≠ c 46 := hc (6, 46) (by decide)
  have h29 : c 7 ≠ c 14 := hc (7, 14) (by decide)
  have h30 : c 7 ≠ c 22 := hc (7, 22) (by decide)
  have h31 : c 7 ≠ c 37 := hc (7, 37) (by decide)
  have h32 : c 7 ≠ c 40 := hc (7, 40) (by decide)
  have h33 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h34 : c 8 ≠ c 13 := hc (8, 13) (by decide)
  have h35 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h36 : c 8 ≠ c 39 := hc (8, 39) (by decide)
  have h37 : c 9 ≠ c 16 := hc (9, 16) (by decide)
  have h38 : c 9 ≠ c 19 := hc (9, 19) (by decide)
  have h39 : c 9 ≠ c 27 := hc (9, 27) (by decide)
  have h40 : c 9 ≠ c 28 := hc (9, 28) (by decide)
  have h41 : c 10 ≠ c 14 := hc (10, 14) (by decide)
  have h42 : c 10 ≠ c 19 := hc (10, 19) (by decide)
  have h43 : c 10 ≠ c 23 := hc (10, 23) (by decide)
  have h44 : c 10 ≠ c 28 := hc (10, 28) (by decide)
  have h45 : c 10 ≠ c 34 := hc (10, 34) (by decide)
  have h46 : c 10 ≠ c 35 := hc (10, 35) (by decide)
  have h47 : c 10 ≠ c 38 := hc (10, 38) (by decide)
  have h48 : c 10 ≠ c 46 := hc (10, 46) (by decide)
  have h49 : c 11 ≠ c 26 := hc (11, 26) (by decide)
  have h50 : c 11 ≠ c 45 := hc (11, 45) (by decide)
  have h51 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h52 : c 12 ≠ c 17 := hc (12, 17) (by decide)
  have h53 : c 12 ≠ c 28 := hc (12, 28) (by decide)
  have h54 : c 12 ≠ c 46 := hc (12, 46) (by decide)
  have h55 : c 13 ≠ c 23 := hc (13, 23) (by decide)
  have h56 : c 13 ≠ c 26 := hc (13, 26) (by decide)
  have h57 : c 13 ≠ c 46 := hc (13, 46) (by decide)
  have h58 : c 14 ≠ c 36 := hc (14, 36) (by decide)
  have h59 : c 14 ≠ c 41 := hc (14, 41) (by decide)
  have h60 : c 15 ≠ c 25 := hc (15, 25) (by decide)
  have h61 : c 15 ≠ c 29 := hc (15, 29) (by decide)
  have h62 : c 15 ≠ c 31 := hc (15, 31) (by decide)
  have h63 : c 15 ≠ c 40 := hc (15, 40) (by decide)
  have h64 : c 16 ≠ c 26 := hc (16, 26) (by decide)
  have h65 : c 17 ≠ c 23 := hc (17, 23) (by decide)
  have h66 : c 17 ≠ c 26 := hc (17, 26) (by decide)
  have h67 : c 17 ≠ c 41 := hc (17, 41) (by decide)
  have h68 : c 18 ≠ c 22 := hc (18, 22) (by decide)
  have h69 : c 18 ≠ c 27 := hc (18, 27) (by decide)
  have h70 : c 20 ≠ c 21 := hc (20, 21) (by decide)
  have h71 : c 20 ≠ c 25 := hc (20, 25) (by decide)
  have h72 : c 20 ≠ c 40 := hc (20, 40) (by decide)
  have h73 : c 21 ≠ c 30 := hc (21, 30) (by decide)
  have h74 : c 21 ≠ c 47 := hc (21, 47) (by decide)
  have h75 : c 22 ≠ c 39 := hc (22, 39) (by decide)
  have h76 : c 22 ≠ c 41 := hc (22, 41) (by decide)
  have h77 : c 23 ≠ c 45 := hc (23, 45) (by decide)
  have h78 : c 24 ≠ c 35 := hc (24, 35) (by decide)
  have h79 : c 24 ≠ c 38 := hc (24, 38) (by decide)
  have h80 : c 24 ≠ c 42 := hc (24, 42) (by decide)
  have h81 : c 24 ≠ c 43 := hc (24, 43) (by decide)
  have h82 : c 25 ≠ c 35 := hc (25, 35) (by decide)
  have h83 : c 25 ≠ c 37 := hc (25, 37) (by decide)
  have h84 : c 25 ≠ c 41 := hc (25, 41) (by decide)
  have h85 : c 25 ≠ c 47 := hc (25, 47) (by decide)
  have h86 : c 27 ≠ c 29 := hc (27, 29) (by decide)
  have h87 : c 29 ≠ c 36 := hc (29, 36) (by decide)
  have h88 : c 29 ≠ c 42 := hc (29, 42) (by decide)
  have h89 : c 29 ≠ c 44 := hc (29, 44) (by decide)
  have h90 : c 30 ≠ c 33 := hc (30, 33) (by decide)
  have h91 : c 30 ≠ c 44 := hc (30, 44) (by decide)
  have h92 : c 31 ≠ c 36 := hc (31, 36) (by decide)
  have h93 : c 31 ≠ c 47 := hc (31, 47) (by decide)
  have h94 : c 32 ≠ c 33 := hc (32, 33) (by decide)
  have h95 : c 32 ≠ c 42 := hc (32, 42) (by decide)
  have h96 : c 32 ≠ c 43 := hc (32, 43) (by decide)
  have h97 : c 32 ≠ c 44 := hc (32, 44) (by decide)
  have h98 : c 33 ≠ c 47 := hc (33, 47) (by decide)
  have h99 : c 34 ≠ c 36 := hc (34, 36) (by decide)
  have h100 : c 34 ≠ c 47 := hc (34, 47) (by decide)
  have h101 : c 35 ≠ c 40 := hc (35, 40) (by decide)
  have h102 : c 38 ≠ c 47 := hc (38, 47) (by decide)
  have h103 : c 39 ≠ c 45 := hc (39, 45) (by decide)
  have h104 : c 40 ≠ c 42 := hc (40, 42) (by decide)
  have h105 : c 41 ≠ c 46 := hc (41, 46) (by decide)
  have h106 : c 43 ≠ c 47 := hc (43, 47) (by decide)
  clear hc
  generalize c 0 = c0 at *
  generalize c 1 = c1 at *
  generalize c 2 = c2 at *
  generalize c 3 = c3 at *
  generalize c 4 = c4 at *
  generalize c 5 = c5 at *
  generalize c 6 = c6 at *
  generalize c 7 = c7 at *
  generalize c 8 = c8 at *
  generalize c 9 = c9 at *
  generalize c 10 = c10 at *
  generalize c 11 = c11 at *
  generalize c 12 = c12 at *
  generalize c 13 = c13 at *
  generalize c 14 = c14 at *
  generalize c 15 = c15 at *
  generalize c 16 = c16 at *
  generalize c 17 = c17 at *
  generalize c 18 = c18 at *
  generalize c 19 = c19 at *
  generalize c 20 = c20 at *
  generalize c 21 = c21 at *
  generalize c 22 = c22 at *
  generalize c 23 = c23 at *
  generalize c 24 = c24 at *
  generalize c 25 = c25 at *
  generalize c 26 = c26 at *
  generalize c 27 = c27 at *
  generalize c 28 = c28 at *
  generalize c 29 = c29 at *
  generalize c 30 = c30 at *
  generalize c 31 = c31 at *
  generalize c 32 = c32 at *
  generalize c 33 = c33 at *
  generalize c 34 = c34 at *
  generalize c 35 = c35 at *
  generalize c 36 = c36 at *
  generalize c 37 = c37 at *
  generalize c 38 = c38 at *
  generalize c 39 = c39 at *
  generalize c 40 = c40 at *
  generalize c 41 = c41 at *
  generalize c 42 = c42 at *
  generalize c 43 = c43 at *
  generalize c 44 = c44 at *
  generalize c 45 = c45 at *
  generalize c 46 = c46 at *
  generalize c 47 = c47 at *
  subst hA
  subst hB
  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h48 rfl | skip
  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
    · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h105 rfl | skip
      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h59 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h29 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h67 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h53 rfl | skip
      rcases F3 c37 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h31 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h83 rfl | exact h84 rfl | skip
      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
      · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h58 rfl | exact h99 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h62 rfl | skip
        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h63 rfl | skip
        rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h79 rfl | exact h80 rfl | skip
        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h81 rfl | exact h106 rfl | skip
      · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h58 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h62 rfl | skip
          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h46 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h101 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h80 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h97 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h81 rfl | exact h96 rfl | skip
          · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h88 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h97 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h81 rfl | exact h96 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h106 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h46 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h71 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h70 rfl | exact h74 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h90 rfl | exact h98 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h96 rfl | skip
            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h26 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h42 rfl | skip
            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h72 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h104 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h88 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h34 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h71 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h26 rfl | skip
            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h40 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h42 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h39 rfl | exact h69 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h70 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
    · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h105 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h67 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
      · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h31 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h83 rfl | exact h84 rfl | skip
        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h82 rfl | skip
        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h101 rfl | skip
        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | skip
            · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h58 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h62 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h99 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h80 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h79 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h81 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h90 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
            · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h58 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h99 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h74 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | exact h86 rfl | skip
                · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h74 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h70 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h22 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h77 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h68 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h69 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h22 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h33 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h77 rfl | skip
              · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h91 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h73 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | exact h42 rfl | skip
                · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h55 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h71 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h70 rfl | exact h74 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h90 rfl | exact h98 rfl | skip
            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h26 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h106 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h96 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h104 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h91 rfl | exact h97 rfl | skip
        · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
          rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h104 rfl | skip
          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h106 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h99 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h58 rfl | skip
          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h91 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h10 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h21 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h49 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h34 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h36 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h103 rfl | skip
            · rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | exact h42 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h68 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h69 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h22 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h33 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h87 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h77 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h89 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
            · rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h74 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h68 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h22 rfl | exact h69 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h75 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h74 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h70 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h22 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
                  rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h77 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h68 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h74 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h69 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h22 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h33 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | skip
                  rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h77 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h42 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h30 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h75 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h103 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | exact h64 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | exact h64 rfl | skip
      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h41 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h76 rfl | skip
        rcases F3 c37 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h31 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h42 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h83 rfl | skip
        · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h82 rfl | skip
          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h101 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h63 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h70 rfl | exact h74 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h93 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h58 rfl | exact h92 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h106 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h81 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h90 rfl | exact h98 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h95 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h89 rfl | exact h91 rfl | exact h97 rfl | skip
          · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h58 rfl | exact h99 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h92 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h88 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h106 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
        · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h82 rfl | skip
          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h58 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h106 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h81 rfl | skip
              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h63 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h70 rfl | exact h74 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h51 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h10 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h55 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h68 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h35 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h33 rfl | skip
                rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h92 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h36 rfl | skip
                rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h88 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
              · rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h104 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h88 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h51 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
                rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h71 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h70 rfl | exact h74 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h73 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h90 rfl | exact h98 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h26 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h106 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h96 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h91 rfl | exact h97 rfl | skip
          · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h106 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h58 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h63 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h51 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h88 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
            · rcases F3 c42 with rfl | rfl | rfl <;> first | exact h80 rfl | exact h104 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h88 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h86 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h51 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h94 rfl | exact h98 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h89 rfl | exact h97 rfl | skip
  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h28 rfl | skip
    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h57 rfl | skip
    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h105 rfl | skip
    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h59 rfl | skip
    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h29 rfl | skip
    rcases F3 c37 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h31 rfl | skip
    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h83 rfl | exact h84 rfl | skip
    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
    · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h77 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h66 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
          rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | exact h53 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h11 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h35 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h68 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h20 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h65 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h51 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | exact h53 rfl | skip
            · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h66 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h64 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | exact h53 rfl | skip
          · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h66 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h64 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h21 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h69 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
            rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | exact h53 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h75 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h68 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h42 rfl | skip
        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h69 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h22 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h33 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h37 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h54 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h50 rfl | exact h103 rfl | skip
    · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h100 rfl | skip
      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h58 rfl | exact h99 rfl | skip
      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h93 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h62 rfl | skip
      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h87 rfl | skip
      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h102 rfl | skip
      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h63 rfl | skip
      rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h104 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h79 rfl | exact h80 rfl | skip
      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h81 rfl | exact h106 rfl | skip
