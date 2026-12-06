import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27681

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27681

open PEqualNP.Outside.L_lib_27681 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27681 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 12), (0, 13), (0, 27), (0, 51), (1, 2), (1, 14), (1, 15), (1, 19), (2, 6), (2, 7), (2, 20), (2, 22), (2, 23), (2, 36), (2, 37), (2, 38), (2, 40), (2, 52), (2, 53), (3, 23), (3, 38), (3, 46), (4, 12), (4, 20), (4, 25), (4, 30), (4, 35), (5, 12), (5, 30), (5, 54), (5, 56), (6, 13), (6, 49), (7, 24), (7, 37), (8, 12), (8, 18), (8, 43), (8, 56), (9, 16), (9, 26), (9, 34), (9, 41), (10, 11), (10, 41), (10, 45), (10, 47), (11, 18), (11, 43), (11, 49), (12, 16), (13, 38), (13, 45), (13, 56), (14, 20), (14, 42), (14, 55), (15, 23), (15, 46), (15, 55), (16, 18), (16, 25), (16, 34), (17, 24), (17, 28), (17, 29), (17, 31), (17, 50), (17, 51), (18, 41), (19, 34), (19, 38), (19, 41), (20, 32), (20, 38), (21, 27), (21, 31), (21, 48), (21, 51), (22, 24), (22, 54), (22, 55), (24, 28), (24, 44), (25, 34), (25, 39), (26, 29), (26, 42), (26, 50), (27, 45), (27, 47), (28, 33), (28, 37), (29, 41), (29, 47), (30, 44), (30, 48), (31, 33), (31, 47), (32, 42), (32, 50), (32, 53), (33, 44), (33, 48), (34, 42), (34, 55), (35, 39), (35, 48), (35, 51), (36, 43), (36, 56), (37, 50), (37, 53), (39, 46), (39, 55), (40, 43), (40, 49), (44, 54), (45, 49), (46, 51), (52, 54), (52, 56)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 2 ≠ col 20 := h (2, 20) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 2 = 0 ∧ c 20 = 1 :=
    ⟨fun v => sg (col 2) (col 20) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h1 : c 0 ≠ c 12 := hc (0, 12) (by decide)
  have h2 : c 0 ≠ c 13 := hc (0, 13) (by decide)
  have h3 : c 0 ≠ c 27 := hc (0, 27) (by decide)
  have h4 : c 0 ≠ c 51 := hc (0, 51) (by decide)
  have h5 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h6 : c 1 ≠ c 14 := hc (1, 14) (by decide)
  have h7 : c 1 ≠ c 15 := hc (1, 15) (by decide)
  have h8 : c 1 ≠ c 19 := hc (1, 19) (by decide)
  have h9 : c 2 ≠ c 6 := hc (2, 6) (by decide)
  have h10 : c 2 ≠ c 7 := hc (2, 7) (by decide)
  have h11 : c 2 ≠ c 20 := hc (2, 20) (by decide)
  have h12 : c 2 ≠ c 22 := hc (2, 22) (by decide)
  have h13 : c 2 ≠ c 23 := hc (2, 23) (by decide)
  have h14 : c 2 ≠ c 36 := hc (2, 36) (by decide)
  have h15 : c 2 ≠ c 37 := hc (2, 37) (by decide)
  have h16 : c 2 ≠ c 38 := hc (2, 38) (by decide)
  have h17 : c 2 ≠ c 40 := hc (2, 40) (by decide)
  have h18 : c 2 ≠ c 52 := hc (2, 52) (by decide)
  have h19 : c 2 ≠ c 53 := hc (2, 53) (by decide)
  have h20 : c 3 ≠ c 23 := hc (3, 23) (by decide)
  have h21 : c 3 ≠ c 38 := hc (3, 38) (by decide)
  have h22 : c 3 ≠ c 46 := hc (3, 46) (by decide)
  have h23 : c 4 ≠ c 12 := hc (4, 12) (by decide)
  have h24 : c 4 ≠ c 20 := hc (4, 20) (by decide)
  have h25 : c 4 ≠ c 25 := hc (4, 25) (by decide)
  have h26 : c 4 ≠ c 30 := hc (4, 30) (by decide)
  have h27 : c 4 ≠ c 35 := hc (4, 35) (by decide)
  have h28 : c 5 ≠ c 12 := hc (5, 12) (by decide)
  have h29 : c 5 ≠ c 30 := hc (5, 30) (by decide)
  have h30 : c 5 ≠ c 54 := hc (5, 54) (by decide)
  have h31 : c 5 ≠ c 56 := hc (5, 56) (by decide)
  have h32 : c 6 ≠ c 13 := hc (6, 13) (by decide)
  have h33 : c 6 ≠ c 49 := hc (6, 49) (by decide)
  have h34 : c 7 ≠ c 24 := hc (7, 24) (by decide)
  have h35 : c 7 ≠ c 37 := hc (7, 37) (by decide)
  have h36 : c 8 ≠ c 12 := hc (8, 12) (by decide)
  have h37 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h38 : c 8 ≠ c 43 := hc (8, 43) (by decide)
  have h39 : c 8 ≠ c 56 := hc (8, 56) (by decide)
  have h40 : c 9 ≠ c 16 := hc (9, 16) (by decide)
  have h41 : c 9 ≠ c 26 := hc (9, 26) (by decide)
  have h42 : c 9 ≠ c 34 := hc (9, 34) (by decide)
  have h43 : c 9 ≠ c 41 := hc (9, 41) (by decide)
  have h44 : c 10 ≠ c 11 := hc (10, 11) (by decide)
  have h45 : c 10 ≠ c 41 := hc (10, 41) (by decide)
  have h46 : c 10 ≠ c 45 := hc (10, 45) (by decide)
  have h47 : c 10 ≠ c 47 := hc (10, 47) (by decide)
  have h48 : c 11 ≠ c 18 := hc (11, 18) (by decide)
  have h49 : c 11 ≠ c 43 := hc (11, 43) (by decide)
  have h50 : c 11 ≠ c 49 := hc (11, 49) (by decide)
  have h51 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h52 : c 13 ≠ c 38 := hc (13, 38) (by decide)
  have h53 : c 13 ≠ c 45 := hc (13, 45) (by decide)
  have h54 : c 13 ≠ c 56 := hc (13, 56) (by decide)
  have h55 : c 14 ≠ c 20 := hc (14, 20) (by decide)
  have h56 : c 14 ≠ c 42 := hc (14, 42) (by decide)
  have h57 : c 14 ≠ c 55 := hc (14, 55) (by decide)
  have h58 : c 15 ≠ c 23 := hc (15, 23) (by decide)
  have h59 : c 15 ≠ c 46 := hc (15, 46) (by decide)
  have h60 : c 15 ≠ c 55 := hc (15, 55) (by decide)
  have h61 : c 16 ≠ c 18 := hc (16, 18) (by decide)
  have h62 : c 16 ≠ c 25 := hc (16, 25) (by decide)
  have h63 : c 16 ≠ c 34 := hc (16, 34) (by decide)
  have h64 : c 17 ≠ c 24 := hc (17, 24) (by decide)
  have h65 : c 17 ≠ c 28 := hc (17, 28) (by decide)
  have h66 : c 17 ≠ c 29 := hc (17, 29) (by decide)
  have h67 : c 17 ≠ c 31 := hc (17, 31) (by decide)
  have h68 : c 17 ≠ c 50 := hc (17, 50) (by decide)
  have h69 : c 17 ≠ c 51 := hc (17, 51) (by decide)
  have h70 : c 18 ≠ c 41 := hc (18, 41) (by decide)
  have h71 : c 19 ≠ c 34 := hc (19, 34) (by decide)
  have h72 : c 19 ≠ c 38 := hc (19, 38) (by decide)
  have h73 : c 19 ≠ c 41 := hc (19, 41) (by decide)
  have h74 : c 20 ≠ c 32 := hc (20, 32) (by decide)
  have h75 : c 20 ≠ c 38 := hc (20, 38) (by decide)
  have h76 : c 21 ≠ c 27 := hc (21, 27) (by decide)
  have h77 : c 21 ≠ c 31 := hc (21, 31) (by decide)
  have h78 : c 21 ≠ c 48 := hc (21, 48) (by decide)
  have h79 : c 21 ≠ c 51 := hc (21, 51) (by decide)
  have h80 : c 22 ≠ c 24 := hc (22, 24) (by decide)
  have h81 : c 22 ≠ c 54 := hc (22, 54) (by decide)
  have h82 : c 22 ≠ c 55 := hc (22, 55) (by decide)
  have h83 : c 24 ≠ c 28 := hc (24, 28) (by decide)
  have h84 : c 24 ≠ c 44 := hc (24, 44) (by decide)
  have h85 : c 25 ≠ c 34 := hc (25, 34) (by decide)
  have h86 : c 25 ≠ c 39 := hc (25, 39) (by decide)
  have h87 : c 26 ≠ c 29 := hc (26, 29) (by decide)
  have h88 : c 26 ≠ c 42 := hc (26, 42) (by decide)
  have h89 : c 26 ≠ c 50 := hc (26, 50) (by decide)
  have h90 : c 27 ≠ c 45 := hc (27, 45) (by decide)
  have h91 : c 27 ≠ c 47 := hc (27, 47) (by decide)
  have h92 : c 28 ≠ c 33 := hc (28, 33) (by decide)
  have h93 : c 28 ≠ c 37 := hc (28, 37) (by decide)
  have h94 : c 29 ≠ c 41 := hc (29, 41) (by decide)
  have h95 : c 29 ≠ c 47 := hc (29, 47) (by decide)
  have h96 : c 30 ≠ c 44 := hc (30, 44) (by decide)
  have h97 : c 30 ≠ c 48 := hc (30, 48) (by decide)
  have h98 : c 31 ≠ c 33 := hc (31, 33) (by decide)
  have h99 : c 31 ≠ c 47 := hc (31, 47) (by decide)
  have h100 : c 32 ≠ c 42 := hc (32, 42) (by decide)
  have h101 : c 32 ≠ c 50 := hc (32, 50) (by decide)
  have h102 : c 32 ≠ c 53 := hc (32, 53) (by decide)
  have h103 : c 33 ≠ c 44 := hc (33, 44) (by decide)
  have h104 : c 33 ≠ c 48 := hc (33, 48) (by decide)
  have h105 : c 34 ≠ c 42 := hc (34, 42) (by decide)
  have h106 : c 34 ≠ c 55 := hc (34, 55) (by decide)
  have h107 : c 35 ≠ c 39 := hc (35, 39) (by decide)
  have h108 : c 35 ≠ c 48 := hc (35, 48) (by decide)
  have h109 : c 35 ≠ c 51 := hc (35, 51) (by decide)
  have h110 : c 36 ≠ c 43 := hc (36, 43) (by decide)
  have h111 : c 36 ≠ c 56 := hc (36, 56) (by decide)
  have h112 : c 37 ≠ c 50 := hc (37, 50) (by decide)
  have h113 : c 37 ≠ c 53 := hc (37, 53) (by decide)
  have h114 : c 39 ≠ c 46 := hc (39, 46) (by decide)
  have h115 : c 39 ≠ c 55 := hc (39, 55) (by decide)
  have h116 : c 40 ≠ c 43 := hc (40, 43) (by decide)
  have h117 : c 40 ≠ c 49 := hc (40, 49) (by decide)
  have h118 : c 44 ≠ c 54 := hc (44, 54) (by decide)
  have h119 : c 45 ≠ c 49 := hc (45, 49) (by decide)
  have h120 : c 46 ≠ c 51 := hc (46, 51) (by decide)
  have h121 : c 52 ≠ c 54 := hc (52, 54) (by decide)
  have h122 : c 52 ≠ c 56 := hc (52, 56) (by decide)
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
  generalize c 48 = c48 at *
  generalize c 49 = c49 at *
  generalize c 50 = c50 at *
  generalize c 51 = c51 at *
  generalize c 52 = c52 at *
  generalize c 53 = c53 at *
  generalize c 54 = c54 at *
  generalize c 55 = c55 at *
  generalize c 56 = c56 at *
  subst hA
  subst hB
  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h75 rfl | skip
  rcases F3 c37 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h35 rfl | skip
    rcases F3 c53 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h113 rfl | skip
    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h102 rfl | skip
    rcases F3 c50 with rfl | rfl | rfl <;> first | exact h101 rfl | exact h112 rfl | skip
    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h68 rfl | skip
      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h64 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h80 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h83 rfl | skip
        rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h82 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h60 rfl | skip
        · rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
          · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h72 rfl | skip
            · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
              · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
              · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
          · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h72 rfl | skip
            · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
              · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
              rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | skip
                  · rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                  · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h61 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h71 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
                    rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                    · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
                    · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h70 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
                    rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h114 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
              · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h121 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h31 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h96 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                  · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
                  · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h114 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h72 rfl | skip
          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
          rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
          rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
          rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h120 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
          · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h64 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h83 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
        · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h82 rfl | skip
          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | skip
          · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h105 rfl | exact h106 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h94 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h91 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                  rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h90 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | skip
                  · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h119 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h51 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h111 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h96 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h26 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
              · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                  rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                  rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
              · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
              · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
          · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h105 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h73 rfl | skip
              · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h42 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                    · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h91 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h90 rfl | skip
                    · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h119 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h51 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                        rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h111 rfl | skip
                        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                        rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                        rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h96 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h26 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                  · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
                    rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                    · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                    · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                  · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
                  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h88 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | exact h94 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | skip
                  · rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | skip
                      · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h31 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h117 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h50 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h99 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h60 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                  · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h88 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h109 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h60 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h95 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h94 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h70 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h119 rfl | skip
                  · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h50 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | exact h70 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                  rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
        · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h82 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h72 rfl | skip
          · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
            rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h73 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
              · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h42 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
                  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                      rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h119 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h36 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                          rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h111 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h121 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                  · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                    · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                    · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                  rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                    · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h91 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h90 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                        · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | skip
                          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                          · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h39 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h49 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                        · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h121 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h31 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h51 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                  · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h49 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h121 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h30 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h71 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | exact h120 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                  · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h121 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h30 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h79 rfl | exact h109 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h89 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h71 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h88 rfl | exact h105 rfl | skip
    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h72 rfl | skip
      rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h100 rfl | skip
      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h105 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
      rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h94 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h68 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h64 rfl | skip
      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h80 rfl | skip
      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h65 rfl | exact h83 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
      · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h60 rfl | skip
        rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
        · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
          rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h114 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
          · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
        · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
          · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
      · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
        rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
        rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h120 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
        · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h35 rfl | skip
    rcases F3 c53 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h113 rfl | skip
    rcases F3 c28 with rfl | rfl | rfl <;> first | exact h93 rfl | skip
    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h83 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h64 rfl | exact h65 rfl | skip
      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h80 rfl | skip
      rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h112 rfl | skip
      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h101 rfl | skip
      rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | skip
      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h57 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h72 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
        rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
        rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h86 rfl | skip
        · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
          · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
            · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
              rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
              rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
              rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
          · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
            · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
            · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
        · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h85 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
            rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
              rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
              rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h121 rfl | skip
            · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
            rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
            · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
              rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
              rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
            · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h96 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h26 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h57 rfl | skip
        rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h100 rfl | skip
        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
        rcases F3 c34 with rfl | rfl | rfl <;> first | exact h105 rfl | exact h106 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
        rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h94 rfl | skip
        rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
        · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
            rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
              rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
              · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
                rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
              · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
            · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
              · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
                rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
                rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
        · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
          rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
          rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
            rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
            rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
      · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h64 rfl | exact h65 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
        · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h72 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                  rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h101 rfl | skip
                  rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h100 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h56 rfl | skip
                  rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h106 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | exact h114 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h121 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
                · rcases F3 c39 with rfl | rfl | rfl <;> first | exact h107 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h86 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h71 rfl | exact h85 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                    · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c55 with rfl | rfl | rfl <;> first | exact h106 rfl | exact h115 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                        rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                        · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                        · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                          · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                          · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                        · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h71 rfl | exact h85 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h114 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h86 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h71 rfl | exact h85 rfl | skip
            · rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                    rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h101 rfl | skip
                    rcases F3 c42 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h100 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h56 rfl | skip
                    rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h106 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                    rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                    rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | exact h114 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | exact h106 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                      rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                      · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                        rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                        rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
                      · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                    · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                        rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                        rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                        · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                        · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                        · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | skip
                          · rcases F3 c42 with rfl | rfl | rfl <;> first | exact h100 rfl | exact h105 rfl | skip
                            rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h101 rfl | skip
                            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                            · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                            · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                          · rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | skip
                            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                              · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                              · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                            · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                              rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h114 rfl | skip
                              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                              · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                              · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                          rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                          · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                          · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
                  · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                      rcases F3 c55 with rfl | rfl | rfl <;> first | exact h106 rfl | exact h115 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                      rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                      · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                        rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                        · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                        · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                          · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                          · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | exact h106 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                          rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                          · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                          · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                        · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | skip
                          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                            rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                            · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                            · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                            · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                            · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                              · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                              · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                    rcases F3 c39 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h114 rfl | skip
                    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h86 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h85 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                    rcases F3 c55 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h106 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h82 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                      · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                      · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
              · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h120 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h82 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
                  rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
                  rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h101 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h25 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
                · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h82 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h85 rfl | exact h86 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h27 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                  · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h58 rfl | skip
            rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
            · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h82 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h57 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
              rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h101 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
            · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h82 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h85 rfl | exact h86 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h96 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h108 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
                  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h79 rfl | exact h109 rfl | skip
                  · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h109 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                    · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                    · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h55 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
          · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h82 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
              rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h101 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | exact h94 rfl | skip
            · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h63 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                  · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
                  · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h50 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h121 rfl | skip
                  · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                    rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                    · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h104 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | skip
                        · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h104 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | skip
                        · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                    rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h114 rfl | skip
                    rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                    rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                    · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                    · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                      rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                      rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                      rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h79 rfl | exact h109 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h107 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h109 rfl | skip
                  rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | skip
                  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                      rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                      · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                        rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                        rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                        · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                        · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                      · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                    · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                        · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | skip
                          · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | skip
                            · rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h90 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h53 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                          rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                      · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
                        · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                          · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
                              rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                              · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                              · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                              · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                                rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                              · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                                rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                                rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
                            rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                            · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                            · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                          rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h114 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                          · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                            rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                          · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                            rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                            rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h88 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h87 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
                    rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h91 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                    · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
          · rcases F3 c55 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h82 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
            rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
            · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h104 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h96 rfl | exact h97 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h54 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h106 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h71 rfl | skip
                    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                    rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                    rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                    rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                    · rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | exact h99 rfl | skip
                      · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                      rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                      rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                    · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h54 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                      rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                      · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h106 rfl | skip
                        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                        rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                      · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h71 rfl | skip
                        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h63 rfl | skip
                          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                          rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h62 rfl | skip
                          rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                          rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h110 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | skip
                          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                            · rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h49 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c39 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h115 rfl | skip
                      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                      · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | skip
                        · rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h85 rfl | skip
                          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                          rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h54 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                          · rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | skip
                            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                            · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                        · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h28 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h62 rfl | skip
                          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h63 rfl | exact h85 rfl | skip
                          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                          rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                          rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h54 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                          · rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | skip
                            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                            · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                      · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h85 rfl | exact h106 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h71 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h95 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h119 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                        rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                        rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h111 rfl | skip
                        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                        rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                        rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h79 rfl | skip
                · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h104 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h96 rfl | exact h97 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | skip
                  · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h96 rfl | exact h97 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                    rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | skip
                    · rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
            · rcases F3 c46 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h120 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h85 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h71 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                  · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                  rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                        rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                        rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                        rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                        · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                          · rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | skip
                            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h117 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | skip
                            · rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h50 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | exact h116 rfl | skip
                            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                          rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | skip
                          rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                          rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                          rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                          rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                      · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | skip
                        · rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
                          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                          · rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | skip
                            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h117 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | skip
                            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h119 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | skip
                            · rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h50 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | exact h116 rfl | skip
                            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                        · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                          rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                          rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
                          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | skip
                            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                              rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | skip
                              rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                              rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                              rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                              rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                            · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | skip
                              · rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h50 rfl | skip
                                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h111 rfl | skip
                              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                                rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h111 rfl | skip
                          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                            rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | skip
                            rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                            rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                            rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                            rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | exact h117 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h95 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                      rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                      rcases F3 c54 with rfl | rfl | rfl <;> first | exact h81 rfl | exact h118 rfl | skip
                      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
                      rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | skip
                      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h50 rfl | skip
                        rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h73 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | exact h116 rfl | skip
                      · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h110 rfl | exact h116 rfl | skip
                        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | exact h61 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                    · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
                    · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                      rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | exact h108 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h85 rfl | exact h106 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h63 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h4 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h71 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h87 rfl | skip
                rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h89 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
                · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                  rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h50 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
      · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h64 rfl | exact h65 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h80 rfl | skip
        rcases F3 c50 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h112 rfl | skip
        rcases F3 c55 with rfl | rfl | rfl <;> first | exact h82 rfl | skip
        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h57 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h60 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h72 rfl | skip
          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h58 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
          rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h59 rfl | skip
          rcases F3 c39 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h115 rfl | skip
          rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h120 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
          rcases F3 c41 with rfl | rfl | rfl <;> first | exact h73 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h87 rfl | exact h89 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h71 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
            rcases F3 c25 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h85 rfl | exact h86 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
            · rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | exact h99 rfl | skip
            · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h57 rfl | skip
          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h106 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h8 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h63 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h89 rfl | skip
              rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h4 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h20 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h50 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
                · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h50 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h38 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
              · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h79 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h99 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                  · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
                · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h79 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | exact h104 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h42 rfl | skip
              rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h115 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
              · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h51 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
                · rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h121 rfl | skip
                  rcases F3 c56 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h122 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h110 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h49 rfl | skip
                  rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                  rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h33 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h52 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                  rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h119 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h46 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h79 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                  rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h103 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h98 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | exact h118 rfl | skip
              · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h107 rfl | exact h109 rfl | skip
                rcases F3 c46 with rfl | rfl | rfl <;> first | exact h114 rfl | exact h120 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h51 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h52 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h59 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                  rcases F3 c54 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h81 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h118 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h91 rfl | exact h99 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h47 rfl | skip
                    rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h45 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h70 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                    rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                    rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                  · rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h70 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
                      · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h90 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h99 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                        rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                        rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h116 rfl | skip
                        rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                        rcases F3 c49 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h117 rfl | exact h119 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                      rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                      rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h90 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h31 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h39 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h61 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h111 rfl | skip
                  rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h70 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h108 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                  rcases F3 c52 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h122 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h78 rfl | skip
                  · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h53 rfl | exact h90 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h91 rfl | exact h95 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c47 with rfl | rfl | rfl <;> first | exact h95 rfl | exact h99 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h91 rfl | skip
                    rcases F3 c43 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                    rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | exact h90 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h71 rfl | exact h72 rfl | skip
            rcases F3 c42 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h105 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h88 rfl | exact h89 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h63 rfl | skip
            rcases F3 c25 with rfl | rfl | rfl <;> first | exact h62 rfl | exact h85 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h74 rfl | exact h100 rfl | skip
            rcases F3 c41 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h73 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h70 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h66 rfl | exact h94 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h45 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
              rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h95 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
              rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
              rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h91 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
              rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h90 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
              rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | exact h109 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h52 rfl | skip
              · rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                rcases F3 c47 with rfl | rfl | rfl <;> first | exact h47 rfl | skip
                · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h90 rfl | exact h91 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h109 rfl | skip
                  rcases F3 c39 with rfl | rfl | rfl <;> first | exact h86 rfl | exact h107 rfl | skip
                  rcases F3 c46 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h120 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h59 rfl | exact h60 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h76 rfl | skip
                  · rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h108 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h97 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h104 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h96 rfl | exact h103 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h77 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                    rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                    rcases F3 c48 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h97 rfl | exact h104 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h67 rfl | exact h99 rfl | skip
                  rcases F3 c33 with rfl | rfl | rfl <;> first | exact h92 rfl | exact h98 rfl | skip
                  rcases F3 c44 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h103 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h96 rfl | skip
                  rcases F3 c48 with rfl | rfl | rfl <;> first | exact h97 rfl | exact h104 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h90 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h108 rfl | skip
                  rcases F3 c51 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h69 rfl | exact h109 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h32 rfl | skip
                rcases F3 c45 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h53 rfl | skip
                rcases F3 c49 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h119 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h50 rfl | skip
                rcases F3 c40 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h117 rfl | skip
                rcases F3 c43 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h116 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h110 rfl | skip
                rcases F3 c56 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h54 rfl | exact h111 rfl | skip
