import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27825_aux

def perm (p q r : Fin 3) : Fin 3 := if r = p then 0 else if r = q then 1 else 2

theorem perm_inj : ∀ p q r s : Fin 3, p ≠ q → perm p q r = perm p q s → r = s := by decide

theorem perm_p : ∀ p q : Fin 3, perm p q p = 0 := by decide

theorem perm_q : ∀ p q : Fin 3, p ≠ q → perm p q q = 1 := by decide

end PEqualNP.Outside.L_lib_27825_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27825 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 16), (0, 23), (0, 44), (1, 50), (1, 55), (1, 56), (2, 7), (2, 8), (2, 12), (2, 45), (3, 22), (3, 25), (3, 30), (4, 28), (4, 33), (4, 50), (5, 24), (5, 41), (5, 48), (5, 52), (6, 26), (6, 27), (6, 42), (6, 54), (7, 14), (7, 32), (7, 38), (8, 18), (8, 38), (8, 46), (9, 13), (9, 33), (9, 41), (9, 52), (10, 17), (10, 26), (10, 50), (10, 53), (11, 15), (11, 16), (11, 21), (11, 23), (12, 14), (12, 19), (12, 43), (13, 15), (13, 21), (13, 31), (14, 42), (14, 46), (15, 34), (15, 52), (16, 22), (16, 34), (17, 18), (17, 27), (17, 36), (18, 20), (18, 53), (19, 32), (19, 38), (19, 45), (20, 26), (20, 40), (20, 54), (21, 50), (22, 55), (22, 56), (23, 50), (24, 39), (24, 50), (25, 28), (25, 51), (25, 56), (26, 35), (27, 35), (27, 40), (28, 37), (28, 47), (29, 38), (29, 43), (29, 45), (29, 46), (30, 44), (30, 51), (30, 57), (31, 33), (31, 50), (32, 43), (32, 46), (33, 47), (34, 49), (34, 55), (35, 36), (35, 53), (36, 42), (36, 54), (37, 50), (37, 56), (39, 41), (39, 51), (39, 57), (40, 42), (40, 49), (40, 55), (41, 47), (42, 43), (42, 45), (44, 50), (47, 51), (48, 49), (48, 50), (49, 52), (50, 57), (53, 54)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have T : ∀ {v a b e : Fin 3}, a = 0 → b = 1 → e = 2 → v ≠ a → v ≠ b → v ≠ e → False := by decide
  have U0 : ∀ {v a b : Fin 3}, a = 1 → b = 2 → v ≠ a → v ≠ b → v = 0 := by decide
  have U1 : ∀ {v a b : Fin 3}, a = 0 → b = 2 → v ≠ a → v ≠ b → v = 1 := by decide
  have U2 : ∀ {v a b : Fin 3}, a = 0 → b = 1 → v ≠ a → v ≠ b → v = 2 := by decide
  have h0 : c 0 ≠ c 3 := h (0, 3) (by simp)
  have h1 : c 0 ≠ c 16 := h (0, 16) (by simp)
  have h2 : c 0 ≠ c 23 := h (0, 23) (by simp)
  have h3 : c 0 ≠ c 44 := h (0, 44) (by simp)
  have h4 : c 1 ≠ c 50 := h (1, 50) (by simp)
  have h5 : c 1 ≠ c 55 := h (1, 55) (by simp)
  have h6 : c 1 ≠ c 56 := h (1, 56) (by simp)
  have h7 : c 2 ≠ c 7 := h (2, 7) (by simp)
  have h8 : c 2 ≠ c 8 := h (2, 8) (by simp)
  have h9 : c 2 ≠ c 12 := h (2, 12) (by simp)
  have h10 : c 2 ≠ c 45 := h (2, 45) (by simp)
  have h11 : c 3 ≠ c 22 := h (3, 22) (by simp)
  have h12 : c 3 ≠ c 25 := h (3, 25) (by simp)
  have h13 : c 3 ≠ c 30 := h (3, 30) (by simp)
  have h14 : c 4 ≠ c 28 := h (4, 28) (by simp)
  have h15 : c 4 ≠ c 33 := h (4, 33) (by simp)
  have h16 : c 4 ≠ c 50 := h (4, 50) (by simp)
  have h17 : c 5 ≠ c 24 := h (5, 24) (by simp)
  have h18 : c 5 ≠ c 41 := h (5, 41) (by simp)
  have h19 : c 5 ≠ c 48 := h (5, 48) (by simp)
  have h20 : c 5 ≠ c 52 := h (5, 52) (by simp)
  have h21 : c 6 ≠ c 26 := h (6, 26) (by simp)
  have h22 : c 6 ≠ c 27 := h (6, 27) (by simp)
  have h23 : c 6 ≠ c 42 := h (6, 42) (by simp)
  have h24 : c 6 ≠ c 54 := h (6, 54) (by simp)
  have h25 : c 7 ≠ c 14 := h (7, 14) (by simp)
  have h26 : c 7 ≠ c 32 := h (7, 32) (by simp)
  have h27 : c 7 ≠ c 38 := h (7, 38) (by simp)
  have h28 : c 8 ≠ c 18 := h (8, 18) (by simp)
  have h29 : c 8 ≠ c 38 := h (8, 38) (by simp)
  have h30 : c 8 ≠ c 46 := h (8, 46) (by simp)
  have h31 : c 9 ≠ c 13 := h (9, 13) (by simp)
  have h32 : c 9 ≠ c 33 := h (9, 33) (by simp)
  have h33 : c 9 ≠ c 41 := h (9, 41) (by simp)
  have h34 : c 9 ≠ c 52 := h (9, 52) (by simp)
  have h35 : c 10 ≠ c 17 := h (10, 17) (by simp)
  have h36 : c 10 ≠ c 26 := h (10, 26) (by simp)
  have h37 : c 10 ≠ c 50 := h (10, 50) (by simp)
  have h38 : c 10 ≠ c 53 := h (10, 53) (by simp)
  have h39 : c 11 ≠ c 15 := h (11, 15) (by simp)
  have h40 : c 11 ≠ c 16 := h (11, 16) (by simp)
  have h41 : c 11 ≠ c 21 := h (11, 21) (by simp)
  have h42 : c 11 ≠ c 23 := h (11, 23) (by simp)
  have h43 : c 12 ≠ c 14 := h (12, 14) (by simp)
  have h44 : c 12 ≠ c 19 := h (12, 19) (by simp)
  have h45 : c 12 ≠ c 43 := h (12, 43) (by simp)
  have h46 : c 13 ≠ c 15 := h (13, 15) (by simp)
  have h47 : c 13 ≠ c 21 := h (13, 21) (by simp)
  have h48 : c 13 ≠ c 31 := h (13, 31) (by simp)
  have h49 : c 14 ≠ c 42 := h (14, 42) (by simp)
  have h50 : c 14 ≠ c 46 := h (14, 46) (by simp)
  have h51 : c 15 ≠ c 34 := h (15, 34) (by simp)
  have h52 : c 15 ≠ c 52 := h (15, 52) (by simp)
  have h53 : c 16 ≠ c 22 := h (16, 22) (by simp)
  have h54 : c 16 ≠ c 34 := h (16, 34) (by simp)
  have h55 : c 17 ≠ c 18 := h (17, 18) (by simp)
  have h56 : c 17 ≠ c 27 := h (17, 27) (by simp)
  have h57 : c 17 ≠ c 36 := h (17, 36) (by simp)
  have h58 : c 18 ≠ c 20 := h (18, 20) (by simp)
  have h59 : c 18 ≠ c 53 := h (18, 53) (by simp)
  have h60 : c 19 ≠ c 32 := h (19, 32) (by simp)
  have h61 : c 19 ≠ c 38 := h (19, 38) (by simp)
  have h62 : c 19 ≠ c 45 := h (19, 45) (by simp)
  have h63 : c 20 ≠ c 26 := h (20, 26) (by simp)
  have h64 : c 20 ≠ c 40 := h (20, 40) (by simp)
  have h65 : c 20 ≠ c 54 := h (20, 54) (by simp)
  have h66 : c 21 ≠ c 50 := h (21, 50) (by simp)
  have h67 : c 22 ≠ c 55 := h (22, 55) (by simp)
  have h68 : c 22 ≠ c 56 := h (22, 56) (by simp)
  have h69 : c 23 ≠ c 50 := h (23, 50) (by simp)
  have h70 : c 24 ≠ c 39 := h (24, 39) (by simp)
  have h71 : c 24 ≠ c 50 := h (24, 50) (by simp)
  have h72 : c 25 ≠ c 28 := h (25, 28) (by simp)
  have h73 : c 25 ≠ c 51 := h (25, 51) (by simp)
  have h74 : c 25 ≠ c 56 := h (25, 56) (by simp)
  have h75 : c 26 ≠ c 35 := h (26, 35) (by simp)
  have h76 : c 27 ≠ c 35 := h (27, 35) (by simp)
  have h77 : c 27 ≠ c 40 := h (27, 40) (by simp)
  have h78 : c 28 ≠ c 37 := h (28, 37) (by simp)
  have h79 : c 28 ≠ c 47 := h (28, 47) (by simp)
  have h80 : c 29 ≠ c 38 := h (29, 38) (by simp)
  have h81 : c 29 ≠ c 43 := h (29, 43) (by simp)
  have h82 : c 29 ≠ c 45 := h (29, 45) (by simp)
  have h83 : c 29 ≠ c 46 := h (29, 46) (by simp)
  have h84 : c 30 ≠ c 44 := h (30, 44) (by simp)
  have h85 : c 30 ≠ c 51 := h (30, 51) (by simp)
  have h86 : c 30 ≠ c 57 := h (30, 57) (by simp)
  have h87 : c 31 ≠ c 33 := h (31, 33) (by simp)
  have h88 : c 31 ≠ c 50 := h (31, 50) (by simp)
  have h89 : c 32 ≠ c 43 := h (32, 43) (by simp)
  have h90 : c 32 ≠ c 46 := h (32, 46) (by simp)
  have h91 : c 33 ≠ c 47 := h (33, 47) (by simp)
  have h92 : c 34 ≠ c 49 := h (34, 49) (by simp)
  have h93 : c 34 ≠ c 55 := h (34, 55) (by simp)
  have h94 : c 35 ≠ c 36 := h (35, 36) (by simp)
  have h95 : c 35 ≠ c 53 := h (35, 53) (by simp)
  have h96 : c 36 ≠ c 42 := h (36, 42) (by simp)
  have h97 : c 36 ≠ c 54 := h (36, 54) (by simp)
  have h98 : c 37 ≠ c 50 := h (37, 50) (by simp)
  have h99 : c 37 ≠ c 56 := h (37, 56) (by simp)
  have h100 : c 39 ≠ c 41 := h (39, 41) (by simp)
  have h101 : c 39 ≠ c 51 := h (39, 51) (by simp)
  have h102 : c 39 ≠ c 57 := h (39, 57) (by simp)
  have h103 : c 40 ≠ c 42 := h (40, 42) (by simp)
  have h104 : c 40 ≠ c 49 := h (40, 49) (by simp)
  have h105 : c 40 ≠ c 55 := h (40, 55) (by simp)
  have h106 : c 41 ≠ c 47 := h (41, 47) (by simp)
  have h107 : c 42 ≠ c 43 := h (42, 43) (by simp)
  have h108 : c 42 ≠ c 45 := h (42, 45) (by simp)
  have h109 : c 44 ≠ c 50 := h (44, 50) (by simp)
  have h110 : c 47 ≠ c 51 := h (47, 51) (by simp)
  have h111 : c 48 ≠ c 49 := h (48, 49) (by simp)
  have h112 : c 48 ≠ c 50 := h (48, 50) (by simp)
  have h113 : c 49 ≠ c 52 := h (49, 52) (by simp)
  have h114 : c 50 ≠ c 57 := h (50, 57) (by simp)
  have h115 : c 53 ≠ c 54 := h (53, 54) (by simp)
  have e1 : c 40 = c 10 := by
   by_contra g
   obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27825_aux.perm (c 2) (c 7) (c v) := ⟨_, fun v => rfl⟩
   have k0 : d 2 ≠ d 7 := by rw [hd, hd]; exact fun e => h7 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k1 : d 2 ≠ d 8 := by rw [hd, hd]; exact fun e => h8 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k2 : d 2 ≠ d 12 := by rw [hd, hd]; exact fun e => h9 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k3 : d 2 ≠ d 45 := by rw [hd, hd]; exact fun e => h10 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k4 : d 6 ≠ d 26 := by rw [hd, hd]; exact fun e => h21 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k5 : d 6 ≠ d 27 := by rw [hd, hd]; exact fun e => h22 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k6 : d 6 ≠ d 42 := by rw [hd, hd]; exact fun e => h23 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k7 : d 6 ≠ d 54 := by rw [hd, hd]; exact fun e => h24 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k8 : d 7 ≠ d 14 := by rw [hd, hd]; exact fun e => h25 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k9 : d 7 ≠ d 32 := by rw [hd, hd]; exact fun e => h26 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k10 : d 7 ≠ d 38 := by rw [hd, hd]; exact fun e => h27 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k11 : d 8 ≠ d 18 := by rw [hd, hd]; exact fun e => h28 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k12 : d 8 ≠ d 38 := by rw [hd, hd]; exact fun e => h29 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k13 : d 8 ≠ d 46 := by rw [hd, hd]; exact fun e => h30 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k14 : d 10 ≠ d 17 := by rw [hd, hd]; exact fun e => h35 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k15 : d 10 ≠ d 26 := by rw [hd, hd]; exact fun e => h36 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k16 : d 10 ≠ d 53 := by rw [hd, hd]; exact fun e => h38 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k17 : d 12 ≠ d 14 := by rw [hd, hd]; exact fun e => h43 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k18 : d 12 ≠ d 19 := by rw [hd, hd]; exact fun e => h44 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k19 : d 12 ≠ d 43 := by rw [hd, hd]; exact fun e => h45 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k20 : d 14 ≠ d 42 := by rw [hd, hd]; exact fun e => h49 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k21 : d 14 ≠ d 46 := by rw [hd, hd]; exact fun e => h50 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k22 : d 17 ≠ d 18 := by rw [hd, hd]; exact fun e => h55 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k23 : d 17 ≠ d 27 := by rw [hd, hd]; exact fun e => h56 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k24 : d 17 ≠ d 36 := by rw [hd, hd]; exact fun e => h57 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k25 : d 18 ≠ d 20 := by rw [hd, hd]; exact fun e => h58 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k26 : d 18 ≠ d 53 := by rw [hd, hd]; exact fun e => h59 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k27 : d 19 ≠ d 32 := by rw [hd, hd]; exact fun e => h60 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k28 : d 19 ≠ d 38 := by rw [hd, hd]; exact fun e => h61 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k29 : d 19 ≠ d 45 := by rw [hd, hd]; exact fun e => h62 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k30 : d 20 ≠ d 26 := by rw [hd, hd]; exact fun e => h63 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k31 : d 20 ≠ d 40 := by rw [hd, hd]; exact fun e => h64 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k32 : d 20 ≠ d 54 := by rw [hd, hd]; exact fun e => h65 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k33 : d 26 ≠ d 35 := by rw [hd, hd]; exact fun e => h75 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k34 : d 27 ≠ d 35 := by rw [hd, hd]; exact fun e => h76 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k35 : d 27 ≠ d 40 := by rw [hd, hd]; exact fun e => h77 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k36 : d 29 ≠ d 38 := by rw [hd, hd]; exact fun e => h80 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k37 : d 29 ≠ d 43 := by rw [hd, hd]; exact fun e => h81 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k38 : d 29 ≠ d 45 := by rw [hd, hd]; exact fun e => h82 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k39 : d 29 ≠ d 46 := by rw [hd, hd]; exact fun e => h83 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k40 : d 32 ≠ d 43 := by rw [hd, hd]; exact fun e => h89 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k41 : d 32 ≠ d 46 := by rw [hd, hd]; exact fun e => h90 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k42 : d 35 ≠ d 36 := by rw [hd, hd]; exact fun e => h94 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k43 : d 35 ≠ d 53 := by rw [hd, hd]; exact fun e => h95 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k44 : d 36 ≠ d 42 := by rw [hd, hd]; exact fun e => h96 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k45 : d 36 ≠ d 54 := by rw [hd, hd]; exact fun e => h97 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k46 : d 40 ≠ d 42 := by rw [hd, hd]; exact fun e => h103 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k47 : d 42 ≠ d 43 := by rw [hd, hd]; exact fun e => h107 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k48 : d 42 ≠ d 45 := by rw [hd, hd]; exact fun e => h108 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k49 : d 53 ≠ d 54 := by rw [hd, hd]; exact fun e => h115 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have k50 : d 40 ≠ d 10 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h7 e)
   have gd : ∀ v, d v = 0 ∨ d v = 1 ∨ d v = 2 := fun v => f (d v)
   have c2 : d 2 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27825_aux.perm_p _ _
   have c7 : d 7 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27825_aux.perm_q _ _ h7
   rcases gd 8 with c8|c8|c8
   exact X c2 c8 k1
   rcases gd 12 with c12|c12|c12
   exact X c2 c12 k2
   rcases gd 14 with c14|c14|c14
   have c46 := U2 c14 c8 k21.symm k13.symm
   have c32 := U0 c7 c46 k9.symm k41
   have c19 := U2 c32 c12 k27 k18.symm
   have c38 := U0 c7 c19 k10.symm k28.symm
   have c29 := U1 c38 c46 k36 k39
   exact T c2 c29 c19 k3.symm k38.symm k29.symm
   exact X c7 c14 k8
   have c46 := U0 c8 c14 k13.symm k21.symm
   have c32 := U2 c46 c7 k41 k9.symm
   have c19 := U0 c12 c32 k18.symm k27
   have c38 := U2 c19 c7 k28.symm k10.symm
   have c29 := U1 c46 c38 k39 k36
   have c43 := U0 c12 c32 k19.symm k40.symm
   have c42 := U1 c43 c14 k47 k20.symm
   have c45 := U2 c2 c29 k3.symm k38.symm
   rcases gd 6 with c6|c6|c6
   rcases gd 18 with c18|c18|c18
   rcases gd 17 with c17|c17|c17
   exact X c17 c18 k22
   have c27 := U2 c6 c17 k5.symm k23.symm
   have c40 := U0 c42 c27 k46 k35.symm
   have c10 := U2 c40 c17 k50.symm k14
   have c26 := U1 c6 c10 k4.symm k15.symm
   have c20 := U2 c18 c26 k25.symm k30
   have c35 := U0 c26 c27 k33.symm k34.symm
   have c36 := U2 c35 c17 k42.symm k24.symm
   have c53 := U1 c18 c10 k26.symm k16.symm
   exact T c6 c53 c20 k7.symm k49.symm k32.symm
   have c27 := U1 c6 c17 k5.symm k23.symm
   have c36 := U0 c42 c17 k44 k24.symm
   have c35 := U2 c36 c27 k42 k34.symm
   have c26 := U1 c6 c35 k4.symm k33
   have c10 := U0 c26 c17 k15 k14
   have c20 := U2 c18 c26 k25.symm k30
   exact T c10 c27 c20 k50 k35.symm k31.symm
   exact X c8 c18 k11
   rcases gd 17 with c17|c17|c17
   have c36 := U2 c17 c42 k24.symm k44
   have c54 := U1 c6 c36 k7.symm k45.symm
   have c20 := U0 c54 c18 k32 k25.symm
   have c40 := U2 c20 c42 k31.symm k46
   have c10 := U1 c17 c40 k14 k50.symm
   have c26 := U2 c6 c10 k4.symm k15.symm
   have c27 := U1 c6 c40 k5.symm k35
   have c35 := U0 c27 c26 k34.symm k33.symm
   exact T c35 c10 c18 k43.symm k16.symm k26.symm
   have c27 := U2 c6 c17 k5.symm k23.symm
   have c40 := U0 c42 c27 k46 k35.symm
   have c10 := U2 c40 c17 k50.symm k14
   have c20 := U1 c40 c18 k31 k25.symm
   exact T c6 c20 c10 k4.symm k30.symm k15.symm
   exact X c17 c18 k22
   exact X c6 c42 k6
   rcases gd 18 with c18|c18|c18
   rcases gd 17 with c17|c17|c17
   exact X c17 c18 k22
   have c27 := U0 c17 c6 k23.symm k5.symm
   have c40 := U2 c27 c42 k35.symm k46
   have c10 := U0 c17 c40 k14 k50.symm
   have c20 := U1 c18 c40 k25.symm k31
   exact T c10 c20 c6 k15.symm k30.symm k4.symm
   have c36 := U0 c42 c17 k44 k24.symm
   have c54 := U1 c36 c6 k45.symm k7.symm
   have c20 := U2 c18 c54 k25.symm k32
   have c40 := U0 c42 c20 k46 k31.symm
   have c10 := U1 c40 c17 k50.symm k14
   have c26 := U0 c10 c6 k15.symm k4.symm
   have c27 := U1 c40 c6 k35 k5.symm
   have c35 := U2 c26 c27 k33.symm k34.symm
   exact T c18 c10 c35 k26.symm k16.symm k43.symm
   exact X c8 c18 k11
   rcases gd 17 with c17|c17|c17
   have c27 := U1 c17 c6 k23.symm k5.symm
   have c36 := U2 c17 c42 k24.symm k44
   have c35 := U0 c27 c36 k34.symm k42
   have c26 := U1 c35 c6 k33 k4.symm
   have c10 := U2 c17 c26 k14 k15
   have c20 := U0 c26 c18 k30 k25.symm
   exact T c20 c27 c10 k31.symm k35.symm k50
   have c27 := U0 c17 c6 k23.symm k5.symm
   have c40 := U2 c27 c42 k35.symm k46
   have c10 := U0 c17 c40 k14 k50.symm
   have c26 := U1 c10 c6 k15.symm k4.symm
   have c20 := U0 c26 c18 k30 k25.symm
   have c35 := U2 c27 c26 k34.symm k33.symm
   have c36 := U0 c17 c35 k24.symm k42.symm
   have c53 := U1 c10 c18 k16.symm k26.symm
   exact T c20 c53 c6 k32.symm k49.symm k7.symm
   exact X c17 c18 k22
   have c14 := U0 c7 c12 k8.symm k17.symm
   have c46 := U2 c14 c8 k21.symm k13.symm
   have c32 := U0 c7 c46 k9.symm k41
   have c19 := U1 c32 c12 k27 k18.symm
   have c43 := U1 c32 c12 k40.symm k19.symm
   have c42 := U2 c14 c43 k20.symm k47
   exact T c2 c19 c42 k3.symm k29.symm k48.symm
   have c38 := U0 c7 c8 k10.symm k12.symm
   rcases gd 12 with c12|c12|c12
   exact X c2 c12 k2
   have c19 := U2 c38 c12 k28 k18.symm
   have c32 := U0 c7 c19 k9.symm k27.symm
   have c43 := U2 c32 c12 k40.symm k19.symm
   have c29 := U1 c38 c43 k36 k37
   exact T c2 c29 c19 k3.symm k38.symm k29.symm
   have c14 := U0 c7 c12 k8.symm k17.symm
   have c19 := U1 c38 c12 k28 k18.symm
   have c45 := U2 c2 c19 k3.symm k29.symm
   have c42 := U1 c14 c45 k20.symm k48
   have c29 := U1 c38 c45 k36 k38
   exact T c14 c29 c8 k21.symm k39.symm k13.symm
  have e2 : c 40 = c 50 := by
   by_contra g
   obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27825_aux.perm (c 0) (c 3) (c v) := ⟨_, fun v => rfl⟩
   have k0 : d 0 ≠ d 3 := by rw [hd, hd]; exact fun e => h0 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k1 : d 0 ≠ d 16 := by rw [hd, hd]; exact fun e => h1 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k2 : d 0 ≠ d 23 := by rw [hd, hd]; exact fun e => h2 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k3 : d 0 ≠ d 44 := by rw [hd, hd]; exact fun e => h3 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k4 : d 1 ≠ d 50 := by rw [hd, hd]; exact fun e => h4 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k5 : d 1 ≠ d 55 := by rw [hd, hd]; exact fun e => h5 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k6 : d 1 ≠ d 56 := by rw [hd, hd]; exact fun e => h6 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k7 : d 3 ≠ d 22 := by rw [hd, hd]; exact fun e => h11 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k8 : d 3 ≠ d 25 := by rw [hd, hd]; exact fun e => h12 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k9 : d 3 ≠ d 30 := by rw [hd, hd]; exact fun e => h13 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k10 : d 4 ≠ d 28 := by rw [hd, hd]; exact fun e => h14 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k11 : d 4 ≠ d 33 := by rw [hd, hd]; exact fun e => h15 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k12 : d 4 ≠ d 50 := by rw [hd, hd]; exact fun e => h16 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k13 : d 5 ≠ d 24 := by rw [hd, hd]; exact fun e => h17 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k14 : d 5 ≠ d 41 := by rw [hd, hd]; exact fun e => h18 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k15 : d 5 ≠ d 48 := by rw [hd, hd]; exact fun e => h19 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k16 : d 5 ≠ d 52 := by rw [hd, hd]; exact fun e => h20 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k17 : d 9 ≠ d 13 := by rw [hd, hd]; exact fun e => h31 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k18 : d 9 ≠ d 33 := by rw [hd, hd]; exact fun e => h32 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k19 : d 9 ≠ d 41 := by rw [hd, hd]; exact fun e => h33 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k20 : d 9 ≠ d 52 := by rw [hd, hd]; exact fun e => h34 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k21 : d 11 ≠ d 15 := by rw [hd, hd]; exact fun e => h39 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k22 : d 11 ≠ d 16 := by rw [hd, hd]; exact fun e => h40 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k23 : d 11 ≠ d 21 := by rw [hd, hd]; exact fun e => h41 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k24 : d 11 ≠ d 23 := by rw [hd, hd]; exact fun e => h42 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k25 : d 13 ≠ d 15 := by rw [hd, hd]; exact fun e => h46 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k26 : d 13 ≠ d 21 := by rw [hd, hd]; exact fun e => h47 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k27 : d 13 ≠ d 31 := by rw [hd, hd]; exact fun e => h48 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k28 : d 15 ≠ d 34 := by rw [hd, hd]; exact fun e => h51 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k29 : d 15 ≠ d 52 := by rw [hd, hd]; exact fun e => h52 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k30 : d 16 ≠ d 22 := by rw [hd, hd]; exact fun e => h53 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k31 : d 16 ≠ d 34 := by rw [hd, hd]; exact fun e => h54 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k32 : d 21 ≠ d 50 := by rw [hd, hd]; exact fun e => h66 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k33 : d 22 ≠ d 55 := by rw [hd, hd]; exact fun e => h67 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k34 : d 22 ≠ d 56 := by rw [hd, hd]; exact fun e => h68 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k35 : d 23 ≠ d 50 := by rw [hd, hd]; exact fun e => h69 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k36 : d 24 ≠ d 39 := by rw [hd, hd]; exact fun e => h70 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k37 : d 24 ≠ d 50 := by rw [hd, hd]; exact fun e => h71 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k38 : d 25 ≠ d 28 := by rw [hd, hd]; exact fun e => h72 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k39 : d 25 ≠ d 51 := by rw [hd, hd]; exact fun e => h73 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k40 : d 25 ≠ d 56 := by rw [hd, hd]; exact fun e => h74 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k41 : d 28 ≠ d 37 := by rw [hd, hd]; exact fun e => h78 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k42 : d 28 ≠ d 47 := by rw [hd, hd]; exact fun e => h79 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k43 : d 30 ≠ d 44 := by rw [hd, hd]; exact fun e => h84 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k44 : d 30 ≠ d 51 := by rw [hd, hd]; exact fun e => h85 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k45 : d 30 ≠ d 57 := by rw [hd, hd]; exact fun e => h86 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k46 : d 31 ≠ d 33 := by rw [hd, hd]; exact fun e => h87 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k47 : d 31 ≠ d 50 := by rw [hd, hd]; exact fun e => h88 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k48 : d 33 ≠ d 47 := by rw [hd, hd]; exact fun e => h91 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k49 : d 34 ≠ d 49 := by rw [hd, hd]; exact fun e => h92 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k50 : d 34 ≠ d 55 := by rw [hd, hd]; exact fun e => h93 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k51 : d 37 ≠ d 50 := by rw [hd, hd]; exact fun e => h98 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k52 : d 37 ≠ d 56 := by rw [hd, hd]; exact fun e => h99 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k53 : d 39 ≠ d 41 := by rw [hd, hd]; exact fun e => h100 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k54 : d 39 ≠ d 51 := by rw [hd, hd]; exact fun e => h101 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k55 : d 39 ≠ d 57 := by rw [hd, hd]; exact fun e => h102 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k56 : d 40 ≠ d 49 := by rw [hd, hd]; exact fun e => h104 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k57 : d 40 ≠ d 55 := by rw [hd, hd]; exact fun e => h105 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k58 : d 41 ≠ d 47 := by rw [hd, hd]; exact fun e => h106 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k59 : d 44 ≠ d 50 := by rw [hd, hd]; exact fun e => h109 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k60 : d 47 ≠ d 51 := by rw [hd, hd]; exact fun e => h110 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k61 : d 48 ≠ d 49 := by rw [hd, hd]; exact fun e => h111 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k62 : d 48 ≠ d 50 := by rw [hd, hd]; exact fun e => h112 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k63 : d 49 ≠ d 52 := by rw [hd, hd]; exact fun e => h113 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k64 : d 50 ≠ d 57 := by rw [hd, hd]; exact fun e => h114 (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have k65 : d 40 ≠ d 50 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27825_aux.perm_inj _ _ _ _ h0 e)
   have gd : ∀ v, d v = 0 ∨ d v = 1 ∨ d v = 2 := fun v => f (d v)
   have c0 : d 0 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27825_aux.perm_p _ _
   have c3 : d 3 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27825_aux.perm_q _ _ h0
   rcases gd 16 with c16|c16|c16
   exact X c0 c16 k1
   rcases gd 11 with c11|c11|c11
   rcases gd 15 with c15|c15|c15
   exact X c11 c15 k21
   rcases gd 13 with c13|c13|c13
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c37 := U0 c28 c50 k41.symm k51
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U0 c57 c41 k55 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c37 := U0 c28 c50 k41.symm k51
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c4 := U1 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c4 c50 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c9 c33 k18
   have c31 := U1 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c31 := U1 c13 c33 k27.symm k46
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c39 c30 k55.symm k45.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c5 := U1 c52 c41 k16 k14
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c1 := U0 c56 c50 k6 k4
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c37 := U0 c28 c50 k41.symm k51
   have c44 := U1 c0 c50 k3.symm k59
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c1 c34 k5.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U2 c41 c57 k53 k55
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c37 := U0 c28 c50 k41.symm k51
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c1 c34 k5.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c1 := U2 c50 c56 k4 k6
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c37 := U0 c28 c50 k41.symm k51
   have c40 := U0 c55 c50 k57 k65
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U0 c57 c41 k55 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c37 := U0 c28 c50 k41.symm k51
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   have c37 := U0 c56 c28 k52 k41.symm
   rcases gd 50 with c50|c50|c50
   exact X c37 c50 k51
   have c4 := U0 c50 c28 k12 k10
   have c33 := U2 c4 c9 k11.symm k18.symm
   exact T c13 c50 c33 k27.symm k47 k46
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c40 := U0 c55 c50 k57 k65
   have c44 := U1 c0 c50 k3.symm k59
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c57 := U1 c30 c39 k45.symm k55.symm
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c50 c57 k64
   have c4 := U1 c28 c50 k10 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   have c52 := U2 c49 c9 k63.symm k20.symm
   have c5 := U1 c41 c52 k14 k16
   exact T c49 c5 c50 k61 k15.symm k62
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c55 := U1 c34 c22 k50.symm k33.symm
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c4 := U1 c28 c50 k10 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   have c52 := U2 c49 c9 k63.symm k20.symm
   have c48 := U1 c49 c50 k61 k62
   have c5 := U0 c48 c52 k15 k16
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c5 c39 c50 k13.symm k36 k37
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U2 c41 c57 k53 k55
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c25 c28 k38
   have c52 := U0 c15 c9 k29.symm k20.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   have c41 := U0 c5 c9 k14.symm k19.symm
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   rcases gd 50 with c50|c50|c50
   exact X c24 c50 k37
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c33 := U0 c47 c9 k48 k18.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U0 c4 c57 k12.symm k64
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   have c47 := U2 c41 c28 k58.symm k42.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U2 c24 c57 k37.symm k64
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   rcases gd 50 with c50|c50|c50
   exact X c24 c50 k37
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c33 := U0 c47 c9 k48 k18.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c37 := U0 c56 c28 k52 k41.symm
   have c50 := U2 c37 c4 k51.symm k12.symm
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   have c47 := U2 c28 c51 k42.symm k60
   have c24 := U0 c5 c39 k13.symm k36
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U2 c24 c57 k37.symm k64
   have c4 := U1 c28 c50 k10 k12
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c55 c49 c50 k57 k56 k65
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c4 := U1 c28 c50 k10 k12
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c55 c49 c50 k57 k56 k65
   have c47 := U2 c41 c28 k58.symm k42.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U2 c24 c57 k37.symm k64
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c44 := U2 c0 c50 k3.symm k59
   have c48 := U0 c50 c5 k62 k15.symm
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c24 := U0 c39 c5 k36 k13.symm
   have c50 := U2 c24 c4 k37.symm k12.symm
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c5 k58 k14.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c41 k36.symm k53
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U1 c47 c9 k48 k18.symm
   have c41 := U1 c47 c5 k58 k14.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   exact T c0 c50 c30 k3.symm k59 k43.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c44 := U2 c0 c50 k3.symm k59
   have c48 := U0 c50 c5 k62 k15.symm
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   have c37 := U0 c56 c28 k52 k41.symm
   rcases gd 50 with c50|c50|c50
   exact X c37 c50 k51
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c5 k58 k14.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c41 k36.symm k53
   have c51 := U1 c25 c39 k39.symm k54.symm
   have c31 := U2 c13 c33 k27.symm k46
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c33 := U0 c31 c9 k46.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c55 := U1 c34 c22 k50.symm k33.symm
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c5 k53.symm k14.symm
   have c24 := U1 c39 c5 k36 k13.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c24 c50 k37
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c39 c51 k54
   have c57 := U1 c30 c39 k45.symm k55.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c50 c57 k64
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c15 c34 k28
   have c49 := U1 c52 c34 k63 k49.symm
   have c48 := U0 c49 c5 k61 k15.symm
   rcases gd 50 with c50|c50|c50
   exact X c48 c50 k62
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   have c4 := U1 c28 c50 k10 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   exact T c55 c49 c50 k57 k56 k65
   have c4 := U2 c28 c33 k10 k11
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c4 := U1 c28 c50 k10 k12
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c55 c49 c50 k57 k56 k65
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   exact X c13 c15 k25
   have c21 := U1 c11 c13 k23.symm k26.symm
   rcases gd 50 with c50|c50|c50
   have c31 := U1 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U2 c9 c31 k18.symm k46.symm
   have c52 := U2 c9 c15 k20.symm k29.symm
   have c4 := U1 c50 c33 k12 k11
   rcases gd 5 with c5|c5|c5
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c49 := U1 c34 c52 k49.symm k63
   exact T c50 c49 c55 k65 k56 k57
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c56 := U1 c25 c22 k40.symm k34.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c48 := U2 c50 c5 k62 k15.symm
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c49 := U1 c34 c48 k49.symm k61.symm
   exact T c50 c49 c55 k65 k56 k57
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c24 k54 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c56 := U1 c25 c22 k40.symm k34.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c24 k54 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c5 c52 k16
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U2 c50 c56 k4 k6
   have c37 := U2 c50 c56 k51 k52
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c55 := U1 c34 c22 k50.symm k33.symm
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c25 c28 k38
   exact X c9 c13 k17
   exact X c21 c50 k32
   have c23 := U1 c0 c50 k2.symm k35
   have c44 := U1 c0 c50 k3.symm k59
   rcases gd 9 with c9|c9|c9
   have c52 := U2 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   have c24 := U1 c5 c50 k13.symm k37
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c40 := U1 c49 c50 k56 k65
   have c55 := U0 c40 c34 k57.symm k50.symm
   have c22 := U2 c55 c3 k33 k7.symm
   have c1 := U1 c55 c50 k5 k4
   have c56 := U0 c1 c22 k6.symm k34.symm
   have c25 := U2 c56 c3 k40 k8.symm
   have c37 := U1 c56 c50 k52 k51
   have c28 := U0 c37 c25 k41 k38.symm
   have c4 := U1 c28 c50 k10 k12
   have c33 := U2 c9 c4 k18.symm k11.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c39 := U0 c24 c41 k36.symm k53
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c48 := U0 c5 c50 k15.symm k62
   have c49 := U1 c48 c52 k61.symm k63
   have c40 := U0 c49 c50 k56 k65
   have c57 := U0 c39 c50 k55.symm k64.symm
   have c30 := U2 c57 c3 k45 k9.symm
   have c51 := U0 c39 c30 k54.symm k44.symm
   have c25 := U2 c51 c3 k39 k8.symm
   have c47 := U1 c51 c41 k60 k58.symm
   have c28 := U0 c47 c25 k42 k38.symm
   have c33 := U2 c9 c47 k18.symm k48
   have c4 := U1 c28 c33 k10 k11
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c25 k52.symm k40.symm
   have c22 := U2 c56 c3 k34 k7.symm
   have c55 := U1 c40 c22 k57.symm k33.symm
   exact T c56 c55 c50 k6 k5 k4
   exact X c5 c52 k16
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c37 := U0 c28 c50 k41.symm k51
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c24 := U1 c5 c50 k13.symm k37
   have c39 := U0 c24 c41 k36.symm k53
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c33 c13 k46 k27.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U0 c56 c50 k6 k4
   have c37 := U0 c56 c50 k52 k51
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c1 c34 k5.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c37 := U0 c56 c50 k52 k51
   have c40 := U0 c55 c50 k57 k65
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c4 := U1 c28 c50 k10 k12
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   have c52 := U2 c49 c9 k63.symm k20.symm
   have c48 := U1 c49 c50 k61 k62
   have c5 := U0 c48 c52 k15 k16
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c5 c39 c50 k13.symm k36 k37
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c25 c28 k38
   exact X c9 c13 k17
   have c34 := U0 c16 c15 k31.symm k28.symm
   rcases gd 13 with c13|c13|c13
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   have c52 := U0 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c4 := U1 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c4 c50 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c51 k36.symm k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c9 c33 k18
   have c31 := U1 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c44 := U1 c0 c50 k3.symm k59
   have c48 := U0 c5 c50 k15.symm k62
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U2 c39 c5 k36 k13.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U0 c31 c24 k47.symm k37.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c5 k62 k15.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c24 := U2 c39 c5 k36 k13.symm
   have c50 := U1 c4 c24 k12.symm k37.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   exact X c25 c28 k38
   exact X c3 c22 k7
   have c55 := U1 c34 c22 k50.symm k33.symm
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c1 := U0 c55 c50 k5 k4
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   have c37 := U0 c56 c28 k52 k41.symm
   rcases gd 50 with c50|c50|c50
   exact X c37 c50 k51
   have c4 := U0 c50 c28 k12 k10
   have c33 := U2 c4 c9 k11.symm k18.symm
   exact T c13 c50 c33 k27.symm k47 k46
   have c1 := U0 c55 c50 k5 k4
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c31 := U1 c13 c50 k27.symm k47
   have c40 := U0 c55 c50 k57 k65
   have c44 := U1 c0 c50 k3.symm k59
   have c48 := U0 c5 c50 k15.symm k62
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c39 := U2 c24 c51 k36.symm k54
   have c41 := U0 c5 c39 k14.symm k53.symm
   exact T c41 c51 c28 k58.symm k60 k42.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U2 c24 c57 k37.symm k64
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U2 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c5 k62 k15.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c24 := U2 c39 c5 k36 k13.symm
   have c50 := U1 c4 c24 k12.symm k37.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   exact X c25 c28 k38
   have c41 := U0 c9 c5 k19.symm k14.symm
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U0 c39 c5 k36 k13.symm
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U1 c24 c57 k37.symm k64
   have c4 := U0 c50 c28 k12 k10
   have c33 := U2 c4 c9 k11.symm k18.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   exact X c25 c28 k38
   exact X c3 c22 k7
   have c55 := U1 c34 c22 k50.symm k33.symm
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U0 c39 c5 k36 k13.symm
   have c37 := U0 c56 c28 k52 k41.symm
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U1 c24 c57 k37.symm k64
   have c4 := U0 c50 c28 k12 k10
   have c33 := U2 c4 c9 k11.symm k18.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c57 := U1 c30 c39 k45.symm k55.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c50 c57 k64
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   exact X c25 c28 k38
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U0 c4 c57 k12.symm k64
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c37 := U0 c50 c28 k51 k41.symm
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U1 c47 c9 k48 k18.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   exact T c0 c50 c30 k3.symm k59 k43.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   exact X c3 c22 k7
   have c55 := U1 c34 c22 k50.symm k33.symm
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   have c37 := U0 c56 c28 k52 k41.symm
   rcases gd 50 with c50|c50|c50
   exact X c37 c50 k51
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c33 k27.symm k46
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c1 := U0 c55 c50 k5 k4
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c33 := U0 c31 c9 k46.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   rcases gd 33 with c33|c33|c33
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   rcases gd 5 with c5|c5|c5
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   have c40 := U0 c55 c49 k57 k56
   have c48 := U1 c5 c49 k15.symm k61
   have c50 := U2 c40 c48 k65.symm k62.symm
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c5 c41 k14
   have c24 := U1 c39 c5 k36 k13.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c24 c50 k37
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c39 c51 k54
   have c57 := U1 c30 c39 k45.symm k55.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c24 := U1 c50 c39 k37 k36
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c5 := U2 c52 c24 k16 k13
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c50 c57 k64
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   have c4 := U2 c28 c33 k10 k11
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c37 := U2 c28 c50 k41.symm k51
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c4 c50 k12
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   exact T c28 c56 c50 k41.symm k52 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c55 k4 k5
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c55 c50 k5 k4
   have c56 := U1 c1 c22 k6.symm k34.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   have c21 := U2 c11 c13 k23.symm k26.symm
   rcases gd 50 with c50|c50|c50
   have c31 := U2 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U1 c9 c31 k18.symm k46.symm
   have c52 := U1 c9 c15 k20.symm k29.symm
   have c49 := U2 c34 c52 k49.symm k63
   have c4 := U2 c50 c33 k12 k11
   have c40 := U1 c50 c49 k65 k56
   have c55 := U2 c34 c40 k50.symm k57.symm
   have c22 := U0 c3 c55 k7.symm k33
   have c1 := U1 c50 c55 k4 k5
   have c56 := U2 c22 c1 k34.symm k6.symm
   have c25 := U0 c3 c56 k8.symm k40
   have c28 := U1 c25 c4 k38.symm k10.symm
   exact T c50 c28 c56 k51 k41.symm k52
   exact X c9 c13 k17
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   have c55 := U1 c34 c22 k50.symm k33.symm
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c57 := U2 c50 c39 k64.symm k55.symm
   have c30 := U0 c3 c57 k9.symm k45
   have c51 := U2 c30 c39 k44.symm k54.symm
   have c25 := U0 c3 c51 k8.symm k39
   have c47 := U1 c41 c51 k58.symm k60
   have c28 := U2 c25 c47 k38.symm k42
   have c33 := U0 c47 c9 k48 k18.symm
   have c56 := U1 c25 c1 k40.symm k6.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 9 with c9|c9|c9
   have c52 := U1 c9 c15 k20.symm k29.symm
   have c49 := U2 c34 c52 k49.symm k63
   have c40 := U0 c50 c49 k65 k56
   have c48 := U0 c50 c49 k62 k61
   have c5 := U2 c48 c52 k15 k16
   have c41 := U1 c9 c5 k19.symm k14.symm
   have c39 := U0 c41 c57 k53 k55
   exact T c39 c50 c5 k36 k37 k13.symm
   exact X c9 c13 k17
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c4 := U2 c33 c28 k11 k10
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   exact X c9 c33 k18
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c3 c22 k7
   have c55 := U1 c34 c22 k50.symm k33.symm
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c4 := U2 c33 c28 k11 k10
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   exact X c9 c33 k18
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   exact X c21 c50 k32
   exact X c13 c15 k25
   exact X c11 c16 k22
   have c23 := U1 c0 c11 k2.symm k24.symm
   rcases gd 50 with c50|c50|c50
   have c21 := U1 c50 c11 k32 k23.symm
   rcases gd 13 with c13|c13|c13
   have c15 := U1 c13 c11 k25.symm k21.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U2 c50 c56 k4 k6
   have c37 := U2 c50 c56 k51 k52
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c55 := U1 c34 c22 k50.symm k33.symm
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c25 c28 k38
   have c52 := U0 c15 c9 k29.symm k20.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c48 := U2 c50 c5 k62 k15.symm
   have c49 := U1 c52 c48 k63 k61.symm
   have c40 := U2 c50 c49 k65 k56
   have c57 := U2 c50 c39 k64.symm k55.symm
   have c30 := U0 c3 c57 k9.symm k45
   have c51 := U2 c30 c39 k44.symm k54.symm
   have c25 := U0 c3 c51 k8.symm k39
   have c47 := U1 c41 c51 k58.symm k60
   have c28 := U2 c25 c47 k38.symm k42
   have c33 := U0 c47 c9 k48 k18.symm
   have c4 := U1 c33 c28 k11 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c25 c37 k40.symm k52.symm
   have c22 := U0 c3 c56 k7.symm k34
   have c55 := U1 c22 c40 k33.symm k57.symm
   exact T c50 c55 c56 k4 k5 k6
   have c24 := U1 c50 c5 k37 k13.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c40 := U1 c50 c49 k65 k56
   have c55 := U2 c34 c40 k50.symm k57.symm
   have c22 := U0 c3 c55 k7.symm k33
   have c1 := U1 c50 c55 k4 k5
   have c56 := U2 c22 c1 k34.symm k6.symm
   have c25 := U0 c3 c56 k8.symm k40
   have c37 := U1 c50 c56 k51 k52
   have c28 := U2 c25 c37 k38.symm k41
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c39 := U2 c41 c24 k53 k36.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c13 c21 k26
   have c31 := U1 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U2 c9 c31 k18.symm k46.symm
   have c4 := U1 c50 c33 k12 k11
   rcases gd 15 with c15|c15|c15
   have c34 := U2 c15 c16 k28.symm k31.symm
   rcases gd 22 with c22|c22|c22
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U2 c50 c55 k4 k5
   have c56 := U1 c22 c1 k34.symm k6.symm
   have c37 := U2 c50 c56 k51 k52
   have c28 := U0 c4 c37 k10.symm k41
   have c25 := U2 c28 c3 k38 k8.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c9 c47 k19.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c56 := U1 c25 c22 k40.symm k34.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c9 c47 k19.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U2 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c49 := U1 c34 c52 k49.symm k63
   exact T c50 c49 c55 k65 k56 k57
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c56 := U1 c25 c22 k40.symm k34.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c48 := U2 c50 c5 k62 k15.symm
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c49 := U1 c34 c48 k49.symm k61.symm
   exact T c50 c49 c55 k65 k56 k57
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c24 k54 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c56 := U1 c25 c22 k40.symm k34.symm
   exact T c50 c56 c28 k51 k52 k41.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c24 k54 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c5 c52 k16
   exact X c11 c15 k21
   rcases gd 15 with c15|c15|c15
   have c34 := U2 c15 c16 k28.symm k31.symm
   have c52 := U2 c15 c9 k29.symm k20.symm
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   rcases gd 22 with c22|c22|c22
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U2 c50 c55 k4 k5
   have c56 := U1 c22 c1 k34.symm k6.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c37 k38.symm k41
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c33 := U2 c47 c9 k48 k18.symm
   exact T c50 c28 c33 k12 k10 k11
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c33 := U2 c47 c9 k48 k18.symm
   exact T c50 c28 c33 k12 k10 k11
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U2 c50 c56 k4 k6
   have c37 := U2 c50 c56 k51 k52
   have c28 := U1 c25 c37 k38.symm k41
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c33 := U2 c47 c9 k48 k18.symm
   exact T c50 c28 c33 k12 k10 k11
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c33 := U2 c47 c9 k48 k18.symm
   exact T c50 c28 c33 k12 k10 k11
   exact X c25 c28 k38
   have c24 := U2 c50 c5 k37 k13.symm
   have c48 := U2 c50 c5 k62 k15.symm
   rcases gd 22 with c22|c22|c22
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U2 c50 c55 k4 k5
   have c56 := U1 c22 c1 k34.symm k6.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U2 c50 c56 k4 k6
   have c37 := U2 c50 c56 k51 k52
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c25 c28 k38
   exact X c5 c52 k16
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c34 := U0 c15 c55 k28.symm k50
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c40 k63 k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c25 c28 k38
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U2 c50 c56 k4 k6
   have c37 := U2 c50 c56 k51 k52
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c1 k50.symm k5.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c33 := U0 c9 c47 k18.symm k48
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   rcases gd 33 with c33|c33|c33
   rcases gd 34 with c34|c34|c34
   have c55 := U1 c34 c22 k50.symm k33.symm
   have c1 := U2 c50 c55 k4 k5
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c39 := U0 c57 c41 k55 k53
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   exact X c15 c34 k28
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c39 := U2 c51 c57 k54 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c4 := U1 c28 c33 k10 k11
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c41 k14
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c34 := U0 c15 c49 k28.symm k49
   have c55 := U1 c34 c22 k50.symm k33.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c25 c28 k38
   exact X c11 c15 k21
   exact X c9 c13 k17
   exact X c23 c50 k35
   have c44 := U1 c0 c50 k3.symm k59
   rcases gd 15 with c15|c15|c15
   have c34 := U2 c15 c16 k28.symm k31.symm
   rcases gd 13 with c13|c13|c13
   exact X c13 c15 k25
   have c21 := U0 c13 c11 k26.symm k23.symm
   have c31 := U0 c13 c50 k27.symm k47
   rcases gd 9 with c9|c9|c9
   rcases gd 22 with c22|c22|c22
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c57 := U0 c39 c50 k55.symm k64.symm
   have c30 := U2 c57 c3 k45 k9.symm
   have c51 := U0 c39 c30 k54.symm k44.symm
   have c25 := U2 c51 c3 k39 k8.symm
   have c47 := U1 c51 c41 k60 k58.symm
   have c28 := U0 c47 c25 k42 k38.symm
   have c33 := U2 c9 c47 k18.symm k48
   have c56 := U1 c1 c25 k6.symm k40.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c37 := U0 c56 c50 k52 k51
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c4 := U1 c28 c50 k10 k12
   have c33 := U2 c9 c4 k18.symm k11.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c9 c47 k19.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   have c24 := U0 c39 c50 k36 k37
   have c5 := U1 c24 c41 k13 k14
   have c52 := U2 c9 c5 k20.symm k16.symm
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   exact T c49 c5 c50 k61 k15.symm k62
   have c4 := U0 c28 c50 k10 k12
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   exact X c25 c28 k38
   exact X c9 c13 k17
   have c33 := U1 c31 c9 k46.symm k18.symm
   have c52 := U1 c15 c9 k29.symm k20.symm
   have c49 := U0 c52 c34 k63 k49.symm
   have c4 := U0 c33 c50 k11 k12
   have c40 := U1 c49 c50 k56 k65
   have c55 := U0 c40 c34 k57.symm k50.symm
   have c22 := U2 c55 c3 k33 k7.symm
   have c1 := U1 c55 c50 k5 k4
   have c56 := U0 c1 c22 k6.symm k34.symm
   have c25 := U2 c56 c3 k40 k8.symm
   have c28 := U1 c4 c25 k10.symm k38.symm
   exact T c56 c28 c50 k52 k41.symm k51
   rcases gd 9 with c9|c9|c9
   rcases gd 22 with c22|c22|c22
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c57 := U0 c39 c50 k55.symm k64.symm
   have c30 := U2 c57 c3 k45 k9.symm
   have c51 := U0 c39 c30 k54.symm k44.symm
   have c25 := U2 c51 c3 k39 k8.symm
   have c47 := U1 c51 c41 k60 k58.symm
   have c28 := U0 c47 c25 k42 k38.symm
   have c33 := U2 c9 c47 k18.symm k48
   have c56 := U1 c1 c25 k6.symm k40.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c37 := U0 c56 c50 k52 k51
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c4 := U1 c28 c50 k10 k12
   have c33 := U2 c9 c4 k18.symm k11.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c9 c47 k19.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   have c24 := U0 c39 c50 k36 k37
   have c5 := U1 c24 c41 k13 k14
   have c52 := U2 c9 c5 k20.symm k16.symm
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   exact T c49 c5 c50 k61 k15.symm k62
   have c4 := U0 c28 c50 k10 k12
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c52 := U2 c9 c49 k20.symm k63.symm
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   exact X c25 c28 k38
   have c52 := U2 c15 c9 k29.symm k20.symm
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c24 := U1 c5 c50 k13.symm k37
   have c39 := U0 c24 c41 k36.symm k53
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c34 k61.symm k49.symm
   have c40 := U1 c49 c50 k56 k65
   have c55 := U0 c40 c34 k57.symm k50.symm
   have c22 := U2 c55 c3 k33 k7.symm
   have c1 := U1 c55 c50 k5 k4
   have c56 := U0 c1 c22 k6.symm k34.symm
   have c25 := U2 c56 c3 k40 k8.symm
   have c51 := U1 c39 c25 k54.symm k39.symm
   have c47 := U0 c51 c41 k60 k58.symm
   have c28 := U1 c47 c25 k42 k38.symm
   exact T c56 c28 c50 k52 k41.symm k51
   have c24 := U0 c5 c50 k13.symm k37
   have c48 := U0 c5 c50 k15.symm k62
   have c49 := U1 c48 c34 k61.symm k49.symm
   have c40 := U0 c49 c50 k56 k65
   have c55 := U1 c40 c34 k57.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c39 := U2 c24 c51 k36.symm k54
   have c41 := U0 c5 c39 k14.symm k53.symm
   exact T c41 c51 c28 k58.symm k60 k42.symm
   exact X c3 c25 k8
   have c56 := U1 c1 c25 k6.symm k40.symm
   have c37 := U0 c56 c50 k52 k51
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U1 c24 c41 k36.symm k53
   exact T c47 c39 c25 k60.symm k54.symm k39.symm
   exact X c3 c22 k7
   have c56 := U1 c1 c22 k6.symm k34.symm
   have c37 := U0 c56 c50 k52 k51
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c39 := U2 c24 c51 k36.symm k54
   have c41 := U0 c5 c39 k14.symm k53.symm
   exact T c41 c51 c28 k58.symm k60 k42.symm
   exact X c3 c25 k8
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U1 c24 c41 k36.symm k53
   exact T c47 c39 c25 k60.symm k54.symm k39.symm
   exact X c5 c52 k16
   exact X c9 c13 k17
   rcases gd 13 with c13|c13|c13
   have c21 := U1 c13 c11 k26.symm k23.symm
   have c31 := U1 c13 c50 k27.symm k47
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c37 := U0 c28 c50 k41.symm k51
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c24 := U1 c5 c50 k13.symm k37
   have c39 := U0 c24 c41 k36.symm k53
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U0 c56 c50 k6 k4
   have c37 := U0 c56 c50 k52 k51
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c1 c34 k5.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c37 := U0 c56 c50 k52 k51
   have c40 := U0 c55 c50 k57 k65
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c4 := U1 c28 c50 k10 k12
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   have c52 := U2 c49 c9 k63.symm k20.symm
   have c48 := U1 c49 c50 k61 k62
   have c5 := U0 c48 c52 k15 k16
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c5 c39 c50 k13.symm k36 k37
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c25 c28 k38
   have c33 := U0 c31 c9 k46.symm k18.symm
   have c52 := U0 c15 c9 k29.symm k20.symm
   have c4 := U1 c33 c50 k11 k12
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c48 := U0 c5 c50 k15.symm k62
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c24 c51 k36.symm k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c24 c51 k36.symm k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c49 := U1 c48 c34 k61.symm k49.symm
   exact T c55 c49 c50 k57 k56 k65
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   exact T c28 c56 c50 k41.symm k52 k51
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c28 := U2 c25 c4 k38.symm k10.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c25 k8
   have c28 := U0 c4 c25 k10.symm k38.symm
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c49 := U1 c52 c34 k63 k49.symm
   exact T c55 c49 c50 k57 k56 k65
   exact X c13 c15 k25
   rcases gd 9 with c9|c9|c9
   have c52 := U2 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   have c24 := U1 c5 c50 k13.symm k37
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c40 := U1 c49 c50 k56 k65
   have c55 := U0 c40 c34 k57.symm k50.symm
   have c22 := U2 c55 c3 k33 k7.symm
   have c1 := U1 c55 c50 k5 k4
   have c56 := U0 c1 c22 k6.symm k34.symm
   have c25 := U2 c56 c3 k40 k8.symm
   have c37 := U1 c56 c50 k52 k51
   have c28 := U0 c37 c25 k41 k38.symm
   have c4 := U1 c28 c50 k10 k12
   have c33 := U2 c9 c4 k18.symm k11.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c5 c47 k14.symm k58
   have c39 := U0 c24 c41 k36.symm k53
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c48 := U0 c5 c50 k15.symm k62
   have c49 := U1 c48 c52 k61.symm k63
   have c40 := U0 c49 c50 k56 k65
   have c57 := U0 c39 c50 k55.symm k64.symm
   have c30 := U2 c57 c3 k45 k9.symm
   have c51 := U0 c39 c30 k54.symm k44.symm
   have c25 := U2 c51 c3 k39 k8.symm
   have c47 := U1 c51 c41 k60 k58.symm
   have c28 := U0 c47 c25 k42 k38.symm
   have c33 := U2 c9 c47 k18.symm k48
   have c4 := U1 c28 c33 k10 k11
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c25 k52.symm k40.symm
   have c22 := U2 c56 c3 k34 k7.symm
   have c55 := U1 c40 c22 k57.symm k33.symm
   exact T c56 c55 c50 k6 k5 k4
   exact X c5 c52 k16
   rcases gd 22 with c22|c22|c22
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c37 := U0 c28 c50 k41.symm k51
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c24 := U1 c5 c50 k13.symm k37
   have c39 := U0 c24 c41 k36.symm k53
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c31 := U1 c33 c13 k46 k27.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c55 := U1 c22 c34 k33.symm k50.symm
   have c1 := U0 c55 c50 k5 k4
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c22 c34 k33.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U0 c56 c50 k6 k4
   have c37 := U0 c56 c50 k52 k51
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c48 := U1 c5 c50 k15.symm k62
   have c49 := U0 c48 c52 k61.symm k63
   have c34 := U2 c49 c15 k49 k28.symm
   have c55 := U1 c1 c34 k5.symm k50.symm
   exact T c49 c55 c50 k56 k57 k65
   exact X c3 c22 k7
   rcases gd 25 with c25|c25|c25
   have c56 := U1 c25 c22 k40.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c37 := U0 c56 c50 k52 k51
   have c40 := U0 c55 c50 k57 k65
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c15 c34 k28
   have c49 := U1 c40 c34 k56.symm k49.symm
   have c48 := U0 c49 c50 k61 k62
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U2 c41 c57 k53 k55
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   have c4 := U1 c28 c50 k10 k12
   have c37 := U1 c28 c50 k41.symm k51
   have c56 := U0 c37 c22 k52.symm k34.symm
   have c1 := U1 c56 c50 k6 k4
   have c55 := U0 c1 c22 k5.symm k33.symm
   have c34 := U2 c55 c15 k50 k28.symm
   have c40 := U1 c55 c50 k57 k65
   have c49 := U0 c40 c34 k56.symm k49.symm
   have c52 := U2 c49 c9 k63.symm k20.symm
   have c48 := U1 c49 c50 k61 k62
   have c5 := U0 c48 c52 k15 k16
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c5 c39 c50 k13.symm k36 k37
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c37 := U0 c28 c50 k41.symm k51
   have c56 := U1 c37 c22 k52.symm k34.symm
   have c1 := U0 c56 c50 k6 k4
   have c55 := U1 c1 c22 k5.symm k33.symm
   have c40 := U0 c55 c50 k57 k65
   have c49 := U1 c40 c52 k56.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c25 c28 k38
   exact X c9 c13 k17
   exact X c11 c15 k21
   have c22 := U0 c3 c16 k7.symm k30.symm
   rcases gd 11 with c11|c11|c11
   rcases gd 15 with c15|c15|c15
   exact X c11 c15 k21
   have c34 := U0 c15 c16 k28.symm k31.symm
   rcases gd 13 with c13|c13|c13
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c37 := U0 c28 c50 k41.symm k51
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U0 c57 c41 k55 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c4 := U1 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c4 c50 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c31 := U1 c13 c50 k27.symm k47
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   have c31 := U1 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c44 := U1 c0 c50 k3.symm k59
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c31 := U1 c13 c33 k27.symm k46
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c39 c30 k55.symm k45.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c5 := U1 c52 c41 k16 k14
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c24 := U2 c50 c5 k37 k13.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   exact X c5 c48 k15
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U0 c57 c4 k64 k12.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c1 := U0 c56 c50 k6 k4
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c41 c48 k14 k15
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c25 c28 k38
   have c52 := U0 c15 c9 k29.symm k20.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   have c41 := U0 c5 c9 k14.symm k19.symm
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   rcases gd 50 with c50|c50|c50
   exact X c24 c50 k37
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c33 := U0 c47 c9 k48 k18.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U0 c4 c57 k12.symm k64
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   have c47 := U2 c41 c28 k58.symm k42.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U0 c5 c39 k13.symm k36
   have c57 := U1 c30 c39 k45.symm k55.symm
   have c50 := U2 c24 c57 k37.symm k64
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c44 := U2 c0 c50 k3.symm k59
   have c48 := U0 c50 c5 k62 k15.symm
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c5 k58 k14.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c24 := U0 c39 c5 k36 k13.symm
   have c50 := U2 c24 c4 k37.symm k12.symm
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c5 k58 k14.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c41 k36.symm k53
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U1 c47 c9 k48 k18.symm
   have c41 := U1 c47 c5 k58 k14.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   exact T c0 c50 c30 k3.symm k59 k43.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c4 := U2 c50 c28 k12 k10
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   exact X c13 c15 k25
   have c21 := U1 c11 c13 k23.symm k26.symm
   rcases gd 50 with c50|c50|c50
   have c31 := U1 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U2 c9 c31 k18.symm k46.symm
   have c52 := U2 c9 c15 k20.symm k29.symm
   have c49 := U1 c34 c52 k49.symm k63
   have c4 := U1 c50 c33 k12 k11
   have c40 := U2 c50 c49 k65 k56
   have c55 := U1 c22 c40 k33.symm k57.symm
   have c1 := U2 c50 c55 k4 k5
   have c56 := U1 c22 c1 k34.symm k6.symm
   have c37 := U2 c50 c56 k51 k52
   have c28 := U0 c4 c37 k10.symm k41
   have c25 := U2 c28 c3 k38 k8.symm
   have c47 := U1 c28 c33 k42.symm k48.symm
   have c41 := U2 c9 c47 k19.symm k58
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c9 c47 k19.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c24 := U1 c50 c39 k37 k36
   have c5 := U2 c41 c24 k14 k13
   have c52 := U0 c9 c5 k20.symm k16.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c34 c40 k49.symm k56.symm
   have c52 := U0 c9 c49 k20.symm k63.symm
   have c48 := U1 c50 c49 k62 k61
   have c5 := U2 c52 c48 k16 k15
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   have c41 := U2 c5 c9 k14.symm k19.symm
   have c52 := U2 c5 c9 k16.symm k20.symm
   rcases gd 28 with c28|c28|c28
   have c47 := U1 c28 c41 k42.symm k58.symm
   have c51 := U0 c47 c25 k60.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   have c39 := U1 c51 c41 k54 k53
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c47 := U0 c28 c41 k42.symm k58.symm
   have c33 := U2 c47 c9 k48 k18.symm
   exact T c50 c28 c33 k12 k10 k11
   exact X c25 c28 k38
   have c24 := U2 c50 c5 k37 k13.symm
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c25 c28 k38
   exact X c5 c48 k15
   exact X c9 c13 k17
   exact X c21 c50 k32
   have c23 := U1 c0 c50 k2.symm k35
   have c44 := U1 c0 c50 k3.symm k59
   rcases gd 9 with c9|c9|c9
   have c52 := U2 c9 c15 k20.symm k29.symm
   have c49 := U1 c34 c52 k49.symm k63
   have c40 := U0 c49 c50 k56 k65
   have c48 := U0 c49 c50 k61 k62
   have c5 := U1 c48 c52 k15 k16
   have c41 := U2 c9 c5 k19.symm k14.symm
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c57 := U0 c39 c50 k55.symm k64.symm
   have c30 := U2 c57 c3 k45 k9.symm
   have c51 := U0 c39 c30 k54.symm k44.symm
   have c25 := U2 c51 c3 k39 k8.symm
   have c47 := U1 c51 c41 k60 k58.symm
   have c28 := U0 c47 c25 k42 k38.symm
   have c33 := U2 c9 c47 k18.symm k48
   have c56 := U1 c22 c25 k34.symm k40.symm
   exact T c28 c56 c50 k41.symm k52 k51
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c37 := U0 c28 c50 k41.symm k51
   rcases gd 5 with c5|c5|c5
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   have c51 := U2 c25 c39 k39.symm k54.symm
   have c30 := U0 c3 c51 k9.symm k44
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c5 c41 k14
   rcases gd 30 with c30|c30|c30
   have c57 := U1 c30 c50 k45.symm k64.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U0 c57 c51 k55 k54
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c4 := U1 c33 c28 k11 k10
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c33 k18
   rcases gd 39 with c39|c39|c39
   have c41 := U2 c39 c9 k53.symm k19.symm
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c39 c57 k55
   have c41 := U0 c9 c39 k19.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U0 c56 c50 k6 k4
   have c37 := U0 c56 c50 k52 k51
   have c28 := U1 c37 c25 k41 k38.symm
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c9 k58 k19.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U1 c39 c50 k36 k37
   have c5 := U0 c24 c41 k13 k14
   have c52 := U2 c5 c9 k16.symm k20.symm
   have c49 := U1 c34 c52 k49.symm k63
   exact T c5 c49 c50 k15.symm k61 k62
   exact X c9 c13 k17
   rcases gd 13 with c13|c13|c13
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   have c52 := U0 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c4 := U0 c28 c33 k10 k11
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U2 c4 c31 k12.symm k47.symm
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c41 k36.symm k53
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c4 := U1 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c4 c50 k12
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c39 := U1 c24 c51 k36.symm k54
   exact T c30 c39 c50 k45.symm k55.symm k64.symm
   exact X c9 c33 k18
   have c31 := U1 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U1 c50 c28 k12 k10
   have c24 := U2 c50 c5 k37 k13.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c31 c50 k47
   have c21 := U1 c11 c50 k23.symm k32
   have c23 := U1 c0 c50 k2.symm k35
   have c24 := U0 c5 c50 k13.symm k37
   have c44 := U1 c0 c50 k3.symm k59
   have c48 := U0 c5 c50 k15.symm k62
   have c57 := U1 c30 c50 k45.symm k64.symm
   have c39 := U2 c24 c57 k36.symm k55
   have c41 := U0 c5 c39 k14.symm k53.symm
   have c47 := U1 c41 c28 k58.symm k42.symm
   exact T c25 c47 c39 k39.symm k60.symm k54.symm
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U2 c47 c9 k48 k18.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   have c24 := U2 c39 c5 k36 k13.symm
   have c31 := U1 c13 c33 k27.symm k46
   have c50 := U0 c31 c24 k47.symm k37.symm
   have c4 := U1 c50 c28 k12 k10
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c48 := U2 c50 c5 k62 k15.symm
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   have c24 := U0 c5 c39 k13.symm k36
   have c50 := U1 c24 c4 k37.symm k12.symm
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c9 c33 k18
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c39 := U0 c51 c41 k54 k53
   have c4 := U0 c28 c33 k10 k11
   have c24 := U2 c39 c5 k36 k13.symm
   have c50 := U1 c4 c24 k12.symm k37.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U2 c4 c9 k11.symm k18.symm
   have c47 := U0 c28 c33 k42.symm k48.symm
   have c41 := U2 c47 c5 k58 k14.symm
   have c51 := U1 c47 c25 k60.symm k39.symm
   have c39 := U0 c51 c41 k54 k53
   exact T c39 c5 c50 k36 k13.symm k37
   exact X c25 c28 k38
   have c41 := U0 c9 c5 k19.symm k14.symm
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c24 := U1 c50 c5 k37 k13.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   have c47 := U1 c41 c28 k58.symm k42.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U0 c39 c5 k36 k13.symm
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U1 c24 c57 k37.symm k64
   have c4 := U0 c50 c28 k12 k10
   have c33 := U2 c4 c9 k11.symm k18.symm
   exact T c13 c50 c33 k27.symm k47 k46
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c4 := U2 c28 c50 k10 k12
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c37 c50 k51
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c33 := U0 c9 c47 k18.symm k48
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   exact T c50 c49 c5 k62 k61 k15.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c24 := U0 c50 c5 k37 k13.symm
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U2 c24 c51 k36.symm k54
   exact T c30 c50 c39 k45.symm k64.symm k55.symm
   exact X c4 c50 k12
   exact X c25 c28 k38
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U0 c50 c55 k4 k5
   have c40 := U0 c50 c55 k65 k57
   have c49 := U2 c40 c34 k56.symm k49.symm
   have c48 := U0 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U1 c41 c57 k53 k55
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c15 c34 k28
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   exact X c44 c50 k59
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   rcases gd 30 with c30|c30|c30
   rcases gd 33 with c33|c33|c33
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c39 := U1 c41 c51 k53 k54
   have c4 := U1 c33 c28 k11 k10
   have c57 := U2 c30 c39 k45.symm k55.symm
   have c50 := U0 c4 c57 k12.symm k64
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c37 := U0 c50 c28 k51 k41.symm
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c51 := U1 c25 c30 k39.symm k44.symm
   have c47 := U0 c51 c28 k60 k42.symm
   have c33 := U1 c47 c9 k48 k18.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c4 := U0 c33 c28 k11 k10
   have c31 := U2 c13 c33 k27.symm k46
   have c50 := U1 c4 c31 k12.symm k47.symm
   exact T c0 c50 c30 k3.symm k59 k43.symm
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   rcases gd 28 with c28|c28|c28
   have c37 := U2 c28 c56 k41.symm k52
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c4 := U2 c28 c50 k10 k12
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c47 := U2 c28 c51 k42.symm k60
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c37 c50 k51
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c4 := U2 c33 c28 k11 k10
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c31 := U2 c13 c50 k27.symm k47
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c4 c50 k12
   have c31 := U2 c13 c33 k27.symm k46
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c21 := U2 c11 c50 k23.symm k32
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c57 := U2 c30 c50 k45.symm k64.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c31 c50 k47
   exact X c9 c33 k18
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   rcases gd 50 with c50|c50|c50
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c44 c50 k59
   have c1 := U0 c56 c50 k6 k4
   have c4 := U0 c28 c50 k10 k12
   have c33 := U1 c4 c9 k11.symm k18.symm
   exact T c13 c33 c50 k27.symm k46 k47
   exact X c25 c28 k38
   have c21 := U2 c11 c13 k23.symm k26.symm
   rcases gd 50 with c50|c50|c50
   have c31 := U2 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U1 c9 c31 k18.symm k46.symm
   have c52 := U1 c9 c15 k20.symm k29.symm
   have c4 := U2 c50 c33 k12 k11
   rcases gd 5 with c5|c5|c5
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c4 k38.symm k10.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c50 c55 c49 k65 k57 k56
   exact X c5 c52 k16
   have c41 := U1 c9 c5 k19.symm k14.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c48 := U1 c50 c5 k62 k15.symm
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c4 k38.symm k10.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c48 k49.symm k61.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c48 k49.symm k61.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c9 c13 k17
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c23 := U2 c0 c50 k2.symm k35
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 9 with c9|c9|c9
   have c52 := U1 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   have c24 := U2 c5 c50 k13.symm k37
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c5 c52 k16
   have c41 := U1 c9 c5 k19.symm k14.symm
   have c39 := U0 c41 c57 k53 k55
   exact T c39 c50 c5 k36 k37 k13.symm
   exact X c9 c13 k17
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c4 := U2 c33 c28 k11 k10
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c31 := U2 c33 c13 k46 k27.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U0 c50 c55 k4 k5
   have c40 := U0 c50 c55 k65 k57
   have c49 := U2 c40 c34 k56.symm k49.symm
   have c48 := U0 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U1 c41 c57 k53 k55
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c15 c34 k28
   exact X c9 c33 k18
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c37 := U0 c50 c28 k51 k41.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c21 c50 k32
   exact X c13 c15 k25
   have c23 := U2 c0 c11 k2.symm k24.symm
   rcases gd 50 with c50|c50|c50
   have c21 := U2 c50 c11 k32 k23.symm
   rcases gd 13 with c13|c13|c13
   have c15 := U2 c13 c11 k25.symm k21.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   have c52 := U0 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   have c24 := U2 c50 c5 k37 k13.symm
   have c48 := U2 c50 c5 k62 k15.symm
   have c49 := U1 c52 c48 k63 k61.symm
   have c34 := U0 c49 c15 k49 k28.symm
   have c40 := U2 c50 c49 k65 k56
   have c55 := U1 c22 c40 k33.symm k57.symm
   have c1 := U2 c50 c55 k4 k5
   have c56 := U1 c22 c1 k34.symm k6.symm
   have c37 := U2 c50 c56 k51 k52
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c37 k38.symm k41
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c3 c25 k8
   rcases gd 28 with c28|c28|c28
   rcases gd 30 with c30|c30|c30
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c24 k54 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c28 c51 c41 k42.symm k60 k58.symm
   exact X c3 c30 k9
   have c44 := U1 c0 c30 k3.symm k43.symm
   have c57 := U1 c50 c30 k64.symm k45.symm
   have c39 := U0 c57 c24 k55 k36.symm
   have c41 := U2 c39 c5 k53.symm k14.symm
   have c47 := U1 c28 c41 k42.symm k58.symm
   exact T c39 c47 c25 k54.symm k60.symm k39.symm
   have c4 := U2 c50 c28 k12 k10
   have c33 := U0 c9 c4 k18.symm k11.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c25 c28 k38
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c39 := U2 c41 c24 k53 k36.symm
   have c48 := U1 c50 c5 k62 k15.symm
   have c49 := U2 c52 c48 k63 k61.symm
   have c40 := U1 c50 c49 k65 k56
   have c55 := U2 c22 c40 k33.symm k57.symm
   have c1 := U1 c50 c55 k4 k5
   have c56 := U2 c22 c1 k34.symm k6.symm
   have c25 := U0 c3 c56 k8.symm k40
   have c51 := U1 c25 c39 k39.symm k54.symm
   have c47 := U2 c41 c51 k58.symm k60
   have c28 := U1 c25 c47 k38.symm k42
   exact T c50 c28 c56 k51 k41.symm k52
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   have c31 := U2 c50 c13 k47 k27.symm
   rcases gd 9 with c9|c9|c9
   have c33 := U1 c9 c31 k18.symm k46.symm
   have c4 := U2 c50 c33 k12 k11
   rcases gd 15 with c15|c15|c15
   have c34 := U1 c15 c16 k28.symm k31.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U1 c50 c55 k4 k5
   have c56 := U2 c22 c1 k34.symm k6.symm
   have c25 := U0 c3 c56 k8.symm k40
   have c28 := U1 c25 c4 k38.symm k10.symm
   exact T c50 c28 c56 k51 k41.symm k52
   exact X c11 c15 k21
   have c52 := U1 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c4 k38.symm k10.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c50 c55 c49 k65 k57 k56
   exact X c5 c52 k16
   have c41 := U1 c9 c5 k19.symm k14.symm
   have c24 := U1 c50 c5 k37 k13.symm
   have c48 := U1 c50 c5 k62 k15.symm
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c4 k38.symm k10.symm
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c48 k49.symm k61.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c49 := U2 c34 c48 k49.symm k61.symm
   exact T c50 c55 c49 k65 k57 k56
   exact X c9 c13 k17
   rcases gd 15 with c15|c15|c15
   have c34 := U1 c15 c16 k28.symm k31.symm
   have c52 := U1 c15 c9 k29.symm k20.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U1 c50 c55 k4 k5
   have c56 := U2 c22 c1 k34.symm k6.symm
   have c25 := U0 c3 c56 k8.symm k40
   have c37 := U1 c50 c56 k51 k52
   have c28 := U2 c25 c37 k38.symm k41
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c5 := U2 c41 c52 k14 k16
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   exact T c50 c39 c5 k37 k36 k13.symm
   exact X c11 c15 k21
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   have c4 := U2 c50 c28 k12 k10
   have c37 := U2 c50 c28 k51 k41.symm
   have c56 := U1 c22 c37 k34.symm k52.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U2 c41 c51 k53 k54
   exact T c50 c5 c39 k37 k13.symm k36
   have c4 := U1 c50 c28 k12 k10
   have c33 := U0 c4 c9 k11.symm k18.symm
   have c47 := U1 c33 c28 k48.symm k42.symm
   have c41 := U0 c47 c9 k58 k19.symm
   have c51 := U2 c25 c47 k39.symm k60.symm
   have c30 := U0 c3 c51 k9.symm k44
   have c39 := U1 c41 c51 k53 k54
   have c24 := U2 c50 c39 k37 k36
   have c5 := U1 c41 c24 k14 k13
   have c52 := U0 c5 c9 k16.symm k20.symm
   have c37 := U1 c50 c28 k51 k41.symm
   have c56 := U2 c22 c37 k34.symm k52.symm
   have c1 := U1 c50 c56 k4 k6
   have c55 := U2 c22 c1 k33.symm k5.symm
   have c40 := U1 c50 c55 k65 k57
   have c49 := U2 c52 c40 k63 k56.symm
   exact T c50 c5 c49 k62 k15.symm k61
   exact X c3 c25 k8
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c1 := U2 c50 c56 k4 k6
   have c55 := U1 c22 c1 k33.symm k5.symm
   have c34 := U0 c55 c15 k50 k28.symm
   have c37 := U2 c50 c56 k51 k52
   have c40 := U2 c50 c55 k65 k57
   have c49 := U1 c34 c40 k49.symm k56.symm
   have c52 := U0 c49 c9 k63.symm k20.symm
   have c48 := U2 c50 c49 k62 k61
   have c5 := U1 c52 c48 k16 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c24 := U2 c50 c5 k37 k13.symm
   have c39 := U1 c41 c24 k53 k36.symm
   have c51 := U0 c39 c25 k54.symm k39.symm
   have c30 := U2 c51 c3 k44 k9.symm
   exact T c50 c39 c30 k64.symm k55.symm k45.symm
   exact X c13 c21 k26
   have c44 := U2 c0 c50 k3.symm k59
   have c30 := U0 c3 c44 k9.symm k43
   have c57 := U2 c30 c50 k45.symm k64.symm
   rcases gd 15 with c15|c15|c15
   have c34 := U1 c15 c16 k28.symm k31.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U0 c50 c55 k4 k5
   have c40 := U0 c50 c55 k65 k57
   have c49 := U2 c40 c34 k56.symm k49.symm
   have c52 := U1 c15 c49 k29.symm k63.symm
   have c48 := U0 c50 c49 k62 k61
   have c5 := U2 c48 c52 k15 k16
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c9 := U2 c41 c52 k19 k20
   have c13 := U1 c15 c9 k25 k17.symm
   have c51 := U2 c30 c39 k44.symm k54.symm
   have c25 := U0 c3 c51 k8.symm k39
   have c47 := U1 c41 c51 k58.symm k60
   have c28 := U2 c25 c47 k38.symm k42
   have c33 := U0 c47 c9 k48 k18.symm
   exact T c33 c50 c28 k11 k12 k10
   exact X c11 c15 k21
   rcases gd 13 with c13|c13|c13
   have c21 := U2 c13 c11 k26.symm k23.symm
   have c31 := U2 c13 c50 k27.symm k47
   rcases gd 9 with c9|c9|c9
   exact X c9 c13 k17
   have c33 := U0 c9 c31 k18.symm k46.symm
   have c52 := U0 c9 c15 k20.symm k29.symm
   have c4 := U2 c33 c50 k11 k12
   rcases gd 5 with c5|c5|c5
   exact X c5 c52 k16
   rcases gd 25 with c25|c25|c25
   have c28 := U1 c25 c4 k38.symm k10.symm
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c41 := U0 c5 c47 k14.symm k58
   have c39 := U1 c41 c57 k53 k55
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U2 c39 c5 k53.symm k14.symm
   exact T c33 c51 c41 k48.symm k60 k58.symm
   have c41 := U0 c9 c5 k19.symm k14.symm
   have c39 := U1 c41 c57 k53 k55
   have c51 := U2 c30 c39 k44.symm k54.symm
   have c25 := U0 c3 c51 k8.symm k39
   have c28 := U1 c25 c4 k38.symm k10.symm
   exact T c33 c28 c51 k48.symm k42.symm k60
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c4 := U2 c33 c28 k11 k10
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U0 c50 c55 k4 k5
   have c40 := U0 c50 c55 k65 k57
   have c49 := U2 c40 c34 k56.symm k49.symm
   have c48 := U0 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U1 c41 c57 k53 k55
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c15 c34 k28
   exact X c9 c33 k18
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c37 := U0 c50 c28 k51 k41.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   rcases gd 9 with c9|c9|c9
   have c52 := U1 c9 c15 k20.symm k29.symm
   rcases gd 5 with c5|c5|c5
   have c24 := U2 c5 c50 k13.symm k37
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c5 c52 k16
   have c41 := U1 c9 c5 k19.symm k14.symm
   have c39 := U0 c41 c57 k53 k55
   exact T c39 c50 c5 k36 k37 k13.symm
   exact X c9 c13 k17
   rcases gd 25 with c25|c25|c25
   rcases gd 28 with c28|c28|c28
   exact X c25 c28 k38
   rcases gd 33 with c33|c33|c33
   have c47 := U2 c33 c28 k48.symm k42.symm
   have c51 := U1 c25 c47 k39.symm k60.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c4 := U2 c33 c28 k11 k10
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c31 := U2 c33 c13 k46 k27.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   rcases gd 34 with c34|c34|c34
   rcases gd 39 with c39|c39|c39
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c49 := U2 c34 c52 k49.symm k63
   exact T c5 c50 c49 k15.symm k62 k61
   have c41 := U0 c39 c9 k53.symm k19.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c39 c57 k55
   have c55 := U2 c22 c34 k33.symm k50.symm
   have c1 := U0 c50 c55 k4 k5
   have c40 := U0 c50 c55 k65 k57
   have c49 := U2 c40 c34 k56.symm k49.symm
   have c48 := U0 c50 c49 k62 k61
   rcases gd 5 with c5|c5|c5
   exact X c5 c48 k15
   have c41 := U0 c5 c9 k14.symm k19.symm
   have c39 := U1 c41 c57 k53 k55
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   have c24 := U0 c50 c5 k37 k13.symm
   have c39 := U1 c24 c57 k36.symm k55
   have c41 := U0 c39 c5 k53.symm k14.symm
   have c47 := U2 c41 c28 k58.symm k42.symm
   exact T c25 c39 c47 k39.symm k54.symm k60.symm
   exact X c15 c34 k28
   exact X c9 c33 k18
   have c4 := U0 c50 c28 k12 k10
   have c33 := U1 c4 c9 k11.symm k18.symm
   have c47 := U0 c33 c28 k48.symm k42.symm
   have c41 := U1 c47 c9 k58 k19.symm
   have c39 := U0 c41 c57 k53 k55
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c37 := U0 c50 c28 k51 k41.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c3 c25 k8
   have c51 := U1 c30 c25 k44.symm k39.symm
   have c39 := U0 c51 c57 k54 k55
   have c41 := U1 c39 c9 k53.symm k19.symm
   have c56 := U1 c22 c25 k34.symm k40.symm
   have c24 := U2 c39 c50 k36 k37
   have c5 := U0 c41 c24 k14 k13
   have c52 := U1 c5 c9 k16.symm k20.symm
   have c48 := U2 c5 c50 k15.symm k62
   have c49 := U0 c52 c48 k63 k61.symm
   have c34 := U1 c49 c15 k49 k28.symm
   have c55 := U2 c22 c34 k33.symm k50.symm
   exact T c49 c50 c55 k56 k65 k57
   exact X c13 c15 k25
   exact X c23 c50 k35
   exact X c11 c16 k22
  exact h37 (e1.symm.trans e2)
