import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27614_aux

def perm (p q r : Fin 3) : Fin 3 := if r = p then 0 else if r = q then 1 else 2

theorem perm_inj : ∀ p q r s : Fin 3, p ≠ q → perm p q r = perm p q s → r = s := by decide

theorem perm_p : ∀ p q : Fin 3, perm p q p = 0 := by decide

theorem perm_q : ∀ p q : Fin 3, p ≠ q → perm p q q = 1 := by decide

end PEqualNP.Outside.L_lib_27614_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27614 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 13), (0, 14), (0, 37), (0, 38), (0, 43), (1, 13), (1, 25), (1, 33), (2, 9), (2, 13), (2, 20), (2, 26), (2, 33), (2, 41), (3, 15), (3, 19), (3, 31), (3, 34), (3, 43), (3, 47), (4, 10), (4, 39), (4, 44), (4, 46), (4, 48), (5, 15), (5, 18), (5, 45), (5, 50), (6, 20), (6, 22), (6, 29), (6, 31), (6, 41), (7, 16), (7, 19), (7, 27), (7, 45), (8, 24), (8, 25), (8, 36), (9, 15), (9, 34), (9, 50), (10, 23), (10, 26), (10, 29), (10, 42), (11, 16), (11, 22), (11, 31), (11, 40), (12, 13), (12, 42), (13, 27), (14, 32), (14, 50), (15, 46), (16, 28), (16, 37), (16, 38), (17, 19), (17, 24), (17, 36), (17, 43), (17, 45), (18, 46), (18, 48), (18, 49), (19, 28), (19, 44), (19, 46), (20, 28), (20, 44), (21, 24), (21, 25), (21, 35), (22, 28), (22, 35), (23, 34), (23, 43), (23, 48), (24, 29), (24, 30), (25, 30), (25, 31), (25, 40), (25, 47), (26, 39), (26, 45), (26, 50), (27, 38), (27, 41), (27, 42), (29, 35), (29, 45), (30, 33), (30, 36), (31, 35), (32, 43), (32, 48), (32, 49), (33, 44), (34, 42), (36, 44), (37, 39), (37, 50), (38, 40), (39, 47), (41, 45), (42, 50), (46, 47), (49, 50)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have h0 : c 0 ≠ c 13 := h (0, 13) (by simp)
  have h1 : c 0 ≠ c 14 := h (0, 14) (by simp)
  have h2 : c 0 ≠ c 37 := h (0, 37) (by simp)
  have h3 : c 0 ≠ c 38 := h (0, 38) (by simp)
  have h4 : c 0 ≠ c 43 := h (0, 43) (by simp)
  have h5 : c 1 ≠ c 13 := h (1, 13) (by simp)
  have h6 : c 1 ≠ c 25 := h (1, 25) (by simp)
  have h7 : c 1 ≠ c 33 := h (1, 33) (by simp)
  have h9 : c 2 ≠ c 13 := h (2, 13) (by simp)
  have h10 : c 2 ≠ c 20 := h (2, 20) (by simp)
  have h12 : c 2 ≠ c 33 := h (2, 33) (by simp)
  have h13 : c 2 ≠ c 41 := h (2, 41) (by simp)
  have h14 : c 3 ≠ c 15 := h (3, 15) (by simp)
  have h17 : c 3 ≠ c 34 := h (3, 34) (by simp)
  have h18 : c 3 ≠ c 43 := h (3, 43) (by simp)
  have h19 : c 3 ≠ c 47 := h (3, 47) (by simp)
  have h20 : c 4 ≠ c 10 := h (4, 10) (by simp)
  have h21 : c 4 ≠ c 39 := h (4, 39) (by simp)
  have h23 : c 4 ≠ c 46 := h (4, 46) (by simp)
  have h24 : c 4 ≠ c 48 := h (4, 48) (by simp)
  have h25 : c 5 ≠ c 15 := h (5, 15) (by simp)
  have h26 : c 5 ≠ c 18 := h (5, 18) (by simp)
  have h28 : c 5 ≠ c 50 := h (5, 50) (by simp)
  have h29 : c 6 ≠ c 20 := h (6, 20) (by simp)
  have h30 : c 6 ≠ c 22 := h (6, 22) (by simp)
  have h31 : c 6 ≠ c 29 := h (6, 29) (by simp)
  have h32 : c 6 ≠ c 31 := h (6, 31) (by simp)
  have h33 : c 6 ≠ c 41 := h (6, 41) (by simp)
  have h34 : c 7 ≠ c 16 := h (7, 16) (by simp)
  have h35 : c 7 ≠ c 19 := h (7, 19) (by simp)
  have h36 : c 7 ≠ c 27 := h (7, 27) (by simp)
  have h37 : c 7 ≠ c 45 := h (7, 45) (by simp)
  have h38 : c 8 ≠ c 24 := h (8, 24) (by simp)
  have h39 : c 8 ≠ c 25 := h (8, 25) (by simp)
  have h40 : c 8 ≠ c 36 := h (8, 36) (by simp)
  have h41 : c 9 ≠ c 15 := h (9, 15) (by simp)
  have h42 : c 9 ≠ c 34 := h (9, 34) (by simp)
  have h43 : c 9 ≠ c 50 := h (9, 50) (by simp)
  have h44 : c 10 ≠ c 23 := h (10, 23) (by simp)
  have h45 : c 10 ≠ c 26 := h (10, 26) (by simp)
  have h47 : c 10 ≠ c 42 := h (10, 42) (by simp)
  have h48 : c 11 ≠ c 16 := h (11, 16) (by simp)
  have h49 : c 11 ≠ c 22 := h (11, 22) (by simp)
  have h50 : c 11 ≠ c 31 := h (11, 31) (by simp)
  have h51 : c 11 ≠ c 40 := h (11, 40) (by simp)
  have h54 : c 13 ≠ c 27 := h (13, 27) (by simp)
  have h55 : c 14 ≠ c 32 := h (14, 32) (by simp)
  have h56 : c 14 ≠ c 50 := h (14, 50) (by simp)
  have h57 : c 15 ≠ c 46 := h (15, 46) (by simp)
  have h58 : c 16 ≠ c 28 := h (16, 28) (by simp)
  have h60 : c 16 ≠ c 38 := h (16, 38) (by simp)
  have h61 : c 17 ≠ c 19 := h (17, 19) (by simp)
  have h62 : c 17 ≠ c 24 := h (17, 24) (by simp)
  have h63 : c 17 ≠ c 36 := h (17, 36) (by simp)
  have h65 : c 17 ≠ c 45 := h (17, 45) (by simp)
  have h66 : c 18 ≠ c 46 := h (18, 46) (by simp)
  have h67 : c 18 ≠ c 48 := h (18, 48) (by simp)
  have h68 : c 18 ≠ c 49 := h (18, 49) (by simp)
  have h69 : c 19 ≠ c 28 := h (19, 28) (by simp)
  have h70 : c 19 ≠ c 44 := h (19, 44) (by simp)
  have h72 : c 20 ≠ c 28 := h (20, 28) (by simp)
  have h73 : c 20 ≠ c 44 := h (20, 44) (by simp)
  have h74 : c 21 ≠ c 24 := h (21, 24) (by simp)
  have h75 : c 21 ≠ c 25 := h (21, 25) (by simp)
  have h76 : c 21 ≠ c 35 := h (21, 35) (by simp)
  have h77 : c 22 ≠ c 28 := h (22, 28) (by simp)
  have h79 : c 23 ≠ c 34 := h (23, 34) (by simp)
  have h80 : c 23 ≠ c 43 := h (23, 43) (by simp)
  have h81 : c 23 ≠ c 48 := h (23, 48) (by simp)
  have h82 : c 24 ≠ c 29 := h (24, 29) (by simp)
  have h84 : c 25 ≠ c 30 := h (25, 30) (by simp)
  have h85 : c 25 ≠ c 31 := h (25, 31) (by simp)
  have h86 : c 25 ≠ c 40 := h (25, 40) (by simp)
  have h87 : c 25 ≠ c 47 := h (25, 47) (by simp)
  have h88 : c 26 ≠ c 39 := h (26, 39) (by simp)
  have h90 : c 26 ≠ c 50 := h (26, 50) (by simp)
  have h91 : c 27 ≠ c 38 := h (27, 38) (by simp)
  have h92 : c 27 ≠ c 41 := h (27, 41) (by simp)
  have h94 : c 29 ≠ c 35 := h (29, 35) (by simp)
  have h95 : c 29 ≠ c 45 := h (29, 45) (by simp)
  have h96 : c 30 ≠ c 33 := h (30, 33) (by simp)
  have h97 : c 30 ≠ c 36 := h (30, 36) (by simp)
  have h98 : c 31 ≠ c 35 := h (31, 35) (by simp)
  have h99 : c 32 ≠ c 43 := h (32, 43) (by simp)
  have h100 : c 32 ≠ c 48 := h (32, 48) (by simp)
  have h101 : c 32 ≠ c 49 := h (32, 49) (by simp)
  have h102 : c 33 ≠ c 44 := h (33, 44) (by simp)
  have h103 : c 34 ≠ c 42 := h (34, 42) (by simp)
  have h104 : c 36 ≠ c 44 := h (36, 44) (by simp)
  have h105 : c 37 ≠ c 39 := h (37, 39) (by simp)
  have h106 : c 37 ≠ c 50 := h (37, 50) (by simp)
  have h107 : c 38 ≠ c 40 := h (38, 40) (by simp)
  have h108 : c 39 ≠ c 47 := h (39, 47) (by simp)
  have h109 : c 41 ≠ c 45 := h (41, 45) (by simp)
  have h110 : c 42 ≠ c 50 := h (42, 50) (by simp)
  have h111 : c 46 ≠ c 47 := h (46, 47) (by simp)
  have h112 : c 49 ≠ c 50 := h (49, 50) (by simp)
  have e1 : c 0 = c 25 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27614_aux.perm (c 0) (c 13) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 0 ≠ d 13 := by rw [hd, hd]; exact fun e => h0 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k1 : d 0 ≠ d 38 := by rw [hd, hd]; exact fun e => h3 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k2 : d 1 ≠ d 13 := by rw [hd, hd]; exact fun e => h5 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k3 : d 1 ≠ d 25 := by rw [hd, hd]; exact fun e => h6 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k4 : d 1 ≠ d 33 := by rw [hd, hd]; exact fun e => h7 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k5 : d 2 ≠ d 13 := by rw [hd, hd]; exact fun e => h9 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k6 : d 2 ≠ d 20 := by rw [hd, hd]; exact fun e => h10 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k7 : d 2 ≠ d 33 := by rw [hd, hd]; exact fun e => h12 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k8 : d 2 ≠ d 41 := by rw [hd, hd]; exact fun e => h13 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k9 : d 6 ≠ d 20 := by rw [hd, hd]; exact fun e => h29 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k10 : d 6 ≠ d 22 := by rw [hd, hd]; exact fun e => h30 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k11 : d 6 ≠ d 29 := by rw [hd, hd]; exact fun e => h31 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k12 : d 6 ≠ d 31 := by rw [hd, hd]; exact fun e => h32 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k13 : d 6 ≠ d 41 := by rw [hd, hd]; exact fun e => h33 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k14 : d 7 ≠ d 16 := by rw [hd, hd]; exact fun e => h34 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k15 : d 7 ≠ d 19 := by rw [hd, hd]; exact fun e => h35 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k16 : d 7 ≠ d 27 := by rw [hd, hd]; exact fun e => h36 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k17 : d 7 ≠ d 45 := by rw [hd, hd]; exact fun e => h37 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k18 : d 8 ≠ d 24 := by rw [hd, hd]; exact fun e => h38 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k19 : d 8 ≠ d 25 := by rw [hd, hd]; exact fun e => h39 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k20 : d 8 ≠ d 36 := by rw [hd, hd]; exact fun e => h40 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k21 : d 11 ≠ d 16 := by rw [hd, hd]; exact fun e => h48 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k22 : d 11 ≠ d 22 := by rw [hd, hd]; exact fun e => h49 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k23 : d 11 ≠ d 31 := by rw [hd, hd]; exact fun e => h50 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k24 : d 11 ≠ d 40 := by rw [hd, hd]; exact fun e => h51 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k25 : d 13 ≠ d 27 := by rw [hd, hd]; exact fun e => h54 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k26 : d 16 ≠ d 28 := by rw [hd, hd]; exact fun e => h58 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k27 : d 16 ≠ d 38 := by rw [hd, hd]; exact fun e => h60 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k28 : d 17 ≠ d 19 := by rw [hd, hd]; exact fun e => h61 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k29 : d 17 ≠ d 24 := by rw [hd, hd]; exact fun e => h62 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k30 : d 17 ≠ d 36 := by rw [hd, hd]; exact fun e => h63 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k31 : d 17 ≠ d 45 := by rw [hd, hd]; exact fun e => h65 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k32 : d 19 ≠ d 28 := by rw [hd, hd]; exact fun e => h69 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k33 : d 19 ≠ d 44 := by rw [hd, hd]; exact fun e => h70 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k34 : d 20 ≠ d 28 := by rw [hd, hd]; exact fun e => h72 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k35 : d 20 ≠ d 44 := by rw [hd, hd]; exact fun e => h73 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k36 : d 21 ≠ d 24 := by rw [hd, hd]; exact fun e => h74 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k37 : d 21 ≠ d 25 := by rw [hd, hd]; exact fun e => h75 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k38 : d 21 ≠ d 35 := by rw [hd, hd]; exact fun e => h76 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k39 : d 22 ≠ d 28 := by rw [hd, hd]; exact fun e => h77 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k40 : d 24 ≠ d 29 := by rw [hd, hd]; exact fun e => h82 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k41 : d 25 ≠ d 30 := by rw [hd, hd]; exact fun e => h84 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k42 : d 25 ≠ d 31 := by rw [hd, hd]; exact fun e => h85 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k43 : d 25 ≠ d 40 := by rw [hd, hd]; exact fun e => h86 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k44 : d 27 ≠ d 38 := by rw [hd, hd]; exact fun e => h91 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k45 : d 27 ≠ d 41 := by rw [hd, hd]; exact fun e => h92 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k46 : d 29 ≠ d 35 := by rw [hd, hd]; exact fun e => h94 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k47 : d 29 ≠ d 45 := by rw [hd, hd]; exact fun e => h95 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k48 : d 30 ≠ d 33 := by rw [hd, hd]; exact fun e => h96 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k49 : d 30 ≠ d 36 := by rw [hd, hd]; exact fun e => h97 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k50 : d 31 ≠ d 35 := by rw [hd, hd]; exact fun e => h98 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k51 : d 33 ≠ d 44 := by rw [hd, hd]; exact fun e => h102 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k52 : d 36 ≠ d 44 := by rw [hd, hd]; exact fun e => h104 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k53 : d 38 ≠ d 40 := by rw [hd, hd]; exact fun e => h107 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k54 : d 41 ≠ d 45 := by rw [hd, hd]; exact fun e => h109 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have k55 : d 0 ≠ d 25 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h0 e)
    have c0 : d 0 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27614_aux.perm_p _ _
    have c13 : d 13 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27614_aux.perm_q _ _ h0
    rcases f (d 25) with c25|c25|c25
    exact X c0 c25 k55
    rcases f (d 2) with c2|c2|c2
    rcases f (d 20) with c20|c20|c20
    exact X c2 c20 k6
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    exact X c25 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    exact X c16 c38 k27
    rcases f (d 28) with c28|c28|c28
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 44) with c44|c44|c44
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    exact X c27 c41 k45
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c41 c45 k54
    exact X c29 c45 k47
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c19 k28
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c7 c16 k14
    exact X c20 c28 k34
    exact X c16 c28 k26
    exact X c38 c40 k53
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    exact X c11 c22 k22
    rcases f (d 28) with c28|c28|c28
    rcases f (d 16) with c16|c16|c16
    exact X c16 c28 k26
    exact X c11 c16 k21
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 44) with c44|c44|c44
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    exact X c27 c41 k45
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c41 c45 k54
    exact X c29 c45 k47
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c19 k28
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c7 c16 k14
    exact X c16 c38 k27
    exact X c20 c28 k34
    exact X c22 c28 k39
    exact X c11 c31 k23
    exact X c6 c20 k9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 11) with c11|c11|c11
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 28) with c28|c28|c28
    exact X c22 c28 k39
    exact X c20 c28 k34
    rcases f (d 16) with c16|c16|c16
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c7 c27 k16
    exact X c11 c16 k21
    exact X c16 c28 k26
    exact X c11 c22 k22
    exact X c6 c22 k10
    rcases f (d 40) with c40|c40|c40
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c7 c27 k16
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c25 c40 k43
    exact X c11 c40 k24
    exact X c6 c41 k13
    exact X c25 c31 k42
    exact X c6 c31 k12
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    exact X c25 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    exact X c16 c38 k27
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c19 c44 k33
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    exact X c27 c41 k45
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 1) with c1|c1|c1
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    exact X c22 c28 k39
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c36 c44 k52
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c1 c13 k2
    exact X c1 c33 k4
    exact X c20 c44 k35
    exact X c16 c28 k26
    exact X c7 c19 k15
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c41 c45 k54
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c19 c44 k33
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c24 c29 k40
    exact X c17 c19 k28
    exact X c7 c16 k14
    exact X c38 c40 k53
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    exact X c11 c22 k22
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 1) with c1|c1|c1
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c36 c44 k52
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c1 c13 k2
    exact X c1 c33 k4
    exact X c20 c44 k35
    exact X c7 c19 k15
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c41 c45 k54
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c19 c44 k33
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c24 c29 k40
    exact X c17 c19 k28
    rcases f (d 19) with c19|c19|c19
    rcases f (d 27) with c27|c27|c27
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 1) with c1|c1|c1
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c36 c44 k52
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 45) with c45|c45|c45
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c45 k31
    exact X c7 c45 k17
    exact X c17 c36 k30
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c1 c13 k2
    exact X c1 c33 k4
    exact X c20 c44 k35
    exact X c13 c27 k25
    exact X c7 c27 k16
    exact X c19 c28 k32
    exact X c7 c19 k15
    exact X c20 c28 k34
    exact X c11 c16 k21
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c19 c44 k33
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    exact X c27 c41 k45
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 1) with c1|c1|c1
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c36 c44 k52
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c1 c13 k2
    exact X c1 c33 k4
    exact X c20 c44 k35
    exact X c16 c28 k26
    exact X c7 c19 k15
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c41 c45 k54
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c19 c44 k33
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c24 c29 k40
    exact X c17 c19 k28
    exact X c7 c16 k14
    exact X c16 c38 k27
    exact X c11 c31 k23
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c6 c41 k13
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    exact X c6 c29 k11
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 11) with c11|c11|c11
    exact X c11 c16 k21
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c20 c44 k35
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    rcases f (d 40) with c40|c40|c40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c20 c44 k35
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c7 c19 k15
    exact X c17 c19 k28
    exact X c25 c40 k43
    exact X c11 c40 k24
    exact X c29 c35 k46
    exact X c6 c22 k10
    exact X c11 c22 k22
    exact X c6 c31 k12
    exact X c11 c31 k23
    exact X c20 c28 k34
    exact X c7 c16 k14
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 11) with c11|c11|c11
    rcases f (d 31) with c31|c31|c31
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 22) with c22|c22|c22
    exact X c11 c22 k22
    exact X c6 c22 k10
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c20 c44 k35
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c16 c28 k26
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c20 c44 k35
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c16 c28 k26
    exact X c7 c19 k15
    exact X c17 c19 k28
    exact X c11 c16 k21
    exact X c16 c38 k27
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k7
    exact X c33 c44 k51
    rcases f (d 1) with c1|c1|c1
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c36 c44 k52
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c24 k29
    exact X c24 c29 k40
    exact X c17 c45 k31
    exact X c7 c45 k17
    exact X c17 c36 k30
    exact X c25 c30 k41
    exact X c30 c33 k48
    exact X c1 c13 k2
    exact X c1 c33 k4
    exact X c20 c44 k35
    exact X c19 c28 k32
    exact X c7 c19 k15
    exact X c20 c28 k34
    rcases f (d 28) with c28|c28|c28
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 22) with c22|c22|c22
    exact X c22 c28 k39
    exact X c6 c22 k10
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    exact X c38 c40 k53
    exact X c11 c16 k21
    exact X c11 c22 k22
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c7 c19 k15
    exact X c16 c28 k26
    exact X c20 c28 k34
    exact X c7 c16 k14
    exact X c13 c27 k25
    exact X c27 c41 k45
    exact X c6 c20 k9
    exact X c2 c13 k5
    rcases f (d 20) with c20|c20|c20
    rcases f (d 6) with c6|c6|c6
    exact X c6 c20 k9
    rcases f (d 41) with c41|c41|c41
    rcases f (d 27) with c27|c27|c27
    exact X c27 c41 k45
    exact X c13 c27 k25
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 7) with c7|c7|c7
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    exact X c16 c38 k27
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 1) with c1|c1|c1
    exact X c1 c33 k4
    exact X c1 c13 k2
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    rcases f (d 36) with c36|c36|c36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    rcases f (d 24) with c24|c24|c24
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c6 c29 k11
    exact X c29 c45 k47
    exact X c17 c19 k28
    exact X c36 c44 k52
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c16 c28 k26
    rcases f (d 45) with c45|c45|c45
    exact X c41 c45 k54
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    rcases f (d 11) with c11|c11|c11
    exact X c11 c16 k21
    rcases f (d 17) with c17|c17|c17
    rcases f (d 19) with c19|c19|c19
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 36) with c36|c36|c36
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c19 c28 k32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c45 k31
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 40) with c40|c40|c40
    rcases f (d 17) with c17|c17|c17
    rcases f (d 19) with c19|c19|c19
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 36) with c36|c36|c36
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c19 c28 k32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c45 k31
    exact X c25 c40 k43
    exact X c11 c40 k24
    exact X c6 c22 k10
    exact X c11 c22 k22
    exact X c6 c31 k12
    exact X c11 c31 k23
    exact X c7 c16 k14
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    rcases f (d 11) with c11|c11|c11
    rcases f (d 31) with c31|c31|c31
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 22) with c22|c22|c22
    exact X c11 c22 k22
    exact X c6 c22 k10
    rcases f (d 35) with c35|c35|c35
    exact X c29 c35 k46
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    rcases f (d 17) with c17|c17|c17
    rcases f (d 19) with c19|c19|c19
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 36) with c36|c36|c36
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    rcases f (d 24) with c24|c24|c24
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c45 k31
    exact X c31 c35 k50
    rcases f (d 17) with c17|c17|c17
    rcases f (d 19) with c19|c19|c19
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 36) with c36|c36|c36
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    rcases f (d 24) with c24|c24|c24
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c45 k31
    exact X c11 c16 k21
    exact X c16 c28 k26
    exact X c6 c29 k11
    exact X c29 c45 k47
    exact X c7 c27 k16
    exact X c27 c38 k44
    exact X c6 c41 k13
    exact X c2 c41 k8
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 16) with c16|c16|c16
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c6 c29 k11
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 41) with c41|c41|c41
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c2 c41 k8
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 1) with c1|c1|c1
    exact X c1 c33 k4
    exact X c1 c13 k2
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    rcases f (d 36) with c36|c36|c36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c36 c44 k52
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c7 c27 k16
    exact X c11 c16 k21
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 7) with c7|c7|c7
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 1) with c1|c1|c1
    exact X c1 c33 k4
    exact X c1 c13 k2
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    rcases f (d 36) with c36|c36|c36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c17 c45 k31
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c36 c44 k52
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    rcases f (d 19) with c19|c19|c19
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c6 c29 k11
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 41) with c41|c41|c41
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c2 c41 k8
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 1) with c1|c1|c1
    exact X c1 c33 k4
    exact X c1 c13 k2
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    rcases f (d 36) with c36|c36|c36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c36 c44 k52
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c7 c16 k14
    exact X c16 c38 k27
    exact X c16 c28 k26
    exact X c11 c22 k22
    exact X c6 c22 k10
    rcases f (d 40) with c40|c40|c40
    rcases f (d 16) with c16|c16|c16
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c17 c36 k30
    exact X c8 c36 k20
    exact X c6 c29 k11
    exact X c17 c24 k29
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 41) with c41|c41|c41
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c2 c41 k8
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    rcases f (d 1) with c1|c1|c1
    exact X c1 c33 k4
    exact X c1 c13 k2
    rcases f (d 22) with c22|c22|c22
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    rcases f (d 36) with c36|c36|c36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c36 c44 k52
    exact X c30 c36 k49
    exact X c22 c28 k39
    exact X c6 c22 k10
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c19 c44 k33
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c7 c27 k16
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    exact X c16 c28 k26
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    rcases f (d 30) with c30|c30|c30
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c30 c36 k49
    exact X c33 c44 k51
    exact X c2 c33 k7
    exact X c36 c44 k52
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c25 c40 k43
    exact X c11 c40 k24
    exact X c25 c31 k42
    exact X c6 c31 k12
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    exact X c25 c31 k42
    rcases f (d 41) with c41|c41|c41
    exact X c6 c41 k13
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c25 c40 k43
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    exact X c16 c38 k27
    rcases f (d 28) with c28|c28|c28
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 44) with c44|c44|c44
    rcases f (d 33) with c33|c33|c33
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c2 c33 k7
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    rcases f (d 33) with c33|c33|c33
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c29 c45 k47
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c19 k28
    exact X c2 c33 k7
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c7 c16 k14
    exact X c20 c28 k34
    exact X c16 c28 k26
    exact X c38 c40 k53
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    exact X c11 c22 k22
    rcases f (d 28) with c28|c28|c28
    rcases f (d 16) with c16|c16|c16
    exact X c16 c28 k26
    exact X c11 c16 k21
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 7) with c7|c7|c7
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 45) with c45|c45|c45
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    rcases f (d 21) with c21|c21|c21
    exact X c21 c35 k38
    exact X c21 c25 k37
    rcases f (d 24) with c24|c24|c24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    exact X c17 c19 k28
    rcases f (d 44) with c44|c44|c44
    rcases f (d 33) with c33|c33|c33
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c2 c33 k7
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c21 c24 k36
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c29 c45 k47
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 44) with c44|c44|c44
    rcases f (d 33) with c33|c33|c33
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c29 c45 k47
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    exact X c17 c24 k29
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c31 c35 k50
    exact X c21 c25 k37
    exact X c21 c24 k36
    exact X c24 c29 k40
    exact X c8 c25 k19
    exact X c8 c36 k20
    exact X c17 c19 k28
    exact X c2 c33 k7
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c7 c16 k14
    exact X c16 c38 k27
    exact X c20 c28 k34
    exact X c22 c28 k39
    exact X c11 c31 k23
    exact X c2 c41 k8
    exact X c6 c20 k9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 28) with c28|c28|c28
    exact X c22 c28 k39
    exact X c20 c28 k34
    rcases f (d 16) with c16|c16|c16
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 41) with c41|c41|c41
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c2 c41 k8
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c7 c27 k16
    exact X c11 c16 k21
    exact X c16 c28 k26
    exact X c11 c22 k22
    exact X c6 c22 k10
    rcases f (d 40) with c40|c40|c40
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 41) with c41|c41|c41
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c25 k19
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    exact X c21 c25 k37
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c35 k38
    exact X c2 c41 k8
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c7 c27 k16
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    exact X c24 c29 k40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c8 c24 k18
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    exact X c17 c24 k29
    exact X c21 c25 k37
    exact X c21 c35 k38
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c25 c40 k43
    exact X c11 c40 k24
    exact X c25 c31 k42
    exact X c6 c31 k12
    exact X c2 c20 k6
    rcases f (d 1) with c1|c1|c1
    rcases f (d 2) with c2|c2|c2
    rcases f (d 20) with c20|c20|c20
    exact X c2 c20 k6
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c38 c40 k53
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c22 c28 k39
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c7 c45 k17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c36 k30
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c17 c24 k29
    exact X c7 c19 k15
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c16 c38 k27
    exact X c25 c40 k43
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c7 c45 k17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c36 k30
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c17 c24 k29
    exact X c7 c19 k15
    exact X c13 c27 k25
    exact X c7 c27 k16
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c7 c45 k17
    exact X c17 c19 k28
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 8) with c8|c8|c8
    rcases f (d 36) with c36|c36|c36
    exact X c8 c36 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c36 k30
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c17 c24 k29
    exact X c7 c19 k15
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c11 c22 k22
    exact X c25 c31 k42
    exact X c6 c20 k9
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    rcases f (d 28) with c28|c28|c28
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 44) with c44|c44|c44
    rcases f (d 22) with c22|c22|c22
    exact X c22 c28 k39
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c38 c40 k53
    exact X c25 c40 k43
    exact X c11 c22 k22
    exact X c11 c16 k21
    exact X c6 c22 k10
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c16 c38 k27
    exact X c20 c28 k34
    exact X c16 c28 k26
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 11) with c11|c11|c11
    exact X c11 c16 k21
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 40) with c40|c40|c40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c11 c40 k24
    exact X c25 c40 k43
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 11) with c11|c11|c11
    rcases f (d 31) with c31|c31|c31
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    exact X c11 c22 k22
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c25 c40 k43
    exact X c6 c22 k10
    exact X c6 c31 k12
    exact X c11 c16 k21
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 36) with c36|c36|c36
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c17 c36 k30
    exact X c36 c44 k52
    exact X c33 c44 k51
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 44) with c44|c44|c44
    exact X c36 c44 k52
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    exact X c30 c36 k49
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c8 c36 k20
    exact X c17 c36 k30
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c7 c16 k14
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 40) with c40|c40|c40
    rcases f (d 7) with c7|c7|c7
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    exact X c16 c38 k27
    rcases f (d 11) with c11|c11|c11
    exact X c11 c40 k24
    rcases f (d 28) with c28|c28|c28
    rcases f (d 22) with c22|c22|c22
    exact X c22 c28 k39
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c20 c28 k34
    exact X c16 c28 k26
    exact X c11 c16 k21
    rcases f (d 11) with c11|c11|c11
    exact X c11 c40 k24
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 28) with c28|c28|c28
    exact X c22 c28 k39
    exact X c20 c28 k34
    rcases f (d 16) with c16|c16|c16
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    exact X c16 c28 k26
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c33 c44 k51
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    exact X c11 c16 k21
    exact X c7 c27 k16
    exact X c38 c40 k53
    exact X c25 c40 k43
    exact X c27 c38 k44
    exact X c6 c41 k13
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c38 c40 k53
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 28) with c28|c28|c28
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c7 c45 k17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c7 c19 k15
    exact X c16 c28 k26
    exact X c20 c28 k34
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c16 c38 k27
    exact X c25 c40 k43
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    rcases f (d 28) with c28|c28|c28
    rcases f (d 16) with c16|c16|c16
    exact X c16 c28 k26
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    exact X c17 c24 k29
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c41 c45 k54
    rcases f (d 8) with c8|c8|c8
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c7 c45 k17
    exact X c17 c19 k28
    rcases f (d 36) with c36|c36|c36
    exact X c36 c44 k52
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c7 c19 k15
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c22 c28 k39
    exact X c20 c28 k34
    exact X c11 c22 k22
    exact X c25 c31 k42
    rcases f (d 31) with c31|c31|c31
    rcases f (d 41) with c41|c41|c41
    exact X c2 c41 k8
    exact X c6 c41 k13
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    exact X c6 c29 k11
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    exact X c17 c24 k29
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    exact X c8 c24 k18
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c20 c28 k34
    exact X c7 c19 k15
    exact X c17 c19 k28
    exact X c24 c29 k40
    exact X c21 c35 k38
    exact X c21 c25 k37
    exact X c29 c35 k46
    exact X c7 c45 k17
    exact X c41 c45 k54
    rcases f (d 11) with c11|c11|c11
    exact X c11 c31 k23
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    exact X c33 c44 k51
    rcases f (d 40) with c40|c40|c40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c21 c25 k37
    exact X c8 c25 k19
    exact X c17 c24 k29
    exact X c24 c29 k40
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c17 c24 k29
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c11 c40 k24
    exact X c25 c40 k43
    exact X c20 c44 k35
    exact X c19 c28 k32
    exact X c7 c19 k15
    exact X c20 c28 k34
    exact X c11 c16 k21
    exact X c7 c16 k14
    rcases f (d 22) with c22|c22|c22
    rcases f (d 28) with c28|c28|c28
    exact X c22 c28 k39
    rcases f (d 16) with c16|c16|c16
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    exact X c33 c44 k51
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    exact X c6 c29 k11
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c21 c25 k37
    exact X c8 c25 k19
    exact X c17 c24 k29
    exact X c24 c29 k40
    exact X c17 c45 k31
    exact X c7 c45 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c36 k20
    rcases f (d 24) with c24|c24|c24
    rcases f (d 29) with c29|c29|c29
    exact X c24 c29 k40
    exact X c6 c29 k11
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k36
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c21 c35 k38
    exact X c29 c35 k46
    exact X c21 c25 k37
    exact X c8 c24 k18
    exact X c17 c24 k29
    exact X c8 c25 k19
    exact X c36 c44 k52
    exact X c17 c36 k30
    exact X c20 c44 k35
    exact X c19 c28 k32
    exact X c7 c19 k15
    exact X c16 c28 k26
    exact X c7 c16 k14
    exact X c20 c28 k34
    exact X c6 c22 k10
    exact X c11 c22 k22
    exact X c13 c27 k25
    exact X c27 c41 k45
    exact X c6 c31 k12
    exact X c25 c31 k42
    exact X c6 c20 k9
    exact X c2 c13 k5
    rcases f (d 33) with c33|c33|c33
    exact X c1 c33 k4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 20) with c20|c20|c20
    rcases f (d 44) with c44|c44|c44
    exact X c20 c44 k35
    exact X c33 c44 k51
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    rcases f (d 6) with c6|c6|c6
    exact X c6 c20 k9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 41) with c41|c41|c41
    rcases f (d 27) with c27|c27|c27
    exact X c27 c41 k45
    exact X c13 c27 k25
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 40) with c40|c40|c40
    rcases f (d 7) with c7|c7|c7
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    exact X c16 c38 k27
    rcases f (d 11) with c11|c11|c11
    exact X c11 c31 k23
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    exact X c19 c28 k32
    exact X c16 c28 k26
    exact X c19 c44 k33
    exact X c11 c16 k21
    rcases f (d 19) with c19|c19|c19
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c7 c19 k15
    exact X c19 c44 k33
    exact X c7 c27 k16
    exact X c38 c40 k53
    exact X c25 c40 k43
    exact X c27 c38 k44
    exact X c6 c41 k13
    exact X c2 c41 k8
    exact X c6 c31 k12
    exact X c25 c31 k42
    rcases f (d 17) with c17|c17|c17
    rcases f (d 19) with c19|c19|c19
    exact X c17 c19 k28
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    exact X c19 c28 k32
    rcases f (d 7) with c7|c7|c7
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    rcases f (d 27) with c27|c27|c27
    exact X c7 c27 k16
    exact X c13 c27 k25
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    exact X c27 c38 k44
    exact X c16 c28 k26
    exact X c7 c19 k15
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 45) with c45|c45|c45
    exact X c17 c45 k31
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    exact X c7 c27 k16
    exact X c19 c44 k33
    exact X c17 c36 k30
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    rcases f (d 45) with c45|c45|c45
    exact X c29 c45 k47
    rcases f (d 41) with c41|c41|c41
    rcases f (d 27) with c27|c27|c27
    exact X c27 c41 k45
    exact X c13 c27 k25
    rcases f (d 7) with c7|c7|c7
    rcases f (d 19) with c19|c19|c19
    exact X c7 c19 k15
    rcases f (d 28) with c28|c28|c28
    exact X c20 c28 k34
    exact X c19 c28 k32
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    exact X c27 c38 k44
    exact X c16 c28 k26
    exact X c17 c19 k28
    exact X c7 c45 k17
    exact X c7 c27 k16
    exact X c41 c45 k54
    exact X c2 c41 k8
    exact X c17 c45 k31
    exact X c24 c29 k40
    exact X c6 c29 k11
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c36 c44 k52
    rcases f (d 6) with c6|c6|c6
    rcases f (d 31) with c31|c31|c31
    exact X c6 c31 k12
    rcases f (d 41) with c41|c41|c41
    exact X c6 c41 k13
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c38 c40 k53
    rcases f (d 16) with c16|c16|c16
    exact X c11 c16 k21
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 45) with c45|c45|c45
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c16 c38 k27
    exact X c25 c40 k43
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    exact X c6 c22 k10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 7) with c7|c7|c7
    exact X c7 c16 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c7 c19 k15
    exact X c19 c28 k32
    rcases f (d 27) with c27|c27|c27
    rcases f (d 45) with c45|c45|c45
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c7 c27 k16
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 27) with c27|c27|c27
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    exact X c7 c16 k14
    rcases f (d 45) with c45|c45|c45
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    rcases f (d 24) with c24|c24|c24
    exact X c8 c24 k18
    rcases f (d 29) with c29|c29|c29
    exact X c6 c29 k11
    exact X c24 c29 k40
    rcases f (d 21) with c21|c21|c21
    rcases f (d 35) with c35|c35|c35
    exact X c21 c35 k38
    exact X c31 c35 k50
    exact X c29 c35 k46
    exact X c21 c24 k36
    exact X c21 c25 k37
    exact X c17 c24 k29
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c13 c27 k25
    exact X c27 c38 k44
    exact X c11 c16 k21
    exact X c11 c22 k22
    exact X c2 c41 k8
    exact X c25 c31 k42
    exact X c6 c20 k9
    rcases f (d 27) with c27|c27|c27
    rcases f (d 41) with c41|c41|c41
    exact X c27 c41 k45
    rcases f (d 7) with c7|c7|c7
    exact X c7 c27 k16
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    rcases f (d 28) with c28|c28|c28
    rcases f (d 19) with c19|c19|c19
    exact X c19 c28 k32
    exact X c7 c19 k15
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 44) with c44|c44|c44
    rcases f (d 22) with c22|c22|c22
    exact X c22 c28 k39
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    exact X c38 c40 k53
    exact X c25 c40 k43
    exact X c11 c22 k22
    exact X c11 c16 k21
    exact X c6 c22 k10
    exact X c20 c44 k35
    exact X c19 c44 k33
    exact X c16 c38 k27
    exact X c20 c28 k34
    exact X c16 c28 k26
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 11) with c11|c11|c11
    exact X c11 c16 k21
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 35) with c35|c35|c35
    exact X c31 c35 k50
    exact X c29 c35 k46
    rcases f (d 40) with c40|c40|c40
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c11 c40 k24
    exact X c25 c40 k43
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c24 c29 k40
    exact X c17 c24 k29
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    exact X c16 c38 k27
    rcases f (d 11) with c11|c11|c11
    rcases f (d 31) with c31|c31|c31
    exact X c11 c31 k23
    rcases f (d 22) with c22|c22|c22
    exact X c11 c22 k22
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k24
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c25 c40 k43
    exact X c6 c22 k10
    exact X c6 c31 k12
    exact X c11 c16 k21
    rcases f (d 17) with c17|c17|c17
    exact X c17 c45 k31
    rcases f (d 19) with c19|c19|c19
    rcases f (d 28) with c28|c28|c28
    exact X c19 c28 k32
    exact X c16 c28 k26
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    exact X c17 c36 k30
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    exact X c36 c44 k52
    exact X c17 c19 k28
    exact X c7 c19 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c17 c36 k30
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c7 c16 k14
    exact X c6 c29 k11
    exact X c41 c45 k54
    exact X c7 c45 k17
    exact X c2 c41 k8
    exact X c13 c27 k25
    rcases f (d 38) with c38|c38|c38
    exact X c0 c38 k1
    rcases f (d 40) with c40|c40|c40
    rcases f (d 7) with c7|c7|c7
    rcases f (d 16) with c16|c16|c16
    exact X c7 c16 k14
    exact X c16 c38 k27
    rcases f (d 11) with c11|c11|c11
    exact X c11 c40 k24
    rcases f (d 28) with c28|c28|c28
    rcases f (d 22) with c22|c22|c22
    exact X c22 c28 k39
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c20 c28 k34
    exact X c16 c28 k26
    exact X c11 c16 k21
    rcases f (d 11) with c11|c11|c11
    exact X c11 c40 k24
    rcases f (d 31) with c31|c31|c31
    rcases f (d 22) with c22|c22|c22
    rcases f (d 28) with c28|c28|c28
    exact X c22 c28 k39
    exact X c20 c28 k34
    rcases f (d 16) with c16|c16|c16
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    exact X c16 c28 k26
    exact X c11 c22 k22
    exact X c6 c22 k10
    exact X c11 c31 k23
    exact X c6 c31 k12
    rcases f (d 16) with c16|c16|c16
    rcases f (d 28) with c28|c28|c28
    exact X c16 c28 k26
    exact X c20 c28 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 44) with c44|c44|c44
    exact X c19 c44 k33
    exact X c20 c44 k35
    rcases f (d 36) with c36|c36|c36
    exact X c30 c36 k49
    rcases f (d 17) with c17|c17|c17
    exact X c17 c19 k28
    exact X c17 c36 k30
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c29 c45 k47
    rcases f (d 24) with c24|c24|c24
    rcases f (d 8) with c8|c8|c8
    exact X c8 c24 k18
    exact X c8 c36 k20
    exact X c8 c25 k19
    exact X c24 c29 k40
    exact X c17 c24 k29
    exact X c6 c29 k11
    exact X c7 c45 k17
    exact X c17 c45 k31
    exact X c36 c44 k52
    exact X c7 c19 k15
    exact X c19 c28 k32
    exact X c7 c16 k14
    exact X c11 c16 k21
    exact X c7 c27 k16
    exact X c38 c40 k53
    exact X c25 c40 k43
    exact X c27 c38 k44
    exact X c2 c20 k6
    exact X c30 c33 k48
    exact X c25 c30 k41
    exact X c2 c33 k7
    exact X c1 c13 k2
    exact X c1 c25 k3
  have e2 : c 0 = c 47 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27614_aux.perm (c 0) (c 14) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 0 ≠ d 14 := by rw [hd, hd]; exact fun e => h1 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k1 : d 0 ≠ d 37 := by rw [hd, hd]; exact fun e => h2 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k2 : d 0 ≠ d 43 := by rw [hd, hd]; exact fun e => h4 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k3 : d 3 ≠ d 15 := by rw [hd, hd]; exact fun e => h14 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k4 : d 3 ≠ d 34 := by rw [hd, hd]; exact fun e => h17 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k5 : d 3 ≠ d 43 := by rw [hd, hd]; exact fun e => h18 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k6 : d 3 ≠ d 47 := by rw [hd, hd]; exact fun e => h19 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k7 : d 4 ≠ d 10 := by rw [hd, hd]; exact fun e => h20 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k8 : d 4 ≠ d 39 := by rw [hd, hd]; exact fun e => h21 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k9 : d 4 ≠ d 46 := by rw [hd, hd]; exact fun e => h23 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k10 : d 4 ≠ d 48 := by rw [hd, hd]; exact fun e => h24 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k11 : d 5 ≠ d 15 := by rw [hd, hd]; exact fun e => h25 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k12 : d 5 ≠ d 18 := by rw [hd, hd]; exact fun e => h26 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k13 : d 5 ≠ d 50 := by rw [hd, hd]; exact fun e => h28 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k14 : d 9 ≠ d 15 := by rw [hd, hd]; exact fun e => h41 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k15 : d 9 ≠ d 34 := by rw [hd, hd]; exact fun e => h42 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k16 : d 9 ≠ d 50 := by rw [hd, hd]; exact fun e => h43 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k17 : d 10 ≠ d 23 := by rw [hd, hd]; exact fun e => h44 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k18 : d 10 ≠ d 26 := by rw [hd, hd]; exact fun e => h45 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k19 : d 10 ≠ d 42 := by rw [hd, hd]; exact fun e => h47 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k20 : d 14 ≠ d 32 := by rw [hd, hd]; exact fun e => h55 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k21 : d 14 ≠ d 50 := by rw [hd, hd]; exact fun e => h56 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k22 : d 15 ≠ d 46 := by rw [hd, hd]; exact fun e => h57 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k23 : d 18 ≠ d 46 := by rw [hd, hd]; exact fun e => h66 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k24 : d 18 ≠ d 48 := by rw [hd, hd]; exact fun e => h67 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k25 : d 18 ≠ d 49 := by rw [hd, hd]; exact fun e => h68 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k26 : d 23 ≠ d 34 := by rw [hd, hd]; exact fun e => h79 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k27 : d 23 ≠ d 43 := by rw [hd, hd]; exact fun e => h80 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k28 : d 23 ≠ d 48 := by rw [hd, hd]; exact fun e => h81 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k29 : d 26 ≠ d 39 := by rw [hd, hd]; exact fun e => h88 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k30 : d 26 ≠ d 50 := by rw [hd, hd]; exact fun e => h90 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k31 : d 32 ≠ d 43 := by rw [hd, hd]; exact fun e => h99 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k32 : d 32 ≠ d 48 := by rw [hd, hd]; exact fun e => h100 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k33 : d 32 ≠ d 49 := by rw [hd, hd]; exact fun e => h101 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k34 : d 34 ≠ d 42 := by rw [hd, hd]; exact fun e => h103 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k35 : d 37 ≠ d 39 := by rw [hd, hd]; exact fun e => h105 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k36 : d 37 ≠ d 50 := by rw [hd, hd]; exact fun e => h106 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k37 : d 39 ≠ d 47 := by rw [hd, hd]; exact fun e => h108 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k38 : d 42 ≠ d 50 := by rw [hd, hd]; exact fun e => h110 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k39 : d 46 ≠ d 47 := by rw [hd, hd]; exact fun e => h111 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k40 : d 49 ≠ d 50 := by rw [hd, hd]; exact fun e => h112 (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have k41 : d 0 ≠ d 47 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27614_aux.perm_inj _ _ _ _ h1 e)
    have c0 : d 0 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27614_aux.perm_p _ _
    have c14 : d 14 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27614_aux.perm_q _ _ h1
    rcases f (d 50) with c50|c50|c50
    rcases f (d 32) with c32|c32|c32
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 3) with c3|c3|c3
    rcases f (d 15) with c15|c15|c15
    exact X c3 c15 k3
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    exact X c5 c15 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    exact X c9 c15 k14
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 23) with c23|c23|c23
    exact X c10 c23 k17
    exact X c23 c34 k26
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    rcases f (d 4) with c4|c4|c4
    exact X c4 c10 k7
    exact X c4 c48 k10
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    exact X c15 c46 k22
    exact X c4 c46 k9
    exact X c18 c48 k24
    exact X c5 c18 k12
    exact X c23 c48 k28
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c10 c26 k18
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    exact X c15 c46 k22
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c39 c47 k37
    exact X c46 c47 k39
    exact X c26 c39 k29
    exact X c4 c10 k7
    rcases f (d 46) with c46|c46|c46
    rcases f (d 18) with c18|c18|c18
    exact X c18 c46 k23
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    exact X c18 c48 k24
    exact X c4 c48 k10
    exact X c5 c18 k12
    exact X c15 c46 k22
    exact X c4 c46 k9
    exact X c10 c42 k19
    exact X c9 c34 k15
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    exact X c9 c34 k15
    rcases f (d 23) with c23|c23|c23
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    exact X c10 c42 k19
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c26 c39 k29
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c46 c47 k39
    exact X c39 c47 k37
    exact X c15 c46 k22
    rcases f (d 46) with c46|c46|c46
    rcases f (d 18) with c18|c18|c18
    exact X c18 c46 k23
    exact X c5 c18 k12
    rcases f (d 48) with c48|c48|c48
    exact X c23 c48 k28
    exact X c4 c48 k10
    exact X c18 c48 k24
    exact X c4 c46 k9
    exact X c15 c46 k22
    exact X c4 c10 k7
    exact X c10 c26 k18
    exact X c34 c42 k34
    exact X c23 c43 k27
    exact X c23 c34 k26
    exact X c9 c15 k14
    exact X c5 c15 k11
    exact X c3 c43 k5
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    rcases f (d 15) with c15|c15|c15
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    exact X c46 c47 k39
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    exact X c10 c26 k18
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c10 c23 k17
    exact X c26 c39 k29
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    exact X c4 c48 k10
    rcases f (d 23) with c23|c23|c23
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    exact X c4 c10 k7
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c23 c48 k28
    exact X c4 c46 k9
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    exact X c5 c15 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    exact X c9 c15 k14
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    exact X c15 c46 k22
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    exact X c10 c26 k18
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c10 c23 k17
    exact X c26 c39 k29
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    exact X c4 c48 k10
    rcases f (d 23) with c23|c23|c23
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    exact X c4 c10 k7
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c23 c48 k28
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    exact X c18 c48 k24
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c10 c26 k18
    exact X c26 c39 k29
    exact X c4 c10 k7
    exact X c4 c48 k10
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c23 c48 k28
    exact X c5 c18 k12
    exact X c3 c15 k3
    exact X c3 c47 k6
    rcases f (d 3) with c3|c3|c3
    rcases f (d 15) with c15|c15|c15
    exact X c3 c15 k3
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    exact X c5 c15 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    exact X c9 c15 k14
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 23) with c23|c23|c23
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c10 c26 k18
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    exact X c15 c46 k22
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c39 c47 k37
    exact X c46 c47 k39
    exact X c26 c39 k29
    exact X c4 c10 k7
    rcases f (d 46) with c46|c46|c46
    rcases f (d 18) with c18|c18|c18
    exact X c18 c46 k23
    rcases f (d 48) with c48|c48|c48
    exact X c23 c48 k28
    exact X c18 c48 k24
    exact X c4 c48 k10
    exact X c5 c18 k12
    exact X c15 c46 k22
    exact X c4 c46 k9
    exact X c10 c42 k19
    exact X c23 c34 k26
    exact X c23 c43 k27
    exact X c9 c34 k15
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    exact X c9 c34 k15
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    rcases f (d 10) with c10|c10|c10
    rcases f (d 23) with c23|c23|c23
    exact X c10 c23 k17
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    exact X c23 c48 k28
    rcases f (d 4) with c4|c4|c4
    exact X c4 c10 k7
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    exact X c4 c46 k9
    exact X c15 c46 k22
    exact X c5 c18 k12
    exact X c18 c48 k24
    exact X c4 c48 k10
    exact X c23 c34 k26
    exact X c10 c42 k19
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c26 c39 k29
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c46 c47 k39
    exact X c39 c47 k37
    exact X c15 c46 k22
    rcases f (d 46) with c46|c46|c46
    rcases f (d 18) with c18|c18|c18
    exact X c18 c46 k23
    exact X c5 c18 k12
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    exact X c4 c48 k10
    exact X c18 c48 k24
    exact X c4 c46 k9
    exact X c15 c46 k22
    exact X c4 c10 k7
    exact X c10 c26 k18
    exact X c34 c42 k34
    exact X c9 c15 k14
    exact X c5 c15 k11
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    exact X c3 c47 k6
    rcases f (d 15) with c15|c15|c15
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c26 c39 k29
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c10 c23 k17
    exact X c23 c43 k27
    exact X c10 c26 k18
    exact X c39 c47 k37
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    rcases f (d 23) with c23|c23|c23
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c4 c10 k7
    exact X c23 c48 k28
    exact X c23 c43 k27
    exact X c4 c48 k10
    exact X c46 c47 k39
    exact X c3 c15 k3
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c26 c39 k29
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c10 c23 k17
    exact X c23 c43 k27
    exact X c10 c26 k18
    exact X c39 c47 k37
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 23) with c23|c23|c23
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c4 c10 k7
    exact X c23 c48 k28
    exact X c23 c43 k27
    exact X c4 c48 k10
    exact X c15 c46 k22
    exact X c5 c18 k12
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    exact X c10 c42 k19
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c26 c39 k29
    exact X c10 c26 k18
    exact X c39 c47 k37
    exact X c4 c48 k10
    exact X c4 c10 k7
    exact X c34 c42 k34
    exact X c23 c48 k28
    exact X c23 c43 k27
    exact X c18 c48 k24
    exact X c9 c15 k14
    exact X c5 c15 k11
    exact X c3 c43 k5
    exact X c14 c32 k20
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 49) with c49|c49|c49
    exact X c49 c50 k40
    rcases f (d 3) with c3|c3|c3
    rcases f (d 15) with c15|c15|c15
    exact X c3 c15 k3
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    exact X c5 c15 k11
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    exact X c15 c46 k22
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    exact X c9 c15 k14
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    exact X c10 c26 k18
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c26 c39 k29
    exact X c9 c34 k15
    exact X c4 c48 k10
    exact X c4 c46 k9
    exact X c32 c48 k32
    exact X c46 c47 k39
    exact X c18 c49 k25
    exact X c5 c18 k12
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    exact X c9 c34 k15
    rcases f (d 23) with c23|c23|c23
    rcases f (d 48) with c48|c48|c48
    exact X c23 c48 k28
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    exact X c10 c42 k19
    rcases f (d 4) with c4|c4|c4
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c46 c47 k39
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    exact X c26 c39 k29
    exact X c10 c26 k18
    exact X c39 c47 k37
    exact X c15 c46 k22
    exact X c4 c48 k10
    exact X c4 c10 k7
    exact X c34 c42 k34
    exact X c32 c48 k32
    exact X c23 c43 k27
    exact X c23 c34 k26
    exact X c9 c15 k14
    exact X c5 c15 k11
    exact X c3 c43 k5
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    rcases f (d 15) with c15|c15|c15
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    exact X c46 c47 k39
    rcases f (d 18) with c18|c18|c18
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    exact X c10 c26 k18
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c10 c23 k17
    exact X c26 c39 k29
    exact X c4 c48 k10
    exact X c4 c46 k9
    exact X c32 c48 k32
    exact X c18 c49 k25
    exact X c18 c46 k23
    rcases f (d 5) with c5|c5|c5
    exact X c5 c50 k13
    exact X c5 c15 k11
    rcases f (d 18) with c18|c18|c18
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    exact X c15 c46 k22
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c39 c47 k37
    rcases f (d 9) with c9|c9|c9
    exact X c9 c50 k16
    exact X c9 c15 k14
    rcases f (d 26) with c26|c26|c26
    exact X c26 c50 k30
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    exact X c10 c26 k18
    rcases f (d 23) with c23|c23|c23
    rcases f (d 34) with c34|c34|c34
    exact X c23 c34 k26
    rcases f (d 42) with c42|c42|c42
    exact X c42 c50 k38
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c3 c34 k4
    exact X c23 c43 k27
    exact X c10 c23 k17
    exact X c26 c39 k29
    exact X c4 c48 k10
    exact X c4 c46 k9
    exact X c32 c48 k32
    exact X c18 c49 k25
    exact X c5 c18 k12
    exact X c3 c15 k3
    exact X c3 c47 k6
    exact X c32 c49 k33
    exact X c32 c43 k31
    exact X c14 c50 k21
    rcases f (d 37) with c37|c37|c37
    exact X c0 c37 k1
    rcases f (d 32) with c32|c32|c32
    rcases f (d 49) with c49|c49|c49
    exact X c32 c49 k33
    rcases f (d 18) with c18|c18|c18
    rcases f (d 5) with c5|c5|c5
    exact X c5 c18 k12
    rcases f (d 15) with c15|c15|c15
    rcases f (d 9) with c9|c9|c9
    exact X c9 c15 k14
    rcases f (d 3) with c3|c3|c3
    exact X c3 c15 k3
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    exact X c3 c43 k5
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    exact X c3 c47 k6
    rcases f (d 39) with c39|c39|c39
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    rcases f (d 4) with c4|c4|c4
    exact X c4 c39 k8
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 23) with c23|c23|c23
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    exact X c10 c26 k18
    exact X c26 c50 k30
    exact X c4 c10 k7
    exact X c23 c48 k28
    exact X c23 c43 k27
    exact X c4 c48 k10
    exact X c46 c47 k39
    exact X c37 c39 k35
    exact X c39 c47 k37
    rcases f (d 34) with c34|c34|c34
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 23) with c23|c23|c23
    exact X c23 c34 k26
    exact X c23 c43 k27
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    exact X c46 c47 k39
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 4) with c4|c4|c4
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    rcases f (d 42) with c42|c42|c42
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c42 c50 k38
    exact X c10 c23 k17
    exact X c4 c48 k10
    exact X c4 c46 k9
    exact X c23 c48 k28
    exact X c3 c47 k6
    exact X c3 c43 k5
    exact X c9 c34 k15
    exact X c3 c34 k4
    exact X c9 c50 k16
    exact X c5 c15 k11
    rcases f (d 46) with c46|c46|c46
    exact X c18 c46 k23
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    exact X c46 c47 k39
    rcases f (d 39) with c39|c39|c39
    rcases f (d 4) with c4|c4|c4
    exact X c4 c39 k8
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    rcases f (d 10) with c10|c10|c10
    rcases f (d 23) with c23|c23|c23
    exact X c10 c23 k17
    exact X c23 c48 k28
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 3) with c3|c3|c3
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c23 c34 k26
    exact X c3 c43 k5
    exact X c3 c15 k3
    exact X c23 c43 k27
    exact X c10 c26 k18
    exact X c4 c10 k7
    exact X c26 c50 k30
    exact X c4 c48 k10
    exact X c37 c39 k35
    exact X c39 c47 k37
    exact X c15 c46 k22
    exact X c5 c50 k13
    exact X c18 c49 k25
    rcases f (d 48) with c48|c48|c48
    exact X c32 c48 k32
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c37 c39 k35
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    exact X c46 c47 k39
    exact X c39 c47 k37
    exact X c18 c46 k23
    exact X c4 c48 k10
    rcases f (d 39) with c39|c39|c39
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    rcases f (d 10) with c10|c10|c10
    rcases f (d 23) with c23|c23|c23
    exact X c10 c23 k17
    exact X c23 c48 k28
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 42) with c42|c42|c42
    exact X c10 c42 k19
    rcases f (d 34) with c34|c34|c34
    rcases f (d 3) with c3|c3|c3
    exact X c3 c34 k4
    exact X c3 c43 k5
    rcases f (d 47) with c47|c47|c47
    exact X c39 c47 k37
    rcases f (d 46) with c46|c46|c46
    rcases f (d 15) with c15|c15|c15
    exact X c15 c46 k22
    rcases f (d 9) with c9|c9|c9
    exact X c9 c34 k15
    exact X c9 c15 k14
    exact X c9 c50 k16
    exact X c3 c15 k3
    exact X c46 c47 k39
    exact X c4 c46 k9
    exact X c3 c47 k6
    exact X c34 c42 k34
    exact X c23 c34 k26
    exact X c42 c50 k38
    exact X c23 c43 k27
    exact X c10 c26 k18
    exact X c4 c10 k7
    exact X c26 c50 k30
    exact X c37 c39 k35
    exact X c4 c39 k8
    exact X c18 c48 k24
    exact X c49 c50 k40
    exact X c14 c32 k20
    rcases f (d 43) with c43|c43|c43
    exact X c0 c43 k2
    rcases f (d 3) with c3|c3|c3
    rcases f (d 15) with c15|c15|c15
    exact X c3 c15 k3
    rcases f (d 5) with c5|c5|c5
    rcases f (d 9) with c9|c9|c9
    rcases f (d 18) with c18|c18|c18
    exact X c5 c18 k12
    rcases f (d 48) with c48|c48|c48
    rcases f (d 23) with c23|c23|c23
    exact X c23 c48 k28
    exact X c23 c43 k27
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    rcases f (d 10) with c10|c10|c10
    exact X c10 c42 k19
    rcases f (d 4) with c4|c4|c4
    exact X c4 c48 k10
    exact X c4 c10 k7
    rcases f (d 39) with c39|c39|c39
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    exact X c10 c26 k18
    exact X c26 c50 k30
    exact X c37 c39 k35
    exact X c4 c39 k8
    exact X c10 c23 k17
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c23 c34 k26
    exact X c18 c48 k24
    exact X c32 c48 k32
    rcases f (d 46) with c46|c46|c46
    rcases f (d 4) with c4|c4|c4
    exact X c4 c46 k9
    rcases f (d 48) with c48|c48|c48
    rcases f (d 23) with c23|c23|c23
    exact X c23 c48 k28
    exact X c23 c43 k27
    rcases f (d 10) with c10|c10|c10
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c23 c34 k26
    exact X c4 c10 k7
    exact X c10 c23 k17
    exact X c4 c48 k10
    exact X c18 c48 k24
    rcases f (d 39) with c39|c39|c39
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    rcases f (d 10) with c10|c10|c10
    rcases f (d 23) with c23|c23|c23
    exact X c10 c23 k17
    exact X c23 c43 k27
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 42) with c42|c42|c42
    exact X c10 c42 k19
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c23 c34 k26
    exact X c10 c26 k18
    exact X c4 c10 k7
    exact X c26 c50 k30
    exact X c37 c39 k35
    exact X c4 c39 k8
    exact X c15 c46 k22
    exact X c18 c46 k23
    exact X c9 c15 k14
    exact X c9 c50 k16
    exact X c5 c15 k11
    exact X c5 c50 k13
    rcases f (d 23) with c23|c23|c23
    rcases f (d 48) with c48|c48|c48
    exact X c23 c48 k28
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c37 c39 k35
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c46 c47 k39
    exact X c39 c47 k37
    exact X c15 c46 k22
    exact X c4 c48 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c23 k17
    rcases f (d 39) with c39|c39|c39
    rcases f (d 26) with c26|c26|c26
    exact X c26 c39 k29
    exact X c10 c26 k18
    exact X c26 c50 k30
    exact X c37 c39 k35
    exact X c4 c39 k8
    exact X c4 c10 k7
    exact X c32 c48 k32
    exact X c23 c43 k27
    rcases f (d 34) with c34|c34|c34
    exact X c3 c34 k4
    rcases f (d 9) with c9|c9|c9
    rcases f (d 42) with c42|c42|c42
    rcases f (d 10) with c10|c10|c10
    exact X c10 c42 k19
    rcases f (d 26) with c26|c26|c26
    rcases f (d 39) with c39|c39|c39
    exact X c26 c39 k29
    exact X c37 c39 k35
    rcases f (d 4) with c4|c4|c4
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    rcases f (d 47) with c47|c47|c47
    exact X c3 c47 k6
    exact X c46 c47 k39
    exact X c39 c47 k37
    exact X c15 c46 k22
    exact X c4 c10 k7
    exact X c4 c39 k8
    exact X c10 c26 k18
    exact X c26 c50 k30
    exact X c10 c23 k17
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c9 c34 k15
    exact X c9 c15 k14
    exact X c23 c34 k26
    exact X c3 c43 k5
    rcases f (d 47) with c47|c47|c47
    exact X c0 c47 k41
    rcases f (d 15) with c15|c15|c15
    rcases f (d 46) with c46|c46|c46
    exact X c15 c46 k22
    exact X c46 c47 k39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c15 k11
    rcases f (d 18) with c18|c18|c18
    rcases f (d 48) with c48|c48|c48
    exact X c18 c48 k24
    rcases f (d 4) with c4|c4|c4
    rcases f (d 39) with c39|c39|c39
    exact X c4 c39 k8
    exact X c37 c39 k35
    rcases f (d 9) with c9|c9|c9
    exact X c9 c15 k14
    rcases f (d 34) with c34|c34|c34
    rcases f (d 23) with c23|c23|c23
    exact X c23 c34 k26
    exact X c23 c43 k27
    rcases f (d 10) with c10|c10|c10
    exact X c4 c10 k7
    rcases f (d 42) with c42|c42|c42
    exact X c34 c42 k34
    exact X c10 c42 k19
    exact X c42 c50 k38
    exact X c10 c23 k17
    exact X c9 c34 k15
    exact X c3 c34 k4
    exact X c9 c50 k16
    exact X c4 c48 k10
    exact X c4 c46 k9
    exact X c32 c48 k32
    exact X c5 c18 k12
    exact X c18 c46 k23
    exact X c5 c50 k13
    rcases f (d 5) with c5|c5|c5
    rcases f (d 9) with c9|c9|c9
    rcases f (d 34) with c34|c34|c34
    exact X c9 c34 k15
    rcases f (d 42) with c42|c42|c42
    rcases f (d 10) with c10|c10|c10
    exact X c10 c42 k19
    rcases f (d 26) with c26|c26|c26
    rcases f (d 39) with c39|c39|c39
    exact X c26 c39 k29
    exact X c37 c39 k35
    rcases f (d 4) with c4|c4|c4
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    exact X c15 c46 k22
    rcases f (d 18) with c18|c18|c18
    exact X c5 c18 k12
    rcases f (d 48) with c48|c48|c48
    exact X c4 c48 k10
    exact X c18 c48 k24
    exact X c32 c48 k32
    exact X c18 c46 k23
    exact X c4 c10 k7
    exact X c4 c39 k8
    exact X c10 c26 k18
    exact X c26 c50 k30
    rcases f (d 23) with c23|c23|c23
    rcases f (d 48) with c48|c48|c48
    exact X c23 c48 k28
    rcases f (d 4) with c4|c4|c4
    rcases f (d 18) with c18|c18|c18
    exact X c5 c18 k12
    exact X c18 c48 k24
    rcases f (d 46) with c46|c46|c46
    exact X c4 c46 k9
    exact X c15 c46 k22
    exact X c18 c46 k23
    exact X c4 c48 k10
    exact X c4 c10 k7
    exact X c32 c48 k32
    exact X c23 c34 k26
    exact X c10 c23 k17
    exact X c34 c42 k34
    exact X c42 c50 k38
    exact X c3 c34 k4
    exact X c9 c15 k14
    exact X c9 c50 k16
    exact X c5 c15 k11
    exact X c5 c50 k13
    exact X c3 c15 k3
    exact X c3 c47 k6
    exact X c32 c43 k31
    exact X c37 c50 k36
  exact h87 (e1.symm.trans e2)
