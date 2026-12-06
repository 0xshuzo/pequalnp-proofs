import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27536_aux

def perm (p q r : Fin 3) : Fin 3 := if r = p then 0 else if r = q then 1 else 2

theorem perm_inj : ∀ p q r s : Fin 3, p ≠ q → perm p q r = perm p q s → r = s := by decide

theorem perm_p : ∀ p q : Fin 3, perm p q p = 0 := by decide

theorem perm_q : ∀ p q : Fin 3, p ≠ q → perm p q q = 1 := by decide

end PEqualNP.Outside.L_lib_27536_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27536 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 13), (0, 24), (0, 36), (0, 43), (1, 12), (1, 20), (1, 26), (1, 44), (2, 9), (2, 16), (2, 31), (3, 13), (3, 30), (3, 36), (3, 44), (4, 8), (4, 14), (4, 40), (5, 12), (5, 13), (5, 25), (5, 44), (6, 9), (6, 25), (6, 31), (6, 35), (7, 14), (7, 19), (7, 22), (8, 19), (8, 22), (9, 18), (9, 27), (10, 19), (10, 29), (10, 30), (10, 36), (10, 38), (11, 18), (11, 27), (11, 34), (11, 37), (12, 18), (12, 37), (13, 32), (14, 40), (15, 16), (15, 21), (15, 23), (16, 27), (16, 29), (16, 34), (16, 39), (16, 42), (17, 20), (17, 30), (17, 33), (17, 44), (18, 25), (19, 22), (19, 28), (19, 38), (20, 24), (20, 35), (21, 29), (21, 36), (21, 43), (22, 39), (23, 34), (23, 37), (23, 43), (24, 26), (24, 32), (25, 32), (26, 37), (26, 43), (28, 38), (28, 40), (30, 41), (31, 33), (31, 42), (32, 35), (33, 35), (33, 41), (39, 41), (41, 42)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have T : ∀ {v a b e : Fin 3}, a = 0 → b = 1 → e = 2 → v ≠ a → v ≠ b → v ≠ e → False := by decide
  have U0 : ∀ {v a b : Fin 3}, a = 1 → b = 2 → v ≠ a → v ≠ b → v = 0 := by decide
  have U1 : ∀ {v a b : Fin 3}, a = 0 → b = 2 → v ≠ a → v ≠ b → v = 1 := by decide
  have U2 : ∀ {v a b : Fin 3}, a = 0 → b = 1 → v ≠ a → v ≠ b → v = 2 := by decide
  have h0 : c 0 ≠ c 13 := h (0, 13) (by simp)
  have h1 : c 0 ≠ c 24 := h (0, 24) (by simp)
  have h2 : c 0 ≠ c 36 := h (0, 36) (by simp)
  have h3 : c 0 ≠ c 43 := h (0, 43) (by simp)
  have h4 : c 1 ≠ c 12 := h (1, 12) (by simp)
  have h5 : c 1 ≠ c 20 := h (1, 20) (by simp)
  have h6 : c 1 ≠ c 26 := h (1, 26) (by simp)
  have h7 : c 1 ≠ c 44 := h (1, 44) (by simp)
  have h8 : c 2 ≠ c 9 := h (2, 9) (by simp)
  have h9 : c 2 ≠ c 16 := h (2, 16) (by simp)
  have h10 : c 2 ≠ c 31 := h (2, 31) (by simp)
  have h11 : c 3 ≠ c 13 := h (3, 13) (by simp)
  have h12 : c 3 ≠ c 30 := h (3, 30) (by simp)
  have h13 : c 3 ≠ c 36 := h (3, 36) (by simp)
  have h14 : c 3 ≠ c 44 := h (3, 44) (by simp)
  have h15 : c 4 ≠ c 8 := h (4, 8) (by simp)
  have h16 : c 4 ≠ c 14 := h (4, 14) (by simp)
  have h17 : c 4 ≠ c 40 := h (4, 40) (by simp)
  have h18 : c 5 ≠ c 12 := h (5, 12) (by simp)
  have h19 : c 5 ≠ c 13 := h (5, 13) (by simp)
  have h20 : c 5 ≠ c 25 := h (5, 25) (by simp)
  have h21 : c 5 ≠ c 44 := h (5, 44) (by simp)
  have h22 : c 6 ≠ c 9 := h (6, 9) (by simp)
  have h23 : c 6 ≠ c 25 := h (6, 25) (by simp)
  have h24 : c 6 ≠ c 31 := h (6, 31) (by simp)
  have h25 : c 6 ≠ c 35 := h (6, 35) (by simp)
  have h26 : c 7 ≠ c 14 := h (7, 14) (by simp)
  have h27 : c 7 ≠ c 19 := h (7, 19) (by simp)
  have h28 : c 7 ≠ c 22 := h (7, 22) (by simp)
  have h29 : c 8 ≠ c 19 := h (8, 19) (by simp)
  have h30 : c 8 ≠ c 22 := h (8, 22) (by simp)
  have h31 : c 9 ≠ c 18 := h (9, 18) (by simp)
  have h32 : c 9 ≠ c 27 := h (9, 27) (by simp)
  have h33 : c 10 ≠ c 19 := h (10, 19) (by simp)
  have h34 : c 10 ≠ c 29 := h (10, 29) (by simp)
  have h35 : c 10 ≠ c 30 := h (10, 30) (by simp)
  have h36 : c 10 ≠ c 36 := h (10, 36) (by simp)
  have h37 : c 10 ≠ c 38 := h (10, 38) (by simp)
  have h38 : c 11 ≠ c 18 := h (11, 18) (by simp)
  have h39 : c 11 ≠ c 27 := h (11, 27) (by simp)
  have h40 : c 11 ≠ c 34 := h (11, 34) (by simp)
  have h41 : c 11 ≠ c 37 := h (11, 37) (by simp)
  have h42 : c 12 ≠ c 18 := h (12, 18) (by simp)
  have h43 : c 12 ≠ c 37 := h (12, 37) (by simp)
  have h44 : c 13 ≠ c 32 := h (13, 32) (by simp)
  have h45 : c 14 ≠ c 40 := h (14, 40) (by simp)
  have h46 : c 15 ≠ c 16 := h (15, 16) (by simp)
  have h47 : c 15 ≠ c 21 := h (15, 21) (by simp)
  have h48 : c 15 ≠ c 23 := h (15, 23) (by simp)
  have h49 : c 16 ≠ c 27 := h (16, 27) (by simp)
  have h50 : c 16 ≠ c 29 := h (16, 29) (by simp)
  have h51 : c 16 ≠ c 34 := h (16, 34) (by simp)
  have h52 : c 16 ≠ c 39 := h (16, 39) (by simp)
  have h53 : c 16 ≠ c 42 := h (16, 42) (by simp)
  have h54 : c 17 ≠ c 20 := h (17, 20) (by simp)
  have h55 : c 17 ≠ c 30 := h (17, 30) (by simp)
  have h56 : c 17 ≠ c 33 := h (17, 33) (by simp)
  have h57 : c 17 ≠ c 44 := h (17, 44) (by simp)
  have h58 : c 18 ≠ c 25 := h (18, 25) (by simp)
  have h59 : c 19 ≠ c 22 := h (19, 22) (by simp)
  have h60 : c 19 ≠ c 28 := h (19, 28) (by simp)
  have h61 : c 19 ≠ c 38 := h (19, 38) (by simp)
  have h62 : c 20 ≠ c 24 := h (20, 24) (by simp)
  have h63 : c 20 ≠ c 35 := h (20, 35) (by simp)
  have h64 : c 21 ≠ c 29 := h (21, 29) (by simp)
  have h65 : c 21 ≠ c 36 := h (21, 36) (by simp)
  have h66 : c 21 ≠ c 43 := h (21, 43) (by simp)
  have h67 : c 22 ≠ c 39 := h (22, 39) (by simp)
  have h68 : c 23 ≠ c 34 := h (23, 34) (by simp)
  have h69 : c 23 ≠ c 37 := h (23, 37) (by simp)
  have h70 : c 23 ≠ c 43 := h (23, 43) (by simp)
  have h71 : c 24 ≠ c 26 := h (24, 26) (by simp)
  have h72 : c 24 ≠ c 32 := h (24, 32) (by simp)
  have h73 : c 25 ≠ c 32 := h (25, 32) (by simp)
  have h74 : c 26 ≠ c 37 := h (26, 37) (by simp)
  have h75 : c 26 ≠ c 43 := h (26, 43) (by simp)
  have h76 : c 28 ≠ c 38 := h (28, 38) (by simp)
  have h77 : c 28 ≠ c 40 := h (28, 40) (by simp)
  have h78 : c 30 ≠ c 41 := h (30, 41) (by simp)
  have h79 : c 31 ≠ c 33 := h (31, 33) (by simp)
  have h80 : c 31 ≠ c 42 := h (31, 42) (by simp)
  have h81 : c 32 ≠ c 35 := h (32, 35) (by simp)
  have h82 : c 33 ≠ c 35 := h (33, 35) (by simp)
  have h83 : c 33 ≠ c 41 := h (33, 41) (by simp)
  have h84 : c 39 ≠ c 41 := h (39, 41) (by simp)
  have h85 : c 41 ≠ c 42 := h (41, 42) (by simp)
  have e1 : c 10 = c 22 := by
   by_contra g
   obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27536_aux.perm (c 4) (c 8) (c v) := ⟨_, fun v => rfl⟩
   have k0 : d 4 ≠ d 8 := by rw [hd, hd]; exact fun e => h15 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k1 : d 4 ≠ d 14 := by rw [hd, hd]; exact fun e => h16 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k2 : d 4 ≠ d 40 := by rw [hd, hd]; exact fun e => h17 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k3 : d 7 ≠ d 14 := by rw [hd, hd]; exact fun e => h26 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k4 : d 7 ≠ d 19 := by rw [hd, hd]; exact fun e => h27 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k5 : d 7 ≠ d 22 := by rw [hd, hd]; exact fun e => h28 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k6 : d 8 ≠ d 19 := by rw [hd, hd]; exact fun e => h29 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k7 : d 8 ≠ d 22 := by rw [hd, hd]; exact fun e => h30 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k8 : d 10 ≠ d 19 := by rw [hd, hd]; exact fun e => h33 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k9 : d 10 ≠ d 38 := by rw [hd, hd]; exact fun e => h37 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k10 : d 14 ≠ d 40 := by rw [hd, hd]; exact fun e => h45 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k11 : d 19 ≠ d 22 := by rw [hd, hd]; exact fun e => h59 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k12 : d 19 ≠ d 28 := by rw [hd, hd]; exact fun e => h60 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k13 : d 19 ≠ d 38 := by rw [hd, hd]; exact fun e => h61 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k14 : d 28 ≠ d 38 := by rw [hd, hd]; exact fun e => h76 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k15 : d 28 ≠ d 40 := by rw [hd, hd]; exact fun e => h77 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have k16 : d 10 ≠ d 22 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h15 e)
   have gd : ∀ v, d v = 0 ∨ d v = 1 ∨ d v = 2 := fun v => f (d v)
   have c4 : d 4 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27536_aux.perm_p _ _
   have c8 : d 8 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27536_aux.perm_q _ _ h15
   rcases gd 19 with c19|c19|c19
   have c22 := U2 c19 c8 k11.symm k7.symm
   have c7 := U1 c19 c22 k4 k5
   have c10 := U1 c19 c22 k8 k16
   have c14 := U2 c4 c7 k1.symm k3.symm
   have c38 := U2 c19 c10 k13.symm k9.symm
   have c28 := U1 c19 c38 k12.symm k14
   exact T c4 c28 c14 k2.symm k15.symm k10.symm
   exact X c8 c19 k6
   have c22 := U0 c8 c19 k7.symm k11.symm
   have c7 := U1 c22 c19 k5 k4
   have c10 := U1 c22 c19 k16 k8
   have c14 := U2 c4 c7 k1.symm k3.symm
   have c38 := U0 c10 c19 k9.symm k13.symm
   have c28 := U1 c38 c19 k14 k12.symm
   exact T c4 c28 c14 k2.symm k15.symm k10.symm
  have e2 : c 10 = c 39 := by
   by_contra g
   obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27536_aux.perm (c 1) (c 20) (c v) := ⟨_, fun v => rfl⟩
   have k0 : d 1 ≠ d 20 := by rw [hd, hd]; exact fun e => h5 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k1 : d 0 ≠ d 13 := by rw [hd, hd]; exact fun e => h0 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k2 : d 0 ≠ d 24 := by rw [hd, hd]; exact fun e => h1 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k3 : d 0 ≠ d 36 := by rw [hd, hd]; exact fun e => h2 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k4 : d 0 ≠ d 43 := by rw [hd, hd]; exact fun e => h3 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k5 : d 1 ≠ d 12 := by rw [hd, hd]; exact fun e => h4 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k6 : d 1 ≠ d 26 := by rw [hd, hd]; exact fun e => h6 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k7 : d 1 ≠ d 44 := by rw [hd, hd]; exact fun e => h7 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k8 : d 2 ≠ d 9 := by rw [hd, hd]; exact fun e => h8 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k9 : d 2 ≠ d 16 := by rw [hd, hd]; exact fun e => h9 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k10 : d 2 ≠ d 31 := by rw [hd, hd]; exact fun e => h10 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k11 : d 3 ≠ d 13 := by rw [hd, hd]; exact fun e => h11 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k12 : d 3 ≠ d 30 := by rw [hd, hd]; exact fun e => h12 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k13 : d 3 ≠ d 36 := by rw [hd, hd]; exact fun e => h13 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k14 : d 3 ≠ d 44 := by rw [hd, hd]; exact fun e => h14 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k15 : d 5 ≠ d 12 := by rw [hd, hd]; exact fun e => h18 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k16 : d 5 ≠ d 13 := by rw [hd, hd]; exact fun e => h19 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k17 : d 5 ≠ d 25 := by rw [hd, hd]; exact fun e => h20 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k18 : d 5 ≠ d 44 := by rw [hd, hd]; exact fun e => h21 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k19 : d 6 ≠ d 9 := by rw [hd, hd]; exact fun e => h22 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k20 : d 6 ≠ d 25 := by rw [hd, hd]; exact fun e => h23 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k21 : d 6 ≠ d 31 := by rw [hd, hd]; exact fun e => h24 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k22 : d 6 ≠ d 35 := by rw [hd, hd]; exact fun e => h25 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k23 : d 9 ≠ d 18 := by rw [hd, hd]; exact fun e => h31 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k24 : d 9 ≠ d 27 := by rw [hd, hd]; exact fun e => h32 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k25 : d 10 ≠ d 29 := by rw [hd, hd]; exact fun e => h34 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k26 : d 10 ≠ d 30 := by rw [hd, hd]; exact fun e => h35 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k27 : d 10 ≠ d 36 := by rw [hd, hd]; exact fun e => h36 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k28 : d 11 ≠ d 18 := by rw [hd, hd]; exact fun e => h38 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k29 : d 11 ≠ d 27 := by rw [hd, hd]; exact fun e => h39 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k30 : d 11 ≠ d 34 := by rw [hd, hd]; exact fun e => h40 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k31 : d 11 ≠ d 37 := by rw [hd, hd]; exact fun e => h41 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k32 : d 12 ≠ d 18 := by rw [hd, hd]; exact fun e => h42 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k33 : d 12 ≠ d 37 := by rw [hd, hd]; exact fun e => h43 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k34 : d 13 ≠ d 32 := by rw [hd, hd]; exact fun e => h44 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k35 : d 15 ≠ d 16 := by rw [hd, hd]; exact fun e => h46 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k36 : d 15 ≠ d 21 := by rw [hd, hd]; exact fun e => h47 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k37 : d 15 ≠ d 23 := by rw [hd, hd]; exact fun e => h48 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k38 : d 16 ≠ d 27 := by rw [hd, hd]; exact fun e => h49 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k39 : d 16 ≠ d 29 := by rw [hd, hd]; exact fun e => h50 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k40 : d 16 ≠ d 34 := by rw [hd, hd]; exact fun e => h51 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k41 : d 16 ≠ d 39 := by rw [hd, hd]; exact fun e => h52 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k42 : d 16 ≠ d 42 := by rw [hd, hd]; exact fun e => h53 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k43 : d 17 ≠ d 20 := by rw [hd, hd]; exact fun e => h54 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k44 : d 17 ≠ d 30 := by rw [hd, hd]; exact fun e => h55 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k45 : d 17 ≠ d 33 := by rw [hd, hd]; exact fun e => h56 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k46 : d 17 ≠ d 44 := by rw [hd, hd]; exact fun e => h57 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k47 : d 18 ≠ d 25 := by rw [hd, hd]; exact fun e => h58 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k48 : d 20 ≠ d 24 := by rw [hd, hd]; exact fun e => h62 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k49 : d 20 ≠ d 35 := by rw [hd, hd]; exact fun e => h63 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k50 : d 21 ≠ d 29 := by rw [hd, hd]; exact fun e => h64 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k51 : d 21 ≠ d 36 := by rw [hd, hd]; exact fun e => h65 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k52 : d 21 ≠ d 43 := by rw [hd, hd]; exact fun e => h66 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k53 : d 23 ≠ d 34 := by rw [hd, hd]; exact fun e => h68 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k54 : d 23 ≠ d 37 := by rw [hd, hd]; exact fun e => h69 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k55 : d 23 ≠ d 43 := by rw [hd, hd]; exact fun e => h70 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k56 : d 24 ≠ d 26 := by rw [hd, hd]; exact fun e => h71 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k57 : d 24 ≠ d 32 := by rw [hd, hd]; exact fun e => h72 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k58 : d 25 ≠ d 32 := by rw [hd, hd]; exact fun e => h73 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k59 : d 26 ≠ d 37 := by rw [hd, hd]; exact fun e => h74 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k60 : d 26 ≠ d 43 := by rw [hd, hd]; exact fun e => h75 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k61 : d 30 ≠ d 41 := by rw [hd, hd]; exact fun e => h78 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k62 : d 31 ≠ d 33 := by rw [hd, hd]; exact fun e => h79 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k63 : d 31 ≠ d 42 := by rw [hd, hd]; exact fun e => h80 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k64 : d 32 ≠ d 35 := by rw [hd, hd]; exact fun e => h81 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k65 : d 33 ≠ d 35 := by rw [hd, hd]; exact fun e => h82 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k66 : d 33 ≠ d 41 := by rw [hd, hd]; exact fun e => h83 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k67 : d 39 ≠ d 41 := by rw [hd, hd]; exact fun e => h84 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k68 : d 41 ≠ d 42 := by rw [hd, hd]; exact fun e => h85 (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have k69 : d 10 ≠ d 39 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27536_aux.perm_inj _ _ _ _ h5 e)
   have gd : ∀ v, d v = 0 ∨ d v = 1 ∨ d v = 2 := fun v => f (d v)
   have c1 : d 1 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27536_aux.perm_p _ _
   have c20 : d 20 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27536_aux.perm_q _ _ h5
   rcases gd 12 with c12|c12|c12
   exact X c1 c12 k5
   rcases gd 5 with c5|c5|c5
   rcases gd 13 with c13|c13|c13
   exact X c5 c13 k16
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U0 c13 c24 k34.symm k57.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   rcases gd 3 with c3|c3|c3
   rcases gd 6 with c6|c6|c6
   rcases gd 9 with c9|c9|c9
   exact X c6 c9 k19
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c27 k29
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c18 := U0 c9 c11 k23.symm k28.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 21 with c21|c21|c21
   rcases gd 23 with c23|c23|c23
   have c37 := U2 c23 c12 k54.symm k33.symm
   rcases gd 11 with c11|c11|c11
   have c18 := U2 c11 c9 k28.symm k23.symm
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c25 := U1 c5 c18 k17.symm k47.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c27 k38
   have c34 := U2 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   exact X c11 c37 k31
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c43 k52
   exact X c10 c30 k26
   have c36 := U1 c0 c10 k3.symm k27.symm
   have c21 := U0 c36 c43 k51 k52
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c27 c34 k29 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c18 := U0 c12 c9 k32.symm k23.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c27 := U0 c16 c9 k38.symm k24.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   have c18 := U0 c12 c25 k32.symm k47
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c27 := U0 c16 c9 k38.symm k24.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c6 c35 k22
   exact X c3 c13 k11
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c44 := U1 c1 c3 k7.symm k14.symm
   rcases gd 6 with c6|c6|c6
   rcases gd 9 with c9|c9|c9
   exact X c6 c9 k19
   rcases gd 10 with c10|c10|c10
   have c30 := U1 c10 c3 k26.symm k12.symm
   rcases gd 23 with c23|c23|c23
   have c37 := U2 c23 c12 k54.symm k33.symm
   rcases gd 11 with c11|c11|c11
   have c18 := U2 c11 c9 k28.symm k23.symm
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c25 := U1 c5 c18 k17.symm k47.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c27 k38
   have c34 := U2 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   exact X c11 c37 k31
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   exact X c10 c36 k27
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c41 := U2 c33 c39 k66.symm k67.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c27 c34 k29 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c18 := U0 c12 c9 k32.symm k23.symm
   rcases gd 10 with c10|c10|c10
   have c30 := U1 c10 c3 k26.symm k12.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c15 := U2 c21 c16 k36 k35
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c31 := U2 c6 c2 k21.symm k10.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c43 k53 k55
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c16 c29 k39
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   have c18 := U0 c12 c25 k32.symm k47
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 10 with c10|c10|c10
   have c30 := U1 c10 c3 k26.symm k12.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c15 := U2 c21 c16 k36 k35
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c43 k53 k55
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c16 c29 k39
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c6 c35 k22
   exact X c0 c13 k1
   have c24 := U0 c20 c0 k48.symm k2.symm
   have c32 := U2 c24 c13 k57.symm k34.symm
   have c25 := U1 c5 c32 k17.symm k58
   have c35 := U0 c20 c32 k49.symm k64.symm
   have c6 := U2 c35 c25 k22 k20
   rcases gd 3 with c3|c3|c3
   have c36 := U1 c3 c0 k13.symm k3.symm
   rcases gd 9 with c9|c9|c9
   have c18 := U2 c9 c12 k23.symm k32.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c29 := U1 c10 c21 k25.symm k50.symm
   have c16 := U2 c15 c29 k35.symm k39
   exact T c11 c23 c16 k30.symm k53.symm k40.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 17 with c17|c17|c17
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c36 k51
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c17 c20 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c36 k51
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c2 := U2 c9 c16 k8 k9
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c34 := U2 c11 c23 k30.symm k53.symm
   have c16 := U1 c15 c34 k35.symm k40
   have c2 := U2 c9 c16 k8 k9
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U1 c23 c0 k55.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c15 := U2 c16 c23 k35 k37
   exact T c43 c29 c15 k52 k50 k36.symm
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U2 c29 c36 k50 k51
   have c15 := U0 c16 c21 k35 k36
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   rcases gd 10 with c10|c10|c10
   rcases gd 17 with c17|c17|c17
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c12 c26 k33.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c37 c27 k31 k29
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c15 c16 k35
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c33 := U2 c17 c31 k45.symm k62.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c33 := U2 c17 c31 k45.symm k62.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c17 c20 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c2 := U2 c31 c9 k10 k8
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   exact T c16 c23 c21 k35 k37 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c36 k51
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c37 := U2 c23 c12 k54.symm k33.symm
   exact T c1 c43 c37 k6.symm k60 k59
   exact X c2 c16 k9
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c12 c26 k33.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c37 c27 k31 k29
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c15 c16 k35
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   rcases gd 31 with c31|c31|c31
   have c2 := U2 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c29 := U1 c16 c10 k39.symm k25.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   have c15 := U0 c16 c21 k35 k36
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c2 c16 k9
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   have c39 := U1 c41 c10 k67 k69.symm
   have c42 := U2 c41 c31 k68.symm k63.symm
   have c16 := U0 c39 c42 k41 k42
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c2 := U2 c16 c9 k9 k8
   have c29 := U1 c16 c10 k39.symm k25.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c6 c31 k21
   exact X c6 c9 k19
   exact X c3 c13 k11
   have c44 := U1 c1 c3 k7.symm k14.symm
   rcases gd 9 with c9|c9|c9
   have c18 := U2 c9 c12 k23.symm k32.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c23 := U1 c43 c37 k55 k54
   have c34 := U2 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c23 k35 k37
   have c21 := U1 c43 c15 k52 k36.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c36 := U0 c21 c0 k51.symm k3.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   have c2 := U2 c9 c16 k8 k9
   have c27 := U2 c9 c16 k24.symm k38.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c36 := U0 c21 c0 k51.symm k3.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 33 with c33|c33|c33
   exact X c33 c35 k65
   have c41 := U2 c39 c33 k67.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   have c29 := U0 c16 c21 k39.symm k50.symm
   have c15 := U0 c16 c21 k35 k36
   rcases gd 10 with c10|c10|c10
   exact X c10 c29 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 33 with c33|c33|c33
   exact X c33 c35 k65
   have c41 := U2 c39 c33 k67.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c16 c34 k40
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U1 c23 c0 k55.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c15 := U2 c16 c23 k35 k37
   have c21 := U1 c43 c15 k52 k36.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c36 := U0 c21 c0 k51.symm k3.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c36 := U1 c10 c0 k27.symm k3.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c3 c30 k12
   exact X c16 c27 k38
   exact X c11 c18 k28
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c42 := U1 c31 c41 k63.symm k68.symm
   have c16 := U0 c42 c2 k42 k9.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c39 := U1 c16 c41 k41.symm k67
   have c10 := U2 c30 c39 k26 k69
   have c29 := U1 c16 c10 k39.symm k25.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c29 k52 k50
   have c23 := U1 c43 c37 k55 k54
   exact T c16 c23 c21 k35 k37 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   rcases gd 10 with c10|c10|c10
   have c36 := U1 c10 c0 k27.symm k3.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c12 c26 k33.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c37 c27 k31 k29
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c15 c16 k35
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c10 c30 k26
   rcases gd 31 with c31|c31|c31
   have c2 := U2 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c29 k52 k50
   have c23 := U1 c43 c37 k55 k54
   exact T c16 c23 c21 k35 k37 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c2 c16 k9
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   have c39 := U1 c41 c10 k67 k69.symm
   have c42 := U2 c41 c31 k68.symm k63.symm
   have c16 := U0 c39 c42 k41 k42
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c2 := U2 c16 c9 k9 k8
   have c17 := U0 c20 c33 k43 k45
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c29 k52 k50
   have c23 := U1 c43 c37 k55 k54
   exact T c16 c23 c21 k35 k37 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c6 c31 k21
   exact X c3 c30 k12
   exact X c6 c9 k19
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   rcases gd 3 with c3|c3|c3
   rcases gd 17 with c17|c17|c17
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   rcases gd 21 with c21|c21|c21
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c29 := U1 c21 c16 k50.symm k39.symm
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c15 := U0 c21 c16 k36 k35
   have c23 := U1 c15 c43 k37.symm k55
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c34 := U0 c23 c16 k53.symm k40.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c21 c43 k52
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c11 := U1 c27 c18 k29 k28
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c43 k52
   have c27 := U0 c9 c11 k24.symm k29.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c2 := U0 c9 c16 k8 k9
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c2 := U2 c31 c9 k10 k8
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c43 k50 k52
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c43 k50 k52
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   rcases gd 11 with c11|c11|c11
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c37 := U2 c11 c12 k31.symm k33.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c34 := U2 c11 c16 k30.symm k40.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c27 k38
   rcases gd 21 with c21|c21|c21
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c43 k52
   exact X c11 c18 k28
   exact X c10 c30 k26
   have c36 := U1 c0 c10 k3.symm k27.symm
   have c21 := U0 c36 c43 k51 k52
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c18 c27 k28 k29
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 6 with c6|c6|c6
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c33 := U1 c35 c17 k65 k45.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c2 := U1 c16 c9 k9 k8
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c43 k53 k55
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c16 c29 k39
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c37 := U2 c23 c12 k54.symm k33.symm
   have c11 := U0 c34 c37 k30 k31
   have c18 := U2 c11 c12 k28.symm k32.symm
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c27 := U1 c11 c16 k29.symm k38.symm
   have c9 := U0 c27 c18 k24 k23
   have c6 := U2 c9 c25 k19 k20
   have c35 := U0 c20 c6 k49.symm k22.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c36 := U2 c0 c3 k3.symm k13.symm
   have c44 := U2 c1 c3 k7.symm k14.symm
   have c17 := U0 c20 c44 k43 k46
   have c30 := U2 c17 c3 k44.symm k12.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c39 := U1 c41 c16 k67 k41.symm
   have c10 := U0 c39 c30 k69 k26
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c43 k53 k55
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c16 c42 k42
   have c39 := U1 c41 c16 k67 k41.symm
   have c10 := U0 c39 c30 k69 k26
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c11 := U1 c27 c18 k29 k28
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c3 c13 k11
   rcases gd 3 with c3|c3|c3
   have c36 := U2 c3 c0 k13.symm k3.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 17 with c17|c17|c17
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   have c24 := U2 c32 c0 k57 k2.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c11 := U1 c27 c18 k29 k28
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c15 := U1 c21 c16 k36 k35
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U2 c34 c15 k53 k37.symm
   exact T c21 c0 c23 k52.symm k4.symm k55.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c2 := U0 c9 c16 k8 k9
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c31 := U2 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c2 := U0 c16 c9 k9 k8
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c24 := U2 c32 c0 k57 k2.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   rcases gd 11 with c11|c11|c11
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c37 := U2 c11 c12 k31.symm k33.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c34 := U2 c11 c16 k30.symm k40.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c27 k38
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c11 c18 k28
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c15 := U1 c16 c23 k35 k37
   exact T c43 c15 c29 k52 k36.symm k50
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c21 := U1 c29 c36 k50 k51
   have c15 := U0 c21 c16 k36 k35
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c29 := U2 c21 c10 k50.symm k25.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c24 := U2 c32 c0 k57 k2.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   have c44 := U2 c1 c3 k7.symm k14.symm
   have c17 := U0 c20 c44 k43 k46
   have c30 := U2 c17 c3 k44.symm k12.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U2 c10 c0 k27.symm k3.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c21 := U1 c43 c36 k52 k51
   exact T c16 c21 c23 k35 k36 k37
   exact X c16 c42 k42
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c24 := U2 c32 c0 k57 k2.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c11 := U1 c27 c18 k29 k28
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c15 := U1 c21 c16 k36 k35
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U2 c34 c15 k53 k37.symm
   exact T c21 c0 c23 k52.symm k4.symm k55.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c21 := U1 c43 c29 k52 k50
   exact T c16 c21 c23 k35 k36 k37
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c25 := U1 c5 c18 k17.symm k47.symm
   have c32 := U0 c25 c13 k58.symm k34.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c9 := U1 c6 c18 k19.symm k23
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c24 := U2 c32 c0 k57 k2.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   exact X c3 c13 k11
   exact X c0 c13 k1
   exact X c5 c12 k15
   have c44 := U1 c1 c5 k7.symm k18.symm
   rcases gd 3 with c3|c3|c3
   have c13 := U1 c3 c5 k11.symm k16.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U0 c13 c24 k34.symm k57.symm
   have c25 := U1 c32 c5 k58 k17.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c6 := U0 c25 c35 k20 k22
   have c43 := U2 c0 c26 k4.symm k60.symm
   rcases gd 9 with c9|c9|c9
   exact X c6 c9 k19
   rcases gd 21 with c21|c21|c21
   rcases gd 23 with c23|c23|c23
   have c37 := U2 c23 c12 k54.symm k33.symm
   rcases gd 11 with c11|c11|c11
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c18 := U2 c11 c9 k28.symm k23.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c29 := U2 c21 c16 k50.symm k39.symm
   have c15 := U2 c21 c16 k36 k35
   have c34 := U2 c11 c16 k30.symm k40.symm
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 31 with c31|c31|c31
   exact X c6 c31 k21
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U1 c42 c39 k68 k67.symm
   have c30 := U2 c3 c41 k12.symm k61
   have c17 := U0 c20 c30 k43 k44
   exact T c17 c41 c31 k45.symm k66 k62.symm
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c29 k25
   exact X c16 c27 k38
   have c34 := U2 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c29 := U2 c21 c16 k50.symm k39.symm
   have c15 := U2 c21 c16 k36 k35
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 31 with c31|c31|c31
   exact X c6 c31 k21
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U1 c42 c39 k68 k67.symm
   have c30 := U2 c3 c41 k12.symm k61
   have c17 := U0 c20 c30 k43 k44
   exact T c17 c41 c31 k45.symm k66 k62.symm
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c29 k25
   exact X c16 c34 k40
   exact X c11 c37 k31
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c29 := U2 c21 c16 k50.symm k39.symm
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 31 with c31|c31|c31
   exact X c6 c31 k21
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U1 c42 c39 k68 k67.symm
   have c30 := U2 c3 c41 k12.symm k61
   have c17 := U0 c20 c30 k43 k44
   exact T c17 c41 c31 k45.symm k66 k62.symm
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c29 k25
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c15 := U2 c16 c21 k35 k36
   have c17 := U2 c33 c20 k45 k43
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c16 k53.symm k40.symm
   have c37 := U2 c23 c12 k54.symm k33.symm
   have c15 := U2 c23 c16 k37 k35
   rcases gd 31 with c31|c31|c31
   exact X c6 c31 k21
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U1 c42 c39 k68 k67.symm
   have c30 := U2 c3 c41 k12.symm k61
   have c17 := U0 c20 c30 k43 k44
   exact T c17 c41 c31 k45.symm k66 k62.symm
   rcases gd 31 with c31|c31|c31
   exact X c6 c31 k21
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U1 c42 c39 k68 k67.symm
   have c30 := U2 c3 c41 k12.symm k61
   have c17 := U0 c20 c30 k43 k44
   exact T c17 c41 c31 k45.symm k66 k62.symm
   exact X c23 c43 k55
   exact X c16 c29 k39
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   exact X c21 c43 k52
   have c18 := U0 c12 c9 k32.symm k23.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c15 := U2 c21 c16 k36 k35
   have c29 := U2 c21 c16 k50.symm k39.symm
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 33 with c33|c33|c33
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c33 c35 k65
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c29 k25
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   rcases gd 23 with c23|c23|c23
   have c15 := U2 c23 c16 k37 k35
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 33 with c33|c33|c33
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c33 c35 k65
   rcases gd 33 with c33|c33|c33
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c33 c35 k65
   exact X c23 c43 k55
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   exact X c21 c43 k52
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c23 := U1 c34 c43 k53 k55
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c27 := U0 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c29 := U2 c21 c16 k50.symm k39.symm
   have c15 := U2 c21 c16 k36 k35
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 33 with c33|c33|c33
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c33 c35 k65
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c29 k25
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 10 with c10|c10|c10
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   rcases gd 33 with c33|c33|c33
   have c41 := U1 c33 c39 k66.symm k67.symm
   have c17 := U2 c33 c20 k45 k43
   exact T c3 c41 c17 k12.symm k61 k44.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c33 c35 k65
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   exact X c21 c43 k52
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c0 c13 k1
   have c24 := U0 c20 c0 k48.symm k2.symm
   have c32 := U2 c24 c13 k57.symm k34.symm
   have c35 := U0 c20 c32 k49.symm k64.symm
   have c36 := U1 c3 c0 k13.symm k3.symm
   rcases gd 6 with c6|c6|c6
   exact X c6 c35 k22
   have c25 := U0 c6 c5 k20.symm k17.symm
   have c18 := U2 c25 c12 k47 k32.symm
   have c9 := U0 c6 c18 k19.symm k23
   rcases gd 10 with c10|c10|c10
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c29 := U1 c10 c21 k25.symm k50.symm
   have c16 := U2 c15 c29 k35.symm k39
   exact T c11 c23 c16 k30.symm k53.symm k40.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c36 k51
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c34 := U2 c11 c23 k30.symm k53.symm
   have c16 := U1 c15 c34 k35.symm k40
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U1 c23 c0 k55.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c15 := U2 c16 c23 k35 k37
   exact T c43 c29 c15 k52 k50 k36.symm
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U2 c29 c36 k50 k51
   have c15 := U0 c16 c21 k35 k36
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   rcases gd 9 with c9|c9|c9
   have c18 := U2 c9 c12 k23.symm k32.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c29 := U1 c10 c21 k25.symm k50.symm
   have c16 := U2 c15 c29 k35.symm k39
   exact T c11 c23 c16 k30.symm k53.symm k40.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c36 k51
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c2 := U2 c9 c16 k8 k9
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U0 c26 c0 k60.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   have c23 := U1 c43 c37 k55 k54
   have c15 := U0 c23 c21 k37 k36
   have c34 := U2 c11 c23 k30.symm k53.symm
   have c16 := U1 c15 c34 k35.symm k40
   have c2 := U2 c9 c16 k8 k9
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U1 c23 c0 k55.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c15 := U2 c16 c23 k35 k37
   exact T c43 c29 c15 k52 k50 k36.symm
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U2 c29 c36 k50 k51
   have c15 := U0 c16 c21 k35 k36
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   rcases gd 10 with c10|c10|c10
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c12 c26 k33.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c37 c27 k31 k29
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c15 c16 k35
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c18 := U2 c11 c9 k28.symm k23.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c12 c26 k33.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c37 c27 k31 k29
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c15 c16 k35
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   rcases gd 31 with c31|c31|c31
   have c2 := U2 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c29 := U1 c16 c10 k39.symm k25.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c18 := U2 c11 c9 k28.symm k23.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   have c15 := U0 c16 c21 k35 k36
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c2 c16 k9
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   have c39 := U1 c41 c10 k67 k69.symm
   have c42 := U2 c41 c31 k68.symm k63.symm
   have c16 := U0 c39 c42 k41 k42
   have c15 := U1 c16 c21 k35 k36
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c2 := U2 c16 c9 k9 k8
   have c17 := U0 c20 c33 k43 k45
   have c29 := U1 c16 c10 k39.symm k25.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c23 := U0 c15 c37 k37.symm k54
   have c18 := U2 c11 c9 k28.symm k23.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c11 c27 k29
   exact X c6 c31 k21
   exact X c6 c9 k19
   exact X c3 c44 k14
   rcases gd 18 with c18|c18|c18
   have c25 := U1 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c32 := U0 c25 c35 k58.symm k64
   have c24 := U2 c32 c20 k57 k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c13 := U1 c32 c3 k34 k11.symm
   have c0 := U0 c13 c24 k1 k2
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c21 := U0 c36 c43 k51 k52
   rcases gd 10 with c10|c10|c10
   have c30 := U1 c10 c3 k26.symm k12.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U2 c16 c11 k38.symm k29.symm
   have c9 := U1 c6 c27 k19.symm k24
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c27 := U2 c16 c11 k38.symm k29.symm
   have c9 := U1 c6 c27 k19.symm k24
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c36 k27
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c39 := U1 c16 c10 k41.symm k69.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c27 := U2 c16 c11 k38.symm k29.symm
   have c9 := U1 c6 c27 k19.symm k24
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c39 k66.symm k67.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c27 := U1 c16 c11 k38.symm k29.symm
   have c9 := U2 c6 c27 k19.symm k24
   have c2 := U1 c16 c9 k9 k8
   have c31 := U2 c6 c2 k21.symm k10.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c43 k53 k55
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c16 c29 k39
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c34 := U1 c23 c16 k53.symm k40.symm
   have c11 := U2 c18 c34 k28 k30
   exact T c23 c12 c11 k54.symm k33.symm k31.symm
   exact X c6 c25 k20
   have c9 := U1 c18 c6 k23 k19.symm
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U2 c35 c25 k64 k58.symm
   have c24 := U0 c20 c32 k48.symm k57
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c13 := U0 c0 c3 k1.symm k11.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c39 := U0 c10 c41 k69.symm k67
   have c16 := U1 c39 c2 k41 k9.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c29 := U0 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c15 := U0 c21 c16 k36 k35
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c43 := U0 c0 c21 k4.symm k52.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c15 := U0 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c37 := U0 c11 c23 k31.symm k54.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c15 := U0 c16 c21 k35 k36
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c42 := U1 c31 c41 k63.symm k68.symm
   have c16 := U0 c42 c2 k42 k9.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c41 k41.symm k67
   have c10 := U2 c30 c39 k26 k69
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U1 c10 c0 k27.symm k3.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c11 c26 k31.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c16 := U2 c34 c15 k40 k35.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c10 c30 k26
   rcases gd 31 with c31|c31|c31
   have c2 := U2 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c2 c16 k9
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   have c39 := U1 c41 c10 k67 k69.symm
   have c42 := U2 c41 c31 k68.symm k63.symm
   have c16 := U0 c39 c42 k41 k42
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c2 := U2 c16 c9 k9 k8
   have c17 := U0 c20 c33 k43 k45
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c6 c31 k21
   exact X c3 c30 k12
   have c37 := U0 c12 c11 k33.symm k31.symm
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c34 := U0 c16 c11 k40.symm k30.symm
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c36 := U1 c10 c0 k27.symm k3.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   exact T c34 c43 c15 k53 k55 k37.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c6 k62 k21.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c3 c30 k12
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c12 c18 k32
   rcases gd 9 with c9|c9|c9
   rcases gd 6 with c6|c6|c6
   exact X c6 c9 k19
   have c25 := U0 c6 c5 k20.symm k17.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c26 k55.symm k60.symm
   rcases gd 0 with c0|c0|c0
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c25 c13 k58.symm k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c21 := U1 c36 c43 k51 k52
   have c13 := U0 c0 c3 k1.symm k11.symm
   have c15 := U2 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c41 := U1 c30 c39 k61.symm k67.symm
   have c33 := U0 c41 c17 k66 k45.symm
   have c31 := U2 c33 c6 k62 k21.symm
   exact T c16 c41 c31 k42.symm k68.symm k63.symm
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c27 := U2 c9 c16 k24.symm k38.symm
   have c34 := U2 c11 c16 k30.symm k40.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c41 := U1 c30 c42 k61.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   exact T c30 c20 c33 k44 k43 k45
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c15 c16 k35
   exact X c0 c43 k4
   have c34 := U2 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   have c36 := U1 c21 c3 k51.symm k13.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c25 c13 k58.symm k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c21 c3 k51.symm k13.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c41 := U1 c30 c39 k61.symm k67.symm
   have c33 := U0 c41 c17 k66 k45.symm
   have c31 := U2 c33 c6 k62 k21.symm
   exact T c16 c41 c31 k42.symm k68.symm k63.symm
   exact X c15 c21 k36
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c27 := U2 c9 c16 k24.symm k38.symm
   rcases gd 30 with c30|c30|c30
   have c41 := U1 c30 c42 k61.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   exact T c30 c20 c33 k44 k43 k45
   have c41 := U0 c30 c42 k61.symm k68
   have c39 := U2 c41 c16 k67 k41.symm
   have c10 := U0 c30 c39 k26 k69
   have c36 := U1 c10 c3 k27.symm k13.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c25 c13 k58.symm k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   exact X c3 c30 k12
   exact X c16 c34 k40
   exact X c23 c37 k54
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 23 with c23|c23|c23
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U2 c23 c26 k55.symm k60.symm
   rcases gd 0 with c0|c0|c0
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c25 c13 k58.symm k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c21 := U1 c36 c43 k51 k52
   have c13 := U0 c0 c3 k1.symm k11.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c41 := U1 c30 c39 k61.symm k67.symm
   have c33 := U0 c41 c17 k66 k45.symm
   have c31 := U2 c33 c6 k62 k21.symm
   exact T c16 c41 c31 k42.symm k68.symm k63.symm
   exact X c0 c43 k4
   have c15 := U2 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   have c36 := U1 c21 c3 k51.symm k13.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c32 := U1 c25 c24 k58.symm k57.symm
   exact T c0 c32 c3 k1.symm k34 k11.symm
   have c36 := U0 c21 c3 k51.symm k13.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c41 := U1 c30 c39 k61.symm k67.symm
   have c33 := U0 c41 c17 k66 k45.symm
   have c31 := U2 c33 c6 k62 k21.symm
   exact T c16 c41 c31 k42.symm k68.symm k63.symm
   exact X c15 c21 k36
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c42 := U2 c31 c16 k63.symm k42.symm
   rcases gd 24 with c24|c24|c24
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c13 := U0 c0 c3 k1.symm k11.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c41 := U1 c30 c42 k61.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   exact T c30 c20 c33 k44 k43 k45
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   rcases gd 30 with c30|c30|c30
   have c41 := U1 c30 c42 k61.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   exact T c30 c20 c33 k44 k43 k45
   have c41 := U0 c30 c42 k61.symm k68
   have c39 := U2 c41 c16 k67 k41.symm
   have c10 := U0 c30 c39 k26 k69
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c36 := U1 c10 c0 k27.symm k3.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c3 c30 k12
   exact X c20 c24 k48
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U1 c25 c24 k58.symm k57.symm
   have c13 := U0 c32 c3 k34 k11.symm
   have c0 := U1 c13 c24 k1 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c41 := U1 c30 c42 k61.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   exact T c30 c20 c33 k44 k43 k45
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c33 := U2 c31 c41 k62.symm k66
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   have c35 := U0 c20 c6 k49.symm k22.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c26 k55.symm k60.symm
   rcases gd 0 with c0|c0|c0
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c21 := U1 c36 c43 k51 k52
   have c13 := U0 c0 c3 k1.symm k11.symm
   have c15 := U2 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   have c2 := U2 c9 c16 k8 k9
   have c27 := U2 c9 c16 k24.symm k38.symm
   have c34 := U2 c11 c16 k30.symm k40.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 33 with c33|c33|c33
   exact X c33 c35 k65
   have c41 := U2 c39 c33 k67.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c15 c16 k35
   exact X c0 c43 k4
   have c34 := U2 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   have c36 := U1 c21 c3 k51.symm k13.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c21 c3 k51.symm k13.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c15 c21 k36
   have c2 := U2 c9 c16 k8 k9
   have c27 := U2 c9 c16 k24.symm k38.symm
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U1 c10 c3 k27.symm k13.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c42 := U2 c41 c16 k68.symm k42.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c3 c30 k12
   exact X c16 c34 k40
   exact X c23 c37 k54
   have c27 := U2 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   rcases gd 23 with c23|c23|c23
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c43 := U2 c23 c26 k55.symm k60.symm
   rcases gd 0 with c0|c0|c0
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c21 := U1 c36 c43 k51 k52
   have c13 := U0 c0 c3 k1.symm k11.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c0 c43 k4
   have c15 := U2 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   have c36 := U1 c21 c3 k51.symm k13.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c32 := U1 c35 c24 k64 k57.symm
   exact T c0 c32 c3 k1.symm k34 k11.symm
   have c36 := U0 c21 c3 k51.symm k13.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c15 c21 k36
   exact X c23 c34 k53
   have c2 := U2 c9 c16 k8 k9
   rcases gd 24 with c24|c24|c24
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c13 := U0 c0 c3 k1.symm k11.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 33 with c33|c33|c33
   exact X c33 c35 k65
   have c41 := U2 c39 c33 k67.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c36 := U1 c10 c0 k27.symm k3.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c3 c30 k12
   exact X c20 c24 k48
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U1 c35 c24 k64 k57.symm
   have c13 := U0 c32 c3 k34 k11.symm
   have c0 := U1 c13 c24 k1 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c25 := U0 c32 c5 k58 k17.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 33 with c33|c33|c33
   exact X c33 c35 k65
   have c41 := U2 c39 c33 k67.symm k66.symm
   have c31 := U0 c33 c2 k62 k10.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c16 c27 k38
   exact X c11 c18 k28
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c25 := U1 c6 c5 k20.symm k17.symm
   have c32 := U0 c25 c35 k58.symm k64
   have c24 := U2 c32 c20 k57 k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c13 := U1 c32 c3 k34 k11.symm
   have c0 := U0 c13 c24 k1 k2
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c21 := U0 c36 c43 k51 k52
   rcases gd 10 with c10|c10|c10
   have c30 := U1 c10 c3 k26.symm k12.symm
   rcases gd 11 with c11|c11|c11
   have c27 := U2 c11 c9 k29.symm k24.symm
   have c37 := U2 c11 c12 k31.symm k33.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c15 := U2 c21 c16 k36 k35
   have c34 := U2 c11 c16 k30.symm k40.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c27 k38
   rcases gd 23 with c23|c23|c23
   have c34 := U2 c23 c11 k53.symm k30.symm
   have c37 := U2 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c34 k40
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   exact X c23 c43 k55
   exact X c11 c18 k28
   exact X c10 c36 k27
   have c29 := U1 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c41 := U2 c33 c39 k66.symm k67.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c11 := U1 c27 c18 k29 k28
   exact T c23 c11 c16 k53.symm k30.symm k40.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U2 c11 c12 k31.symm k33.symm
   have c26 := U1 c1 c37 k6.symm k59
   have c27 := U2 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c26 k55.symm k60.symm
   rcases gd 0 with c0|c0|c0
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c21 := U1 c36 c43 k51 k52
   have c13 := U0 c0 c3 k1.symm k11.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c0 c43 k4
   have c15 := U2 c16 c23 k35 k37
   have c34 := U2 c11 c23 k30.symm k53.symm
   rcases gd 21 with c21|c21|c21
   have c36 := U1 c21 c3 k51.symm k13.symm
   have c43 := U2 c21 c23 k52.symm k55.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   have c36 := U0 c21 c3 k51.symm k13.symm
   have c29 := U2 c16 c21 k39.symm k50.symm
   have c10 := U1 c36 c29 k27 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c16 c10 c41 k41.symm k69.symm k67
   exact X c15 c21 k36
   exact X c23 c37 k54
   have c34 := U2 c11 c16 k30.symm k40.symm
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U1 c10 c3 k27.symm k13.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U2 c21 c26 k52.symm k60.symm
   have c0 := U0 c36 c43 k3 k4
   have c13 := U1 c0 c3 k1.symm k11.symm
   have c32 := U2 c35 c13 k64 k34.symm
   exact T c0 c20 c32 k2.symm k48.symm k57
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c6 k62 k21.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c3 c30 k12
   exact X c16 c27 k38
   rcases gd 24 with c24|c24|c24
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c13 := U0 c0 c3 k1.symm k11.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c39 := U0 c10 c41 k69.symm k67
   have c16 := U1 c39 c2 k41 k9.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c29 := U0 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c15 := U0 c21 c16 k36 k35
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c43 := U0 c0 c21 k4.symm k52.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c15 := U0 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c37 := U0 c11 c23 k31.symm k54.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c15 := U0 c16 c21 k35 k36
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   rcases gd 30 with c30|c30|c30
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c42 := U1 c31 c41 k63.symm k68.symm
   have c16 := U0 c42 c2 k42 k9.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c41 k41.symm k67
   have c10 := U2 c30 c39 k26 k69
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U1 c10 c0 k27.symm k3.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c26 := U2 c1 c43 k6.symm k60
   have c37 := U0 c11 c26 k31.symm k59.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c16 := U2 c34 c15 k40 k35.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c10 c30 k26
   rcases gd 31 with c31|c31|c31
   have c2 := U2 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c39 := U1 c16 c10 k41.symm k69.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   exact X c2 c16 k9
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   have c39 := U1 c41 c10 k67 k69.symm
   have c42 := U2 c41 c31 k68.symm k63.symm
   have c16 := U0 c39 c42 k41 k42
   have c29 := U1 c16 c10 k39.symm k25.symm
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c2 := U2 c16 c9 k9 k8
   have c17 := U0 c20 c33 k43 k45
   have c27 := U2 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U0 c43 c34 k55 k53
   have c26 := U2 c1 c43 k6.symm k60
   exact T c23 c11 c26 k54.symm k31.symm k59.symm
   exact X c21 c29 k50
   have c15 := U1 c16 c21 k35 k36
   have c23 := U0 c15 c34 k37.symm k53
   have c37 := U2 c23 c11 k54.symm k31.symm
   have c26 := U1 c1 c37 k6.symm k59
   exact T c23 c26 c0 k55.symm k60.symm k4.symm
   exact X c6 c31 k21
   exact X c3 c30 k12
   exact X c20 c24 k48
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U1 c35 c24 k64 k57.symm
   have c13 := U0 c32 c3 k34 k11.symm
   have c0 := U1 c13 c24 k1 k2
   have c36 := U0 c0 c3 k3.symm k13.symm
   have c25 := U0 c32 c5 k58 k17.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c39 := U0 c10 c41 k69.symm k67
   have c16 := U1 c39 c2 k41 k9.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c29 := U0 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c15 := U0 c21 c16 k36 k35
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c43 := U0 c0 c21 k4.symm k52.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c15 := U0 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c37 := U0 c11 c23 k31.symm k54.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c15 := U0 c16 c21 k35 k36
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c11 c18 k28
   exact X c9 c18 k23
   rcases gd 5 with c5|c5|c5
   rcases gd 13 with c13|c13|c13
   exact X c5 c13 k16
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c32 := U0 c13 c24 k34.symm k57.symm
   have c35 := U2 c32 c20 k64.symm k49.symm
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   rcases gd 3 with c3|c3|c3
   rcases gd 6 with c6|c6|c6
   rcases gd 9 with c9|c9|c9
   exact X c6 c9 k19
   have c18 := U0 c9 c12 k23.symm k32.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c34 := U0 c23 c16 k53.symm k40.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 21 with c21|c21|c21
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c18 c27 k28 k29
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c18 c27 k28 k29
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c43 k52
   exact X c10 c30 k26
   have c36 := U1 c0 c10 k3.symm k27.symm
   have c21 := U0 c36 c43 k51 k52
   have c15 := U2 c21 c23 k36 k37
   have c29 := U1 c21 c10 k50.symm k25.symm
   have c16 := U0 c29 c15 k39 k35.symm
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c27 := U2 c16 c9 k38.symm k24.symm
   have c11 := U1 c18 c27 k28 k29
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c18 := U0 c11 c9 k28.symm k23.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c27 := U0 c16 c9 k38.symm k24.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 9 with c9|c9|c9
   have c18 := U1 c9 c12 k23.symm k32.symm
   have c11 := U2 c37 c18 k31 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U2 c34 c27 k40 k38
   have c2 := U1 c9 c16 k8 k9
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c6 c9 k19
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c27 := U0 c11 c9 k29.symm k24.symm
   have c18 := U0 c11 c9 k28.symm k23.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c27 := U0 c16 c9 k38.symm k24.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c6 c35 k22
   exact X c3 c13 k11
   have c36 := U1 c0 c3 k3.symm k13.symm
   have c21 := U0 c36 c43 k51 k52
   have c15 := U2 c21 c23 k36 k37
   have c44 := U1 c1 c3 k7.symm k14.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c23 k40.symm k53.symm
   have c11 := U1 c37 c34 k31 k30
   have c18 := U0 c11 c12 k28.symm k32.symm
   have c27 := U2 c16 c11 k38.symm k29.symm
   have c9 := U1 c18 c27 k23 k24
   have c6 := U0 c9 c35 k19 k22
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c35 k62.symm k65
   have c17 := U2 c33 c20 k45 k43
   have c42 := U2 c16 c31 k42.symm k63.symm
   have c41 := U1 c33 c42 k66.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c10 := U2 c30 c36 k26 k27
   exact T c16 c41 c10 k41.symm k67 k69.symm
   have c29 := U2 c21 c16 k50.symm k39.symm
   have c10 := U0 c36 c29 k27 k25
   have c30 := U1 c10 c3 k26.symm k12.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c35 k66 k65
   have c42 := U2 c41 c16 k68.symm k42.symm
   have c31 := U0 c33 c42 k62 k63
   have c6 := U1 c31 c35 k21 k22
   have c2 := U2 c31 c16 k10 k9
   have c9 := U0 c6 c2 k19.symm k8.symm
   have c18 := U1 c9 c12 k23.symm k32.symm
   have c11 := U2 c37 c18 k31 k28
   exact T c9 c16 c11 k24.symm k38.symm k29.symm
   exact X c15 c16 k35
   exact X c0 c13 k1
   have c24 := U0 c20 c0 k48.symm k2.symm
   have c32 := U2 c24 c13 k57.symm k34.symm
   have c25 := U1 c5 c32 k17.symm k58
   have c18 := U0 c25 c12 k47 k32.symm
   have c35 := U0 c20 c32 k49.symm k64.symm
   have c6 := U2 c35 c25 k22 k20
   have c9 := U1 c18 c6 k23 k19.symm
   rcases gd 3 with c3|c3|c3
   have c36 := U1 c3 c0 k13.symm k3.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   rcases gd 17 with c17|c17|c17
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c16 := U2 c34 c15 k40 k35.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c17 c31 k45.symm k62.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   have c29 := U1 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c15 := U1 c16 c21 k35 k36
   have c23 := U2 c37 c15 k54 k37.symm
   exact T c16 c11 c23 k40.symm k30.symm k53.symm
   exact X c16 c29 k39
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c17 c31 k45.symm k62.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c17 c20 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c2 := U2 c31 c9 k10 k8
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U2 c16 c11 k40.symm k30.symm
   have c23 := U1 c37 c34 k54 k53
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c21 := U2 c43 c36 k52 k51
   exact T c16 c23 c21 k35 k37 k36
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U2 c37 c43 k54 k55
   exact T c21 c16 c23 k36 k35 k37
   exact X c2 c16 k9
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c21 := U0 c36 c29 k51 k50
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c15 := U2 c21 c16 k36 k35
   have c23 := U0 c43 c15 k55 k37.symm
   exact T c23 c16 c11 k53.symm k40.symm k30.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c39 := U1 c10 c16 k69.symm k41.symm
   have c41 := U0 c39 c33 k67.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c10 c36 k27
   have c30 := U1 c3 c10 k12.symm k26.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U1 c21 c0 k52.symm k4.symm
   have c23 := U2 c37 c43 k54 k55
   have c15 := U1 c21 c23 k36 k37
   have c29 := U1 c21 c10 k50.symm k25.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   have c16 := U2 c34 c15 k40 k35.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c21 c36 k51
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c15 := U0 c23 c21 k37 k36
   have c43 := U0 c23 c0 k55.symm k4.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c6 k62 k21.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c6 k62 k21.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U2 c29 c36 k50 k51
   have c15 := U0 c16 c21 k35 k36
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c41 := U2 c39 c30 k67.symm k61.symm
   have c33 := U1 c35 c41 k65 k66
   have c31 := U0 c33 c6 k62 k21.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   exact X c3 c13 k11
   have c44 := U1 c1 c3 k7.symm k14.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c43 := U0 c23 c0 k55.symm k4.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c36 := U0 c21 c0 k51.symm k3.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   have c2 := U2 c31 c9 k10 k8
   have c39 := U0 c10 c41 k69.symm k67
   have c16 := U1 c39 c2 k41 k9.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c29 := U0 c21 c10 k50.symm k25.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c15 := U0 c23 c21 k37 k36
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c29 := U0 c16 c21 k39.symm k50.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c29 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c34 := U0 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c15 := U0 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   exact X c15 c21 k36
   have c36 := U0 c21 c0 k51.symm k3.symm
   have c43 := U0 c21 c0 k52.symm k4.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c29 := U0 c16 c21 k39.symm k50.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c29 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c34 := U0 c16 c11 k40.symm k30.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c34 k53
   have c43 := U0 c23 c0 k55.symm k4.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c36 := U0 c21 c0 k51.symm k3.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c29 := U0 c16 c21 k39.symm k50.symm
   have c15 := U0 c16 c21 k35 k36
   rcases gd 10 with c10|c10|c10
   exact X c10 c29 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c15 := U0 c16 c23 k35 k37
   rcases gd 21 with c21|c21|c21
   exact X c15 c21 k36
   have c36 := U0 c21 c0 k51.symm k3.symm
   have c43 := U0 c21 c0 k52.symm k4.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c36 k27
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   have c29 := U0 c16 c10 k39.symm k25.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c29 := U0 c16 c21 k39.symm k50.symm
   rcases gd 10 with c10|c10|c10
   exact X c10 c29 k25
   have c30 := U0 c10 c3 k26.symm k12.symm
   have c17 := U2 c30 c20 k44 k43
   have c33 := U1 c35 c17 k65 k45.symm
   have c31 := U0 c33 c6 k62 k21.symm
   have c41 := U2 c30 c33 k61.symm k66.symm
   exact T c31 c16 c41 k63.symm k42.symm k68.symm
   have c39 := U0 c16 c10 k41.symm k69.symm
   rcases gd 31 with c31|c31|c31
   have c42 := U2 c31 c16 k63.symm k42.symm
   have c41 := U1 c39 c42 k67.symm k68
   have c30 := U0 c41 c3 k61 k12.symm
   have c17 := U2 c30 c20 k44 k43
   exact T c31 c41 c17 k62.symm k66 k45.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c41 := U1 c39 c33 k67.symm k66.symm
   have c17 := U0 c20 c33 k43 k45
   exact T c17 c41 c3 k44.symm k61 k12.symm
   exact X c6 c31 k21
   have c2 := U0 c9 c16 k8 k9
   have c31 := U1 c2 c6 k10.symm k21.symm
   have c33 := U2 c35 c31 k65 k62.symm
   have c17 := U0 c20 c33 k43 k45
   have c30 := U1 c17 c3 k44.symm k12.symm
   have c41 := U0 c30 c33 k61.symm k66.symm
   exact T c41 c31 c16 k68.symm k63.symm k42.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   rcases gd 3 with c3|c3|c3
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c18 := U0 c11 c12 k28.symm k32.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 21 with c21|c21|c21
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c43 k52
   exact X c10 c30 k26
   have c36 := U1 c0 c10 k3.symm k27.symm
   have c21 := U0 c36 c43 k51 k52
   have c15 := U2 c21 c23 k36 k37
   have c29 := U1 c21 c10 k50.symm k25.symm
   have c16 := U0 c29 c15 k39 k35.symm
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c35 := U0 c20 c33 k49.symm k65.symm
   have c6 := U1 c35 c9 k22 k19
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c27 k24
   have c18 := U0 c9 c11 k23.symm k28.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c10 c30 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   rcases gd 17 with c17|c17|c17
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c41 := U2 c42 c30 k68 k61.symm
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c35 := U0 c20 c33 k49.symm k65.symm
   have c32 := U1 c35 c13 k64 k34.symm
   have c25 := U2 c5 c32 k17.symm k58
   have c6 := U1 c35 c25 k22 k20
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c36 := U2 c0 c3 k3.symm k13.symm
   have c44 := U2 c1 c3 k7.symm k14.symm
   have c17 := U0 c20 c44 k43 k46
   have c30 := U2 c17 c3 k44.symm k12.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c18 := U0 c11 c12 k28.symm k32.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   exact T c41 c10 c16 k67 k69.symm k41.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c35 := U0 c20 c33 k49.symm k65.symm
   have c6 := U1 c35 c9 k22 k19
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c27 k24
   have c18 := U0 c9 c11 k23.symm k28.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U1 c5 c6 k17.symm k20.symm
   exact T c35 c25 c13 k64 k58.symm k34.symm
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c25 := U2 c5 c6 k17.symm k20.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c10 := U1 c29 c30 k25 k26
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c35 := U0 c20 c33 k49.symm k65.symm
   have c32 := U1 c35 c13 k64 k34.symm
   have c25 := U2 c5 c32 k17.symm k58
   have c6 := U1 c35 c25 k22 k20
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c3 c13 k11
   rcases gd 3 with c3|c3|c3
   have c36 := U2 c3 c0 k13.symm k3.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 17 with c17|c17|c17
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c2 := U0 c9 c31 k8 k10
   rcases gd 16 with c16|c16|c16
   exact X c2 c16 k9
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   have c25 := U2 c5 c18 k17.symm k47.symm
   rcases gd 6 with c6|c6|c6
   have c9 := U2 c6 c18 k19.symm k23
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c27 := U1 c16 c11 k38.symm k29.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c25 k20
   exact X c12 c18 k32
   exact X c17 c20 k43
   have c30 := U1 c3 c17 k12.symm k44.symm
   have c44 := U1 c1 c17 k7.symm k46.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U2 c16 c9 k9 k8
   have c31 := U1 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c37 c15 k54 k37.symm
   have c33 := U0 c31 c17 k62.symm k45.symm
   have c41 := U2 c33 c30 k66.symm k61.symm
   exact T c16 c31 c41 k42.symm k63.symm k68.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c27 := U0 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c6 c33 k21.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c2 := U0 c9 c16 k8 k9
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c31 := U2 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   have c25 := U2 c5 c18 k17.symm k47.symm
   rcases gd 6 with c6|c6|c6
   have c9 := U2 c6 c18 k19.symm k23
   have c35 := U2 c6 c20 k22.symm k49.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c31 := U2 c6 c2 k21.symm k10.symm
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   have c33 := U1 c41 c17 k66 k45.symm
   have c31 := U2 c2 c33 k10.symm k62
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c27 := U1 c16 c11 k38.symm k29.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c30 c39 k61.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c25 k20
   exact X c12 c18 k32
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c17 := U0 c20 c30 k43 k44
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c0 k55.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c23 c34 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c15 := U1 c16 c23 k35 k37
   exact T c43 c15 c29 k52 k36.symm k50
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c21 := U1 c29 c36 k50 k51
   have c15 := U0 c21 c16 k36 k35
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c29 := U2 c21 c10 k50.symm k25.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c21 c36 k51
   exact X c6 c9 k19
   have c25 := U2 c5 c18 k17.symm k47.symm
   rcases gd 6 with c6|c6|c6
   have c9 := U2 c6 c18 k19.symm k23
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   have c15 := U1 c16 c23 k35 k37
   have c21 := U0 c15 c29 k36.symm k50
   exact T c21 c0 c23 k52.symm k4.symm k55.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c29 k52 k50
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c43 c15 k55 k37.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c34 := U2 c16 c23 k40.symm k53.symm
   have c11 := U0 c18 c34 k28 k30
   exact T c11 c23 c12 k31.symm k54.symm k33.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c34 := U1 c11 c23 k30.symm k53.symm
   have c16 := U2 c15 c34 k35.symm k40
   have c27 := U1 c11 c16 k29.symm k38.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c29 := U2 c21 c10 k50.symm k25.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c21 c36 k51
   exact X c6 c25 k20
   exact X c12 c18 k32
   exact X c10 c36 k27
   have c44 := U2 c1 c3 k7.symm k14.symm
   have c17 := U0 c20 c44 k43 k46
   have c30 := U2 c17 c3 k44.symm k12.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U2 c10 c0 k27.symm k3.symm
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U2 c2 c42 k9.symm k42
   have c27 := U0 c9 c16 k24.symm k38.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c42 k42
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   have c25 := U2 c5 c18 k17.symm k47.symm
   rcases gd 6 with c6|c6|c6
   have c9 := U2 c6 c18 k19.symm k23
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c15 := U2 c16 c21 k35 k36
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 23 with c23|c23|c23
   have c37 := U1 c23 c12 k54.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c37 := U0 c23 c12 k54.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   exact X c15 c23 k37
   exact X c21 c36 k51
   exact X c16 c42 k42
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c27 := U1 c16 c11 k38.symm k29.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c25 k20
   exact X c12 c18 k32
   rcases gd 18 with c18|c18|c18
   rcases gd 9 with c9|c9|c9
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c2 := U0 c9 c31 k8 k10
   have c39 := U2 c41 c10 k67 k69.symm
   have c16 := U1 c2 c39 k9.symm k41
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   exact T c5 c32 c6 k17.symm k58 k20.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c29 k50
   have c25 := U2 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c9 k19
   have c25 := U2 c5 c18 k17.symm k47.symm
   rcases gd 6 with c6|c6|c6
   have c9 := U2 c6 c18 k19.symm k23
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c15 := U2 c16 c21 k35 k36
   rcases gd 23 with c23|c23|c23
   have c37 := U1 c23 c12 k54.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c37 := U0 c23 c12 k54.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   exact X c15 c23 k37
   exact X c21 c29 k50
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c23 := U2 c43 c37 k55 k54
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c34 := U1 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U1 c16 c23 k35 k37
   have c21 := U2 c43 c15 k52 k36.symm
   exact T c16 c10 c21 k39.symm k25.symm k50.symm
   exact X c16 c34 k40
   have c27 := U1 c11 c16 k29.symm k38.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c15 := U0 c16 c21 k35 k36
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c9 := U2 c27 c6 k24 k19.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c25 k20
   exact X c12 c18 k32
   exact X c10 c30 k26
   exact X c3 c13 k11
   exact X c0 c13 k1
   have c44 := U2 c1 c5 k7.symm k18.symm
   have c17 := U0 c20 c44 k43 k46
   rcases gd 3 with c3|c3|c3
   have c13 := U2 c3 c5 k11.symm k16.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c18 := U0 c11 c12 k28.symm k32.symm
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 21 with c21|c21|c21
   have c15 := U2 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   have c2 := U0 c16 c31 k9 k10
   have c29 := U2 c21 c16 k50.symm k39.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c10 := U0 c30 c29 k26 k25
   exact T c10 c16 c41 k69.symm k41.symm k67
   exact X c15 c16 k35
   have c36 := U2 c0 c21 k3.symm k51.symm
   rcases gd 10 with c10|c10|c10
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   have c2 := U0 c16 c31 k9 k10
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   exact X c10 c36 k27
   exact X c21 c43 k52
   have c9 := U2 c18 c6 k23 k19.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c25 k20
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c27 k24
   have c18 := U0 c9 c11 k23.symm k28.symm
   have c25 := U2 c18 c5 k47.symm k17.symm
   have c6 := U0 c9 c25 k19 k20
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c25 := U2 c6 c5 k20.symm k17.symm
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c42 := U0 c16 c31 k42.symm k63.symm
   have c41 := U2 c42 c33 k68 k66.symm
   have c30 := U1 c3 c41 k12.symm k61
   have c39 := U0 c16 c41 k41.symm k67
   have c10 := U2 c39 c30 k69 k26
   have c29 := U0 c16 c10 k39.symm k25.symm
   have c21 := U1 c29 c43 k50 k52
   exact T c0 c21 c10 k3.symm k51.symm k27.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c43 k36.symm k52
   have c29 := U0 c21 c16 k50.symm k39.symm
   have c36 := U2 c0 c21 k3.symm k51.symm
   have c10 := U1 c29 c36 k25 k27
   have c30 := U2 c3 c10 k12.symm k26.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c35 := U0 c20 c33 k49.symm k65.symm
   have c32 := U1 c35 c13 k64 k34.symm
   have c42 := U0 c41 c16 k68.symm k42.symm
   have c31 := U1 c42 c33 k63 k62
   have c6 := U2 c35 c31 k22 k21
   have c2 := U0 c31 c16 k10 k9
   have c9 := U1 c2 c6 k8.symm k19.symm
   have c18 := U0 c9 c11 k23.symm k28.symm
   exact T c18 c5 c6 k47.symm k17.symm k20.symm
   have c36 := U2 c3 c0 k13.symm k3.symm
   rcases gd 10 with c10|c10|c10
   rcases gd 18 with c18|c18|c18
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c26 := U1 c1 c43 k6.symm k60
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   have c2 := U0 c16 c31 k9 k10
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c15 c16 k35
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   have c2 := U0 c16 c31 k9 k10
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c31 k9 k10
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c31 k9 k10
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c25 k20
   rcases gd 9 with c9|c9|c9
   rcases gd 6 with c6|c6|c6
   exact X c6 c9 k19
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   have c25 := U0 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c25 := U2 c6 c5 k20.symm k17.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c34 := U0 c16 c11 k40.symm k30.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   have c41 := U0 c33 c39 k66.symm k67.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   have c30 := U2 c3 c10 k12.symm k26.symm
   rcases gd 18 with c18|c18|c18
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c0 k55.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c23 c34 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c15 := U1 c16 c23 k35 k37
   exact T c43 c15 c29 k52 k36.symm k50
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c21 := U1 c29 c36 k50 k51
   have c15 := U0 c21 c16 k36 k35
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c29 := U2 c21 c10 k50.symm k25.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c21 c36 k51
   exact X c6 c25 k20
   rcases gd 9 with c9|c9|c9
   rcases gd 6 with c6|c6|c6
   exact X c6 c9 k19
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c34 := U1 c11 c23 k30.symm k53.symm
   have c16 := U2 c15 c34 k35.symm k40
   have c2 := U1 c9 c16 k8 k9
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c0 k55.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c23 c34 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c15 := U1 c16 c23 k35 k37
   exact T c43 c15 c29 k52 k36.symm k50
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c21 := U1 c29 c36 k50 k51
   have c15 := U0 c21 c16 k36 k35
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c32 := U1 c35 c13 k64 k34.symm
   have c25 := U0 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c34 := U1 c11 c23 k30.symm k53.symm
   have c16 := U2 c15 c34 k35.symm k40
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   rcases gd 23 with c23|c23|c23
   have c43 := U2 c23 c0 k55.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c23 c34 k53
   have c43 := U0 c0 c23 k4.symm k55.symm
   have c15 := U1 c16 c23 k35 k37
   exact T c43 c15 c29 k52 k36.symm k50
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c21 := U1 c29 c36 k50 k51
   have c15 := U0 c21 c16 k36 k35
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c25 := U2 c6 c5 k20.symm k17.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   have c15 := U1 c16 c23 k35 k37
   have c21 := U0 c15 c29 k36.symm k50
   exact T c21 c0 c23 k52.symm k4.symm k55.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c29 k52 k50
   have c15 := U2 c16 c21 k35 k36
   have c23 := U1 c43 c15 k55 k37.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c34 := U2 c16 c23 k40.symm k53.symm
   have c11 := U0 c18 c34 k28 k30
   exact T c11 c23 c12 k31.symm k54.symm k33.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c29 := U2 c21 c10 k50.symm k25.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   rcases gd 26 with c26|c26|c26
   exact X c1 c26 k6
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c24 := U0 c0 c26 k2.symm k56
   have c32 := U1 c24 c13 k57.symm k34.symm
   have c43 := U0 c0 c26 k4.symm k60.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   exact X c10 c36 k27
   exact X c0 c13 k1
   have c30 := U2 c17 c3 k44.symm k12.symm
   rcases gd 10 with c10|c10|c10
   have c36 := U2 c10 c3 k27.symm k13.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   have c13 := U2 c0 c3 k1.symm k11.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c37 k31
   have c18 := U0 c11 c12 k28.symm k32.symm
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   exact T c16 c11 c9 k38.symm k29.symm k24.symm
   exact X c16 c42 k42
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   have c9 := U2 c18 c6 k23 k19.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c6 c25 k20
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c27 := U0 c16 c11 k38.symm k29.symm
   have c29 := U2 c10 c16 k25.symm k39.symm
   have c39 := U2 c10 c16 k69.symm k41.symm
   rcases gd 9 with c9|c9|c9
   exact X c9 c27 k24
   have c18 := U0 c9 c11 k23.symm k28.symm
   have c25 := U2 c18 c5 k47.symm k17.symm
   have c6 := U0 c9 c25 k19 k20
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c2 := U0 c16 c9 k9 k8
   rcases gd 6 with c6|c6|c6
   have c25 := U2 c6 c5 k20.symm k17.symm
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c2 c33 k10.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c6 c9 k19
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   rcases gd 18 with c18|c18|c18
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c42 k42
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c25 k20
   rcases gd 9 with c9|c9|c9
   rcases gd 6 with c6|c6|c6
   exact X c6 c9 k19
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U0 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c29 := U2 c10 c21 k25.symm k50.symm
   have c16 := U1 c15 c29 k35.symm k39
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c36 k51
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c15 := U1 c21 c16 k36 k35
   have c23 := U0 c15 c43 k37.symm k55
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c25 := U2 c6 c5 k20.symm k17.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   rcases gd 16 with c16|c16|c16
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   have c15 := U2 c16 c21 k35 k36
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 23 with c23|c23|c23
   have c37 := U1 c23 c12 k54.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c37 := U0 c23 c12 k54.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   exact X c15 c23 k37
   exact X c21 c36 k51
   exact X c16 c42 k42
   have c29 := U1 c10 c16 k25.symm k39.symm
   have c21 := U0 c29 c36 k50 k51
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   have c23 := U1 c37 c43 k54 k55
   exact T c21 c23 c16 k36 k37 k35
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c36 k52 k51
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c24 := U0 c0 c26 k2.symm k56
   have c27 := U1 c11 c9 k29.symm k24.symm
   have c16 := U2 c15 c27 k35.symm k38
   exact T c10 c21 c16 k25.symm k50.symm k39.symm
   exact X c11 c18 k28
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U1 c37 c43 k54 k55
   have c15 := U2 c21 c23 k36 k37
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c16 := U1 c34 c15 k40 k35.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U2 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c15 := U2 c16 c21 k35 k36
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   exact X c16 c29 k39
   exact X c21 c36 k51
   exact X c6 c9 k19
   exact X c12 c18 k32
   exact X c0 c36 k3
   rcases gd 18 with c18|c18|c18
   have c25 := U2 c18 c5 k47.symm k17.symm
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c2 := U1 c16 c31 k9 k10
   have c9 := U2 c6 c2 k19.symm k8.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c11 := U2 c18 c27 k28 k29
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   rcases gd 21 with c21|c21|c21
   have c36 := U2 c21 c3 k51.symm k13.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U2 c37 c34 k54 k53
   exact T c0 c26 c23 k4.symm k60.symm k55.symm
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c0 c36 k3
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c43 := U2 c23 c21 k55.symm k52.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c21 c29 k50
   have c9 := U2 c18 c6 k23 k19.symm
   rcases gd 11 with c11|c11|c11
   exact X c11 c18 k28
   have c37 := U0 c11 c12 k31.symm k33.symm
   have c27 := U0 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c27 k38
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c34 := U0 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 24 with c24|c24|c24
   have c32 := U1 c24 c25 k57.symm k58.symm
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   rcases gd 31 with c31|c31|c31
   have c2 := U1 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c29 k50
   exact X c2 c16 k9
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c31 k21
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c2 := U1 c16 c9 k9 k8
   have c27 := U1 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c29 k50
   have c36 := U0 c3 c0 k13.symm k3.symm
   have c13 := U0 c3 c0 k11.symm k1.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c43 := U0 c21 c0 k52.symm k4.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c20 c24 k48
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 0 with c0|c0|c0
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c36 := U2 c0 c3 k3.symm k13.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c0 c24 k2
   exact X c6 c25 k20
   rcases gd 9 with c9|c9|c9
   rcases gd 6 with c6|c6|c6
   exact X c6 c9 k19
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c24 := U0 c20 c26 k48.symm k56
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c23 := U2 c43 c37 k55 k54
   have c34 := U1 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U1 c16 c23 k35 k37
   have c21 := U2 c43 c15 k52 k36.symm
   exact T c16 c10 c21 k39.symm k25.symm k50.symm
   exact X c16 c34 k40
   have c2 := U1 c9 c16 k8 k9
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c13 := U0 c3 c0 k11.symm k1.symm
   have c36 := U0 c3 c0 k13.symm k3.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c43 := U0 c21 c0 k52.symm k4.symm
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c34 := U1 c11 c23 k30.symm k53.symm
   have c16 := U2 c15 c34 k35.symm k40
   have c2 := U1 c9 c16 k8 k9
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U2 c9 c16 k8 k9
   have c31 := U0 c6 c2 k21.symm k10.symm
   have c15 := U0 c16 c21 k35 k36
   have c23 := U2 c15 c37 k37.symm k54
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   have c2 := U1 c9 c16 k8 k9
   have c34 := U1 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   rcases gd 21 with c21|c21|c21
   have c36 := U2 c21 c3 k51.symm k13.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U2 c37 c34 k54 k53
   exact T c0 c26 c23 k4.symm k60.symm k55.symm
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c0 c36 k3
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c43 := U2 c23 c21 k55.symm k52.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c21 c29 k50
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c2 c33 k10.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c35 := U0 c20 c6 k49.symm k22.symm
   have c25 := U0 c5 c6 k17.symm k20.symm
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c24 := U0 c20 c26 k48.symm k56
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c23 := U2 c43 c37 k55 k54
   have c34 := U1 c11 c23 k30.symm k53.symm
   rcases gd 16 with c16|c16|c16
   have c15 := U1 c16 c23 k35 k37
   have c21 := U2 c43 c15 k52 k36.symm
   exact T c16 c10 c21 k39.symm k25.symm k50.symm
   exact X c16 c34 k40
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c13 := U0 c3 c0 k11.symm k1.symm
   have c36 := U0 c3 c0 k13.symm k3.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c43 := U0 c21 c0 k52.symm k4.symm
   have c23 := U2 c43 c37 k55 k54
   have c15 := U0 c21 c23 k36 k37
   have c34 := U1 c11 c23 k30.symm k53.symm
   have c16 := U2 c15 c34 k35.symm k40
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U2 c9 c16 k8 k9
   have c15 := U0 c16 c21 k35 k36
   have c23 := U2 c15 c37 k37.symm k54
   exact T c11 c16 c23 k30.symm k40.symm k53.symm
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c34 := U1 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   have c27 := U1 c9 c11 k24.symm k29.symm
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   rcases gd 21 with c21|c21|c21
   have c36 := U2 c21 c3 k51.symm k13.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   have c23 := U2 c37 c34 k54 k53
   exact T c0 c26 c23 k4.symm k60.symm k55.symm
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c0 c36 k3
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c43 := U2 c23 c21 k55.symm k52.symm
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   exact X c21 c29 k50
   exact X c16 c27 k38
   have c2 := U1 c9 c16 k8 k9
   have c31 := U0 c2 c6 k10.symm k21.symm
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c9 c18 k23
   rcases gd 6 with c6|c6|c6
   have c35 := U2 c6 c20 k22.symm k49.symm
   have c33 := U1 c17 c35 k45.symm k65
   have c31 := U2 c6 c33 k21.symm k62
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c25 := U2 c6 c5 k20.symm k17.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c27 := U1 c16 c9 k38.symm k24.symm
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c2 := U1 c16 c9 k9 k8
   rcases gd 21 with c21|c21|c21
   have c36 := U2 c21 c3 k51.symm k13.symm
   rcases gd 0 with c0|c0|c0
   have c24 := U2 c0 c20 k2.symm k48.symm
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c23 := U2 c37 c34 k54 k53
   exact T c0 c26 c23 k4.symm k60.symm k55.symm
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c26 := U1 c1 c43 k6.symm k60
   have c37 := U0 c26 c12 k59.symm k33.symm
   have c23 := U1 c37 c43 k54 k55
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   exact X c0 c36 k3
   have c15 := U2 c16 c21 k35 k36
   rcases gd 23 with c23|c23|c23
   have c37 := U1 c23 c12 k54.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c21 c26 k55.symm k52.symm k60.symm
   have c37 := U0 c23 c12 k54.symm k33.symm
   have c11 := U2 c37 c18 k31 k28
   exact T c16 c23 c11 k40.symm k53.symm k30.symm
   exact X c15 c23 k37
   exact X c21 c29 k50
   rcases gd 11 with c11|c11|c11
   have c37 := U1 c11 c12 k31.symm k33.symm
   have c26 := U2 c1 c37 k6.symm k59
   have c24 := U0 c20 c26 k48.symm k56
   have c27 := U1 c11 c9 k29.symm k24.symm
   rcases gd 16 with c16|c16|c16
   have c2 := U1 c16 c9 k9 k8
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   have c43 := U0 c0 c26 k4.symm k60.symm
   have c21 := U1 c43 c29 k52 k50
   have c23 := U2 c43 c37 k55 k54
   exact T c16 c21 c23 k35 k36 k37
   have c13 := U0 c3 c0 k11.symm k1.symm
   have c36 := U0 c3 c0 k13.symm k3.symm
   have c21 := U1 c36 c29 k51 k50
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c37 c15 k54 k37.symm
   exact T c23 c21 c0 k55.symm k52.symm k4.symm
   exact X c16 c27 k38
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c34 := U1 c11 c16 k30.symm k40.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c11 c18 k28
   rcases gd 24 with c24|c24|c24
   rcases gd 0 with c0|c0|c0
   exact X c0 c24 k2
   rcases gd 31 with c31|c31|c31
   have c2 := U1 c31 c9 k10 k8
   rcases gd 16 with c16|c16|c16
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c39 := U2 c16 c10 k41.symm k69.symm
   have c27 := U1 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c29 k50
   exact X c2 c16 k9
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c6 c31 k21
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   have c39 := U2 c41 c10 k67 k69.symm
   have c42 := U1 c41 c31 k68.symm k63.symm
   have c16 := U0 c42 c39 k42 k41
   have c29 := U2 c16 c10 k39.symm k25.symm
   have c34 := U1 c16 c11 k40.symm k30.symm
   have c2 := U1 c16 c9 k9 k8
   have c27 := U1 c16 c9 k38.symm k24.symm
   rcases gd 21 with c21|c21|c21
   have c43 := U2 c21 c0 k52.symm k4.symm
   have c23 := U0 c34 c43 k53 k55
   have c26 := U1 c1 c43 k6.symm k60
   exact T c23 c26 c11 k54.symm k59.symm k31.symm
   have c15 := U2 c16 c21 k35 k36
   have c23 := U0 c34 c15 k53 k37.symm
   have c37 := U1 c23 c11 k54.symm k31.symm
   have c26 := U2 c1 c37 k6.symm k59
   exact T c23 c0 c26 k55.symm k4.symm k60.symm
   exact X c21 c29 k50
   have c13 := U0 c3 c0 k11.symm k1.symm
   have c36 := U0 c3 c0 k13.symm k3.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c36 k51
   have c43 := U0 c21 c0 k52.symm k4.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c43 k55
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c37 := U0 c23 c11 k54.symm k31.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c20 c24 k48
   have c26 := U1 c1 c24 k6.symm k56.symm
   have c37 := U0 c26 c11 k59.symm k31.symm
   rcases gd 0 with c0|c0|c0
   have c43 := U2 c0 c26 k4.symm k60.symm
   have c23 := U1 c37 c43 k54 k55
   have c13 := U2 c0 c3 k1.symm k11.symm
   have c34 := U0 c23 c11 k53.symm k30.symm
   have c36 := U2 c0 c3 k3.symm k13.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c21 := U1 c15 c36 k36.symm k51
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   rcases gd 23 with c23|c23|c23
   exact X c23 c37 k54
   have c34 := U0 c23 c11 k53.symm k30.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c34 k40
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c15 := U0 c23 c16 k37 k35
   have c29 := U0 c10 c16 k25.symm k39.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c43 := U0 c0 c23 k4.symm k55.symm
   rcases gd 21 with c21|c21|c21
   exact X c21 c43 k52
   have c15 := U0 c21 c23 k36 k37
   rcases gd 16 with c16|c16|c16
   exact X c15 c16 k35
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   have c29 := U0 c10 c21 k25.symm k50.symm
   have c36 := U0 c0 c21 k3.symm k51.symm
   rcases gd 16 with c16|c16|c16
   exact X c16 c29 k39
   have c2 := U0 c16 c9 k9 k8
   have c31 := U2 c2 c6 k10.symm k21.symm
   have c33 := U1 c17 c31 k45.symm k62.symm
   have c41 := U0 c33 c30 k66.symm k61.symm
   exact T c41 c16 c31 k68.symm k42.symm k63.symm
   have c39 := U0 c10 c16 k69.symm k41.symm
   have c41 := U1 c39 c30 k67.symm k61.symm
   have c33 := U2 c17 c41 k45.symm k66
   have c31 := U0 c6 c33 k21.symm k62
   exact T c31 c41 c16 k63.symm k68.symm k42.symm
   exact X c0 c24 k2
   exact X c6 c9 k19
   exact X c12 c18 k32
   exact X c10 c30 k26
   exact X c3 c44 k14
   exact X c5 c12 k15
  exact h67 (e1.symm.trans e2)
