import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27490_aux

def perm (p q r : Fin 3) : Fin 3 := if r = p then 0 else if r = q then 1 else 2

theorem perm_inj : ∀ p q r s : Fin 3, p ≠ q → perm p q r = perm p q s → r = s := by decide

theorem perm_p : ∀ p q : Fin 3, perm p q p = 0 := by decide

theorem perm_q : ∀ p q : Fin 3, p ≠ q → perm p q q = 1 := by decide

end PEqualNP.Outside.L_lib_27490_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27490 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 9), (0, 12), (0, 35), (1, 2), (1, 11), (1, 31), (1, 36), (2, 18), (2, 22), (2, 29), (3, 23), (3, 26), (3, 27), (4, 13), (4, 38), (5, 21), (5, 25), (5, 39), (5, 40), (6, 7), (6, 26), (6, 27), (7, 23), (7, 27), (8, 22), (8, 29), (8, 38), (9, 19), (9, 38), (10, 22), (10, 32), (10, 38), (11, 17), (11, 39), (11, 40), (12, 14), (12, 19), (12, 34), (13, 20), (13, 24), (13, 35), (14, 18), (14, 29), (14, 33), (15, 17), (15, 23), (15, 26), (16, 29), (16, 33), (16, 38), (17, 31), (18, 19), (18, 31), (19, 30), (20, 32), (20, 38), (21, 24), (21, 35), (21, 37), (22, 36), (24, 32), (24, 39), (25, 37), (25, 38), (26, 27), (26, 38), (27, 38), (28, 33), (28, 37), (28, 38), (30, 31), (30, 38), (32, 36), (33, 34), (34, 35), (34, 37), (36, 39), (38, 40)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have h0 : c 0 ≠ c 4 := h (0, 4) (by simp)
  have h1 : c 0 ≠ c 9 := h (0, 9) (by simp)
  have h2 : c 0 ≠ c 12 := h (0, 12) (by simp)
  have h3 : c 0 ≠ c 35 := h (0, 35) (by simp)
  have h4 : c 1 ≠ c 2 := h (1, 2) (by simp)
  have h5 : c 1 ≠ c 11 := h (1, 11) (by simp)
  have h6 : c 1 ≠ c 31 := h (1, 31) (by simp)
  have h7 : c 1 ≠ c 36 := h (1, 36) (by simp)
  have h8 : c 2 ≠ c 18 := h (2, 18) (by simp)
  have h9 : c 2 ≠ c 22 := h (2, 22) (by simp)
  have h10 : c 2 ≠ c 29 := h (2, 29) (by simp)
  have h11 : c 3 ≠ c 23 := h (3, 23) (by simp)
  have h12 : c 3 ≠ c 26 := h (3, 26) (by simp)
  have h13 : c 3 ≠ c 27 := h (3, 27) (by simp)
  have h14 : c 4 ≠ c 13 := h (4, 13) (by simp)
  have h15 : c 4 ≠ c 38 := h (4, 38) (by simp)
  have h16 : c 5 ≠ c 21 := h (5, 21) (by simp)
  have h17 : c 5 ≠ c 25 := h (5, 25) (by simp)
  have h18 : c 5 ≠ c 39 := h (5, 39) (by simp)
  have h19 : c 5 ≠ c 40 := h (5, 40) (by simp)
  have h20 : c 6 ≠ c 7 := h (6, 7) (by simp)
  have h21 : c 6 ≠ c 26 := h (6, 26) (by simp)
  have h22 : c 6 ≠ c 27 := h (6, 27) (by simp)
  have h23 : c 7 ≠ c 23 := h (7, 23) (by simp)
  have h24 : c 7 ≠ c 27 := h (7, 27) (by simp)
  have h25 : c 8 ≠ c 22 := h (8, 22) (by simp)
  have h26 : c 8 ≠ c 29 := h (8, 29) (by simp)
  have h27 : c 8 ≠ c 38 := h (8, 38) (by simp)
  have h28 : c 9 ≠ c 19 := h (9, 19) (by simp)
  have h29 : c 9 ≠ c 38 := h (9, 38) (by simp)
  have h30 : c 10 ≠ c 22 := h (10, 22) (by simp)
  have h31 : c 10 ≠ c 32 := h (10, 32) (by simp)
  have h32 : c 10 ≠ c 38 := h (10, 38) (by simp)
  have h33 : c 11 ≠ c 17 := h (11, 17) (by simp)
  have h34 : c 11 ≠ c 39 := h (11, 39) (by simp)
  have h35 : c 11 ≠ c 40 := h (11, 40) (by simp)
  have h36 : c 12 ≠ c 14 := h (12, 14) (by simp)
  have h37 : c 12 ≠ c 19 := h (12, 19) (by simp)
  have h38 : c 12 ≠ c 34 := h (12, 34) (by simp)
  have h39 : c 13 ≠ c 20 := h (13, 20) (by simp)
  have h40 : c 13 ≠ c 24 := h (13, 24) (by simp)
  have h41 : c 13 ≠ c 35 := h (13, 35) (by simp)
  have h42 : c 14 ≠ c 18 := h (14, 18) (by simp)
  have h43 : c 14 ≠ c 29 := h (14, 29) (by simp)
  have h44 : c 14 ≠ c 33 := h (14, 33) (by simp)
  have h45 : c 15 ≠ c 17 := h (15, 17) (by simp)
  have h46 : c 15 ≠ c 23 := h (15, 23) (by simp)
  have h47 : c 15 ≠ c 26 := h (15, 26) (by simp)
  have h48 : c 16 ≠ c 29 := h (16, 29) (by simp)
  have h49 : c 16 ≠ c 33 := h (16, 33) (by simp)
  have h50 : c 16 ≠ c 38 := h (16, 38) (by simp)
  have h51 : c 17 ≠ c 31 := h (17, 31) (by simp)
  have h52 : c 18 ≠ c 19 := h (18, 19) (by simp)
  have h53 : c 18 ≠ c 31 := h (18, 31) (by simp)
  have h54 : c 19 ≠ c 30 := h (19, 30) (by simp)
  have h55 : c 20 ≠ c 32 := h (20, 32) (by simp)
  have h56 : c 20 ≠ c 38 := h (20, 38) (by simp)
  have h57 : c 21 ≠ c 24 := h (21, 24) (by simp)
  have h58 : c 21 ≠ c 35 := h (21, 35) (by simp)
  have h59 : c 21 ≠ c 37 := h (21, 37) (by simp)
  have h60 : c 22 ≠ c 36 := h (22, 36) (by simp)
  have h61 : c 24 ≠ c 32 := h (24, 32) (by simp)
  have h62 : c 24 ≠ c 39 := h (24, 39) (by simp)
  have h63 : c 25 ≠ c 37 := h (25, 37) (by simp)
  have h64 : c 25 ≠ c 38 := h (25, 38) (by simp)
  have h65 : c 26 ≠ c 27 := h (26, 27) (by simp)
  have h66 : c 26 ≠ c 38 := h (26, 38) (by simp)
  have h67 : c 27 ≠ c 38 := h (27, 38) (by simp)
  have h68 : c 28 ≠ c 33 := h (28, 33) (by simp)
  have h69 : c 28 ≠ c 37 := h (28, 37) (by simp)
  have h70 : c 28 ≠ c 38 := h (28, 38) (by simp)
  have h71 : c 30 ≠ c 31 := h (30, 31) (by simp)
  have h72 : c 30 ≠ c 38 := h (30, 38) (by simp)
  have h73 : c 32 ≠ c 36 := h (32, 36) (by simp)
  have h74 : c 33 ≠ c 34 := h (33, 34) (by simp)
  have h75 : c 34 ≠ c 35 := h (34, 35) (by simp)
  have h76 : c 34 ≠ c 37 := h (34, 37) (by simp)
  have h77 : c 36 ≠ c 39 := h (36, 39) (by simp)
  have h78 : c 38 ≠ c 40 := h (38, 40) (by simp)
  have e1 : c 38 = c 15 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27490_aux.perm (c 3) (c 23) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 3 ≠ d 23 := by rw [hd, hd]; exact fun e => h11 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k1 : d 3 ≠ d 26 := by rw [hd, hd]; exact fun e => h12 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k2 : d 3 ≠ d 27 := by rw [hd, hd]; exact fun e => h13 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k3 : d 6 ≠ d 7 := by rw [hd, hd]; exact fun e => h20 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k4 : d 6 ≠ d 26 := by rw [hd, hd]; exact fun e => h21 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k5 : d 6 ≠ d 27 := by rw [hd, hd]; exact fun e => h22 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k6 : d 7 ≠ d 23 := by rw [hd, hd]; exact fun e => h23 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k7 : d 7 ≠ d 27 := by rw [hd, hd]; exact fun e => h24 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k8 : d 15 ≠ d 23 := by rw [hd, hd]; exact fun e => h46 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k9 : d 15 ≠ d 26 := by rw [hd, hd]; exact fun e => h47 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k10 : d 26 ≠ d 27 := by rw [hd, hd]; exact fun e => h65 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k11 : d 26 ≠ d 38 := by rw [hd, hd]; exact fun e => h66 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k12 : d 27 ≠ d 38 := by rw [hd, hd]; exact fun e => h67 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have k13 : d 38 ≠ d 15 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h11 e)
    have c3 : d 3 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27490_aux.perm_p _ _
    have c23 : d 23 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27490_aux.perm_q _ _ h11
    rcases f (d 26) with c26|c26|c26
    exact X c3 c26 k1
    rcases f (d 27) with c27|c27|c27
    exact X c3 c27 k2
    exact X c26 c27 k10
    rcases f (d 6) with c6|c6|c6
    rcases f (d 7) with c7|c7|c7
    exact X c6 c7 k3
    exact X c7 c23 k6
    exact X c7 c27 k7
    exact X c6 c26 k4
    exact X c6 c27 k5
    rcases f (d 27) with c27|c27|c27
    exact X c3 c27 k2
    rcases f (d 6) with c6|c6|c6
    rcases f (d 7) with c7|c7|c7
    exact X c6 c7 k3
    exact X c7 c23 k6
    rcases f (d 15) with c15|c15|c15
    rcases f (d 38) with c38|c38|c38
    exact X c38 c15 k13
    exact X c27 c38 k12
    exact X c26 c38 k11
    exact X c15 c23 k8
    exact X c15 c26 k9
    exact X c6 c27 k5
    exact X c6 c26 k4
    exact X c26 c27 k10
  have e2 : c 38 = c 17 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27490_aux.perm (c 0) (c 4) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 0 ≠ d 4 := by rw [hd, hd]; exact fun e => h0 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k1 : d 0 ≠ d 9 := by rw [hd, hd]; exact fun e => h1 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k2 : d 0 ≠ d 12 := by rw [hd, hd]; exact fun e => h2 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k3 : d 0 ≠ d 35 := by rw [hd, hd]; exact fun e => h3 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k4 : d 1 ≠ d 2 := by rw [hd, hd]; exact fun e => h4 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k5 : d 1 ≠ d 11 := by rw [hd, hd]; exact fun e => h5 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k6 : d 1 ≠ d 31 := by rw [hd, hd]; exact fun e => h6 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k7 : d 1 ≠ d 36 := by rw [hd, hd]; exact fun e => h7 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k8 : d 2 ≠ d 18 := by rw [hd, hd]; exact fun e => h8 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k9 : d 2 ≠ d 22 := by rw [hd, hd]; exact fun e => h9 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k10 : d 2 ≠ d 29 := by rw [hd, hd]; exact fun e => h10 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k11 : d 4 ≠ d 13 := by rw [hd, hd]; exact fun e => h14 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k12 : d 4 ≠ d 38 := by rw [hd, hd]; exact fun e => h15 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k13 : d 5 ≠ d 21 := by rw [hd, hd]; exact fun e => h16 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k14 : d 5 ≠ d 25 := by rw [hd, hd]; exact fun e => h17 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k15 : d 5 ≠ d 39 := by rw [hd, hd]; exact fun e => h18 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k16 : d 5 ≠ d 40 := by rw [hd, hd]; exact fun e => h19 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k17 : d 8 ≠ d 22 := by rw [hd, hd]; exact fun e => h25 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k18 : d 8 ≠ d 29 := by rw [hd, hd]; exact fun e => h26 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k19 : d 8 ≠ d 38 := by rw [hd, hd]; exact fun e => h27 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k20 : d 9 ≠ d 19 := by rw [hd, hd]; exact fun e => h28 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k21 : d 9 ≠ d 38 := by rw [hd, hd]; exact fun e => h29 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k22 : d 10 ≠ d 22 := by rw [hd, hd]; exact fun e => h30 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k23 : d 10 ≠ d 32 := by rw [hd, hd]; exact fun e => h31 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k24 : d 10 ≠ d 38 := by rw [hd, hd]; exact fun e => h32 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k25 : d 11 ≠ d 17 := by rw [hd, hd]; exact fun e => h33 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k26 : d 11 ≠ d 39 := by rw [hd, hd]; exact fun e => h34 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k27 : d 11 ≠ d 40 := by rw [hd, hd]; exact fun e => h35 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k28 : d 12 ≠ d 14 := by rw [hd, hd]; exact fun e => h36 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k29 : d 12 ≠ d 19 := by rw [hd, hd]; exact fun e => h37 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k30 : d 12 ≠ d 34 := by rw [hd, hd]; exact fun e => h38 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k31 : d 13 ≠ d 20 := by rw [hd, hd]; exact fun e => h39 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k32 : d 13 ≠ d 24 := by rw [hd, hd]; exact fun e => h40 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k33 : d 13 ≠ d 35 := by rw [hd, hd]; exact fun e => h41 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k34 : d 14 ≠ d 18 := by rw [hd, hd]; exact fun e => h42 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k35 : d 14 ≠ d 29 := by rw [hd, hd]; exact fun e => h43 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k36 : d 14 ≠ d 33 := by rw [hd, hd]; exact fun e => h44 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k37 : d 16 ≠ d 29 := by rw [hd, hd]; exact fun e => h48 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k38 : d 16 ≠ d 33 := by rw [hd, hd]; exact fun e => h49 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k39 : d 16 ≠ d 38 := by rw [hd, hd]; exact fun e => h50 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k40 : d 17 ≠ d 31 := by rw [hd, hd]; exact fun e => h51 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k41 : d 18 ≠ d 19 := by rw [hd, hd]; exact fun e => h52 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k42 : d 18 ≠ d 31 := by rw [hd, hd]; exact fun e => h53 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k43 : d 19 ≠ d 30 := by rw [hd, hd]; exact fun e => h54 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k44 : d 20 ≠ d 32 := by rw [hd, hd]; exact fun e => h55 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k45 : d 20 ≠ d 38 := by rw [hd, hd]; exact fun e => h56 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k46 : d 21 ≠ d 24 := by rw [hd, hd]; exact fun e => h57 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k47 : d 21 ≠ d 35 := by rw [hd, hd]; exact fun e => h58 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k48 : d 21 ≠ d 37 := by rw [hd, hd]; exact fun e => h59 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k49 : d 22 ≠ d 36 := by rw [hd, hd]; exact fun e => h60 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k50 : d 24 ≠ d 32 := by rw [hd, hd]; exact fun e => h61 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k51 : d 24 ≠ d 39 := by rw [hd, hd]; exact fun e => h62 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k52 : d 25 ≠ d 37 := by rw [hd, hd]; exact fun e => h63 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k53 : d 25 ≠ d 38 := by rw [hd, hd]; exact fun e => h64 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k54 : d 28 ≠ d 33 := by rw [hd, hd]; exact fun e => h68 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k55 : d 28 ≠ d 37 := by rw [hd, hd]; exact fun e => h69 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k56 : d 28 ≠ d 38 := by rw [hd, hd]; exact fun e => h70 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k57 : d 30 ≠ d 31 := by rw [hd, hd]; exact fun e => h71 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k58 : d 30 ≠ d 38 := by rw [hd, hd]; exact fun e => h72 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k59 : d 32 ≠ d 36 := by rw [hd, hd]; exact fun e => h73 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k60 : d 33 ≠ d 34 := by rw [hd, hd]; exact fun e => h74 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k61 : d 34 ≠ d 35 := by rw [hd, hd]; exact fun e => h75 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k62 : d 34 ≠ d 37 := by rw [hd, hd]; exact fun e => h76 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k63 : d 36 ≠ d 39 := by rw [hd, hd]; exact fun e => h77 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k64 : d 38 ≠ d 40 := by rw [hd, hd]; exact fun e => h78 (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have k65 : d 38 ≠ d 17 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27490_aux.perm_inj _ _ _ _ h0 e)
    have c0 : d 0 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27490_aux.perm_p _ _
    have c4 : d 4 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27490_aux.perm_q _ _ h0
    rcases f (d 38) with c38|c38|c38
    rcases f (d 12) with c12|c12|c12
    exact X c0 c12 k2
    rcases f (d 13) with c13|c13|c13
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c21 c24 k46
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c21 c24 k46
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c21 c37 k48
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c28 c33 k54
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c21 c37 k48
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c28 c33 k54
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c19 c30 k43
    exact X c9 c19 k20
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c36 c39 k63
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c2 c22 k9
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c36 c39 k63
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c2 c22 k9
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c2 k4
    exact X c16 c33 k38
    exact X c2 c29 k10
    rcases f (d 19) with c19|c19|c19
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c21 c24 k46
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    exact X c28 c37 k55
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c21 c37 k48
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c28 c33 k54
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c40 k16
    exact X c1 c11 k5
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c5 c40 k16
    exact X c11 c17 k25
    exact X c18 c31 k42
    exact X c1 c2 k4
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 11) with c11|c11|c11
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c11 c39 k26
    exact X c1 c11 k5
    exact X c24 c39 k51
    exact X c21 c37 k48
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 11) with c11|c11|c11
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c5 c39 k15
    exact X c11 c40 k27
    exact X c1 c11 k5
    exact X c5 c40 k16
    exact X c25 c37 k52
    exact X c28 c33 k54
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c29 k18
    exact X c2 c18 k8
    exact X c12 c19 k29
    exact X c18 c19 k41
    exact X c12 c14 k28
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    exact X c30 c31 k57
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 2) with c2|c2|c2
    exact X c1 c2 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 22) with c22|c22|c22
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c2 c22 k9
    exact X c22 c36 k49
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c25 k14
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c25 k14
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    exact X c2 c18 k8
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c36 c39 k63
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c2 c22 k9
    exact X c1 c11 k5
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c1 c31 k6
    exact X c17 c31 k40
    exact X c19 c30 k43
    exact X c9 c19 k20
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    rcases f (d 31) with c31|c31|c31
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 11) with c11|c11|c11
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c11 c39 k26
    exact X c1 c11 k5
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c8 c22 k17
    exact X c14 c29 k35
    exact X c2 c18 k8
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c9 c19 k20
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c36 c39 k63
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c2 c22 k9
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c36 c39 k63
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c2 c22 k9
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c2 k4
    exact X c14 c18 k34
    exact X c4 c13 k11
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 20) with c20|c20|c20
    exact X c20 c38 k45
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c8 c29 k18
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c19 c30 k43
    exact X c9 c19 k20
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c28 c37 k55
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c28 c37 k55
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c28 c37 k55
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c28 c37 k55
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c2 k4
    exact X c16 c33 k38
    exact X c2 c29 k10
    rcases f (d 19) with c19|c19|c19
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c8 c29 k18
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c5 c21 k13
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c5 c40 k16
    exact X c1 c11 k5
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 11) with c11|c11|c11
    exact X c11 c39 k26
    exact X c11 c40 k27
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    exact X c11 c17 k25
    exact X c18 c31 k42
    exact X c1 c2 k4
    exact X c1 c11 k5
    exact X c5 c40 k16
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c12 c34 k30
    exact X c33 c34 k60
    exact X c16 c29 k37
    exact X c8 c29 k18
    exact X c2 c18 k8
    exact X c12 c19 k29
    exact X c18 c19 k41
    exact X c12 c14 k28
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    exact X c30 c31 k57
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 2) with c2|c2|c2
    exact X c1 c2 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    exact X c2 c18 k8
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c1 c11 k5
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c1 c31 k6
    exact X c17 c31 k40
    exact X c19 c30 k43
    exact X c9 c19 k20
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c22 c36 k49
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 39) with c39|c39|c39
    rcases f (d 11) with c11|c11|c11
    exact X c11 c39 k26
    exact X c1 c11 k5
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c21 c24 k46
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c22 k17
    exact X c14 c29 k35
    exact X c2 c18 k8
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c12 c19 k29
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c21 k13
    exact X c19 c30 k43
    exact X c9 c19 k20
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c5 c25 k14
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c2 k4
    exact X c14 c18 k34
    exact X c13 c20 k31
    exact X c13 c35 k33
    rcases f (d 13) with c13|c13|c13
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c21 c35 k47
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c5 c25 k14
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c5 c21 k13
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c21 c37 k48
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    rcases f (d 11) with c11|c11|c11
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c1 c11 k5
    exact X c11 c39 k26
    exact X c21 c35 k47
    exact X c21 c24 k46
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c5 c40 k16
    rcases f (d 11) with c11|c11|c11
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c11 k5
    exact X c11 c40 k27
    exact X c5 c25 k14
    exact X c1 c2 k4
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c2 c29 k10
    exact X c18 c19 k41
    exact X c12 c19 k29
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c21 c35 k47
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c5 c25 k14
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c37 k48
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c21 c35 k47
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c5 c25 k14
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c28 c33 k54
    exact X c20 c32 k44
    exact X c16 c29 k37
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c12 c19 k29
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c12 c19 k29
    exact X c21 c24 k46
    exact X c11 c39 k26
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c5 c21 k13
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c8 c29 k18
    exact X c16 c33 k38
    exact X c28 c37 k55
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c5 c21 k13
    exact X c12 c19 k29
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c21 c37 k48
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    exact X c20 c32 k44
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 21) with c21|c21|c21
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c21 c37 k48
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c33 c34 k60
    exact X c12 c34 k30
    exact X c16 c33 k38
    exact X c24 c39 k51
    exact X c10 c32 k23
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c24 c39 k51
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c12 c19 k29
    exact X c5 c40 k16
    exact X c1 c11 k5
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c40 k16
    exact X c11 c17 k25
    exact X c18 c31 k42
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c10 c22 k22
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c12 c19 k29
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c34 c35 k61
    exact X c21 c35 k47
    exact X c12 c34 k30
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c25 c37 k52
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c8 c29 k18
    exact X c2 c18 k8
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    exact X c1 c2 k4
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c36 c39 k63
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c40 k16
    rcases f (d 29) with c29|c29|c29
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c22 c36 k49
    exact X c2 c22 k9
    exact X c36 c39 k63
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c40 k16
    exact X c14 c29 k35
    exact X c2 c29 k10
    exact X c11 c17 k25
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c1 c2 k4
    exact X c30 c31 k57
    exact X c12 c19 k29
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    rcases f (d 11) with c11|c11|c11
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c12 c19 k29
    exact X c5 c39 k15
    exact X c20 c32 k44
    exact X c1 c11 k5
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c12 c19 k29
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c12 c19 k29
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c16 c29 k37
    exact X c10 c22 k22
    exact X c8 c29 k18
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c36 c39 k63
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c12 c19 k29
    exact X c5 c40 k16
    exact X c11 c17 k25
    exact X c18 c31 k42
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c39 k15
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c10 c32 k23
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c8 c22 k17
    exact X c12 c19 k29
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c34 c37 k62
    exact X c12 c34 k30
    exact X c25 c37 k52
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c12 c19 k29
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c2 c18 k8
    exact X c12 c14 k28
    exact X c4 c13 k11
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 20) with c20|c20|c20
    exact X c20 c38 k45
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 19) with c19|c19|c19
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c8 c29 k18
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c40 k16
    exact X c1 c11 k5
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c17 k25
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c5 c40 k16
    exact X c5 c25 k14
    exact X c11 c40 k27
    exact X c30 c31 k57
    exact X c17 c31 k40
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 11) with c11|c11|c11
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c11 k5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c5 c40 k16
    rcases f (d 11) with c11|c11|c11
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c5 c39 k15
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c1 c11 k5
    exact X c11 c40 k27
    exact X c5 c25 k14
    exact X c1 c2 k4
    exact X c28 c37 k55
    exact X c16 c33 k38
    exact X c2 c29 k10
    exact X c18 c19 k41
    exact X c12 c19 k29
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    rcases f (d 32) with c32|c32|c32
    rcases f (d 24) with c24|c24|c24
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c36 c39 k63
    exact X c13 c24 k32
    exact X c20 c32 k44
    exact X c10 c32 k23
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c19 k29
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    exact X c20 c32 k44
    rcases f (d 36) with c36|c36|c36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c8 c22 k17
    exact X c10 c32 k23
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c5 c25 k14
    exact X c16 c33 k38
    exact X c8 c29 k18
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c11 c17 k25
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    exact X c9 c19 k20
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    exact X c12 c19 k29
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c11 c39 k26
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c21 c37 k48
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 10) with c10|c10|c10
    exact X c10 c38 k24
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c22 c36 k49
    exact X c1 c36 k7
    exact X c8 c22 k17
    exact X c16 c29 k37
    exact X c28 c33 k54
    exact X c25 c37 k52
    exact X c5 c40 k16
    exact X c1 c11 k5
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 11) with c11|c11|c11
    exact X c11 c39 k26
    exact X c11 c40 k27
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    exact X c17 c31 k40
    exact X c11 c17 k25
    exact X c18 c31 k42
    exact X c1 c2 k4
    exact X c1 c11 k5
    exact X c5 c40 k16
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c16 c29 k37
    exact X c8 c29 k18
    exact X c2 c18 k8
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 16) with c16|c16|c16
    exact X c16 c38 k39
    rcases f (d 28) with c28|c28|c28
    exact X c28 c38 k56
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c28 c37 k55
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 25) with c25|c25|c25
    exact X c25 c38 k53
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 40) with c40|c40|c40
    exact X c38 c40 k64
    rcases f (d 11) with c11|c11|c11
    exact X c11 c39 k26
    exact X c11 c40 k27
    rcases f (d 17) with c17|c17|c17
    exact X c38 c17 k65
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c17 c31 k40
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    exact X c30 c31 k57
    exact X c12 c19 k29
    exact X c14 c18 k34
    exact X c18 c31 k42
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 2) with c2|c2|c2
    rcases f (d 18) with c18|c18|c18
    exact X c2 c18 k8
    exact X c14 c18 k34
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    exact X c8 c38 k19
    exact X c8 c22 k17
    exact X c8 c29 k18
    exact X c22 c36 k49
    exact X c1 c2 k4
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    exact X c1 c31 k6
    rcases f (d 30) with c30|c30|c30
    exact X c30 c38 k58
    exact X c19 c30 k43
    exact X c30 c31 k57
    exact X c14 c29 k35
    exact X c2 c29 k10
    exact X c12 c19 k29
    exact X c14 c18 k34
    exact X c2 c18 k8
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c1 c11 k5
    exact X c11 c17 k25
    exact X c5 c40 k16
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c25 c37 k52
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c21 c37 k48
    exact X c28 c33 k54
    exact X c16 c33 k38
    exact X c12 c14 k28
    exact X c13 c20 k31
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c13 c35 k33
    exact X c4 c38 k12
    rcases f (d 9) with c9|c9|c9
    exact X c0 c9 k1
    rcases f (d 12) with c12|c12|c12
    exact X c0 c12 k2
    rcases f (d 13) with c13|c13|c13
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c30 c38 k58
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 1) with c1|c1|c1
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    rcases f (d 11) with c11|c11|c11
    rcases f (d 16) with c16|c16|c16
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c21 c35 k47
    exact X c5 c40 k16
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c1 c11 k5
    exact X c11 c39 k26
    exact X c1 c2 k4
    exact X c22 c36 k49
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    exact X c30 c38 k58
    exact X c9 c19 k20
    exact X c18 c19 k41
    exact X c12 c14 k28
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    exact X c9 c19 k20
    rcases f (d 2) with c2|c2|c2
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    rcases f (d 40) with c40|c40|c40
    exact X c5 c40 k16
    rcases f (d 11) with c11|c11|c11
    rcases f (d 1) with c1|c1|c1
    exact X c1 c11 k5
    exact X c1 c2 k4
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    exact X c17 c31 k40
    exact X c38 c17 k65
    exact X c1 c31 k6
    exact X c11 c40 k27
    exact X c11 c39 k26
    exact X c38 c40 k64
    exact X c5 c25 k14
    exact X c5 c21 k13
    exact X c25 c38 k53
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    rcases f (d 40) with c40|c40|c40
    rcases f (d 5) with c5|c5|c5
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 39) with c39|c39|c39
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c21 k13
    exact X c11 c39 k26
    exact X c5 c39 k15
    exact X c11 c40 k27
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c38 c17 k65
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    exact X c1 c31 k6
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c39 k51
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c17 c31 k40
    exact X c1 c11 k5
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c1 c2 k4
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    exact X c25 c37 k52
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 34) with c34|c34|c34
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    exact X c25 c37 k52
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 34) with c34|c34|c34
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c12 c34 k30
    exact X c34 c37 k62
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c30 c38 k58
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c14 c29 k35
    exact X c2 c18 k8
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    rcases f (d 40) with c40|c40|c40
    rcases f (d 5) with c5|c5|c5
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 39) with c39|c39|c39
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c21 k13
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c21 k13
    exact X c11 c39 k26
    exact X c5 c39 k15
    exact X c11 c40 k27
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c17 c31 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c32 c36 k59
    exact X c2 c22 k9
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c39 k51
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 34) with c34|c34|c34
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c21 c37 k48
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c39 k51
    exact X c14 c33 k36
    exact X c12 c34 k30
    exact X c34 c35 k61
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    rcases f (d 22) with c22|c22|c22
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c1 c36 k7
    exact X c36 c39 k63
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 21) with c21|c21|c21
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c39 k15
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c5 c21 k13
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c21 c24 k46
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c34 c35 k61
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c20 c32 k44
    exact X c32 c36 k59
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c1 c2 k4
    exact X c14 c18 k34
    exact X c20 c38 k45
    exact X c4 c13 k11
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c30 c38 k58
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k46
    exact X c21 c35 k47
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c39 k26
    rcases f (d 20) with c20|c20|c20
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c20 c32 k44
    exact X c13 c20 k31
    exact X c5 c39 k15
    exact X c5 c21 k13
    exact X c36 c39 k63
    exact X c24 c32 k50
    exact X c13 c24 k32
    exact X c32 c36 k59
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 33) with c33|c33|c33
    exact X c14 c33 k36
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c33 c34 k60
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    exact X c30 c38 k58
    exact X c9 c19 k20
    exact X c18 c19 k41
    exact X c12 c14 k28
    rcases f (d 18) with c18|c18|c18
    rcases f (d 19) with c19|c19|c19
    exact X c18 c19 k41
    exact X c9 c19 k20
    rcases f (d 2) with c2|c2|c2
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    rcases f (d 37) with c37|c37|c37
    rcases f (d 21) with c21|c21|c21
    exact X c21 c37 k48
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c25 c37 k52
    rcases f (d 5) with c5|c5|c5
    rcases f (d 40) with c40|c40|c40
    exact X c5 c40 k16
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    exact X c11 c40 k27
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 22) with c22|c22|c22
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    exact X c17 c31 k40
    exact X c38 c17 k65
    exact X c1 c31 k6
    exact X c11 c40 k27
    exact X c1 c11 k5
    exact X c38 c40 k64
    exact X c5 c25 k14
    exact X c5 c21 k13
    exact X c25 c38 k53
    exact X c28 c37 k55
    exact X c34 c37 k62
    exact X c28 c38 k56
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 1) with c1|c1|c1
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    rcases f (d 40) with c40|c40|c40
    rcases f (d 5) with c5|c5|c5
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c11 c39 k26
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c38 c17 k65
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c40 k16
    exact X c11 c40 k27
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    rcases f (d 22) with c22|c22|c22
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c20 c32 k44
    exact X c13 c20 k31
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    rcases f (d 31) with c31|c31|c31
    exact X c18 c31 k42
    exact X c1 c31 k6
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    rcases f (d 16) with c16|c16|c16
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c36 c39 k63
    exact X c8 c22 k17
    exact X c2 c22 k9
    exact X c8 c38 k19
    exact X c16 c29 k37
    exact X c2 c29 k10
    exact X c16 c38 k39
    exact X c28 c33 k54
    exact X c14 c33 k36
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c17 c31 k40
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    rcases f (d 16) with c16|c16|c16
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c8 c22 k17
    exact X c2 c22 k9
    exact X c8 c38 k19
    exact X c16 c29 k37
    exact X c2 c29 k10
    exact X c16 c38 k39
    exact X c28 c33 k54
    exact X c14 c33 k36
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 20) with c20|c20|c20
    exact X c20 c32 k44
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c20 k31
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c1 c2 k4
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    rcases f (d 8) with c8|c8|c8
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 28) with c28|c28|c28
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 30) with c30|c30|c30
    exact X c30 c31 k57
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c28 c37 k55
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c30 c38 k58
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c14 c29 k35
    exact X c2 c18 k8
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 11) with c11|c11|c11
    exact X c1 c11 k5
    rcases f (d 17) with c17|c17|c17
    rcases f (d 40) with c40|c40|c40
    rcases f (d 5) with c5|c5|c5
    exact X c5 c40 k16
    rcases f (d 25) with c25|c25|c25
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c13 c24 k32
    exact X c5 c21 k13
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c11 c39 k26
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c11 c40 k27
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c17 c31 k40
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c40 k16
    exact X c11 c40 k27
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    rcases f (d 22) with c22|c22|c22
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c20 c32 k44
    exact X c13 c20 k31
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c30 c31 k57
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 5) with c5|c5|c5
    exact X c5 c21 k13
    rcases f (d 25) with c25|c25|c25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c5 c40 k16
    exact X c11 c40 k27
    exact X c5 c25 k14
    exact X c25 c38 k53
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c10 c38 k24
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c36 c39 k63
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    rcases f (d 22) with c22|c22|c22
    exact X c10 c22 k22
    rcases f (d 8) with c8|c8|c8
    rcases f (d 29) with c29|c29|c29
    exact X c8 c29 k18
    rcases f (d 16) with c16|c16|c16
    rcases f (d 33) with c33|c33|c33
    exact X c16 c33 k38
    rcases f (d 20) with c20|c20|c20
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    exact X c28 c33 k54
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c20 c32 k44
    exact X c13 c20 k31
    exact X c14 c33 k36
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c2 c29 k10
    exact X c8 c22 k17
    exact X c8 c38 k19
    exact X c2 c22 k9
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    rcases f (d 33) with c33|c33|c33
    exact X c28 c33 k54
    rcases f (d 16) with c16|c16|c16
    rcases f (d 29) with c29|c29|c29
    exact X c16 c29 k37
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    exact X c16 c33 k38
    exact X c16 c38 k39
    exact X c14 c33 k36
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    rcases f (d 16) with c16|c16|c16
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c36 c39 k63
    exact X c8 c22 k17
    exact X c2 c22 k9
    exact X c8 c38 k19
    exact X c16 c29 k37
    exact X c2 c29 k10
    exact X c16 c38 k39
    exact X c28 c33 k54
    exact X c14 c33 k36
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    rcases f (d 16) with c16|c16|c16
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c8 c22 k17
    exact X c2 c22 k9
    exact X c8 c38 k19
    exact X c16 c29 k37
    exact X c2 c29 k10
    exact X c16 c38 k39
    exact X c28 c33 k54
    exact X c14 c33 k36
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 20) with c20|c20|c20
    exact X c20 c32 k44
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c20 k31
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c30 c38 k58
    exact X c9 c19 k20
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 37) with c37|c37|c37
    exact X c21 c37 k48
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c34 c37 k62
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 5) with c5|c5|c5
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    rcases f (d 24) with c24|c24|c24
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 37) with c37|c37|c37
    rcases f (d 34) with c34|c34|c34
    exact X c34 c37 k62
    exact X c12 c34 k30
    rcases f (d 28) with c28|c28|c28
    exact X c28 c37 k55
    rcases f (d 33) with c33|c33|c33
    rcases f (d 16) with c16|c16|c16
    exact X c16 c33 k38
    rcases f (d 29) with c29|c29|c29
    rcases f (d 8) with c8|c8|c8
    exact X c8 c29 k18
    rcases f (d 22) with c22|c22|c22
    rcases f (d 36) with c36|c36|c36
    exact X c22 c36 k49
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    exact X c24 c32 k50
    rcases f (d 10) with c10|c10|c10
    exact X c10 c22 k22
    exact X c10 c32 k23
    exact X c10 c38 k24
    exact X c32 c36 k59
    exact X c8 c22 k17
    exact X c2 c22 k9
    exact X c8 c38 k19
    exact X c16 c29 k37
    exact X c2 c29 k10
    exact X c16 c38 k39
    exact X c28 c33 k54
    exact X c14 c33 k36
    exact X c28 c38 k56
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c25 c38 k53
    exact X c24 c39 k51
    exact X c13 c24 k32
    exact X c11 c39 k26
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    rcases f (d 22) with c22|c22|c22
    rcases f (d 8) with c8|c8|c8
    exact X c8 c22 k17
    rcases f (d 29) with c29|c29|c29
    rcases f (d 16) with c16|c16|c16
    exact X c16 c29 k37
    rcases f (d 33) with c33|c33|c33
    rcases f (d 34) with c34|c34|c34
    exact X c33 c34 k60
    exact X c12 c34 k30
    rcases f (d 20) with c20|c20|c20
    exact X c20 c32 k44
    rcases f (d 25) with c25|c25|c25
    rcases f (d 37) with c37|c37|c37
    exact X c25 c37 k52
    rcases f (d 28) with c28|c28|c28
    exact X c28 c33 k54
    exact X c28 c37 k55
    exact X c28 c38 k56
    exact X c21 c37 k48
    exact X c5 c25 k14
    exact X c25 c38 k53
    exact X c13 c20 k31
    exact X c16 c33 k38
    exact X c14 c33 k36
    exact X c16 c38 k39
    exact X c8 c29 k18
    exact X c2 c29 k10
    exact X c8 c38 k19
    exact X c10 c22 k22
    exact X c2 c22 k9
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c14 c18 k34
    exact X c13 c35 k33
    rcases f (d 19) with c19|c19|c19
    rcases f (d 30) with c30|c30|c30
    exact X c19 c30 k43
    rcases f (d 13) with c13|c13|c13
    rcases f (d 20) with c20|c20|c20
    exact X c13 c20 k31
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 1) with c1|c1|c1
    exact X c1 c36 k7
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    rcases f (d 11) with c11|c11|c11
    rcases f (d 16) with c16|c16|c16
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c24 k46
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c5 c40 k16
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c1 c11 k5
    exact X c11 c39 k26
    exact X c1 c2 k4
    exact X c22 c36 k49
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c38 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    rcases f (d 18) with c18|c18|c18
    exact X c18 c19 k41
    exact X c14 c18 k34
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c22 c36 k49
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 8) with c8|c8|c8
    rcases f (d 10) with c10|c10|c10
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c24 c32 k50
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c8 c22 k17
    exact X c8 c29 k18
    rcases f (d 36) with c36|c36|c36
    rcases f (d 32) with c32|c32|c32
    exact X c32 c36 k59
    exact X c20 c32 k44
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c24 c32 k50
    exact X c1 c36 k7
    exact X c22 c36 k49
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    exact X c21 c35 k47
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    rcases f (d 39) with c39|c39|c39
    exact X c5 c39 k15
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    exact X c25 c37 k52
    exact X c21 c37 k48
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c21 c35 k47
    exact X c21 c24 k46
    exact X c25 c38 k53
    exact X c5 c40 k16
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    rcases f (d 24) with c24|c24|c24
    exact X c13 c24 k32
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    rcases f (d 36) with c36|c36|c36
    exact X c32 c36 k59
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c20 c32 k44
    exact X c24 c32 k50
    exact X c5 c39 k15
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    exact X c12 c14 k28
    exact X c20 c38 k45
    exact X c4 c13 k11
    rcases f (d 35) with c35|c35|c35
    exact X c0 c35 k3
    rcases f (d 34) with c34|c34|c34
    rcases f (d 14) with c14|c14|c14
    rcases f (d 18) with c18|c18|c18
    exact X c14 c18 k34
    rcases f (d 2) with c2|c2|c2
    rcases f (d 1) with c1|c1|c1
    exact X c1 c2 k4
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c18 c31 k42
    exact X c1 c31 k6
    exact X c2 c18 k8
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    rcases f (d 8) with c8|c8|c8
    rcases f (d 22) with c22|c22|c22
    exact X c8 c22 k17
    rcases f (d 10) with c10|c10|c10
    rcases f (d 16) with c16|c16|c16
    rcases f (d 1) with c1|c1|c1
    rcases f (d 31) with c31|c31|c31
    exact X c1 c31 k6
    exact X c18 c31 k42
    rcases f (d 36) with c36|c36|c36
    exact X c1 c36 k7
    exact X c22 c36 k49
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    rcases f (d 24) with c24|c24|c24
    rcases f (d 21) with c21|c21|c21
    exact X c21 c24 k46
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k51
    rcases f (d 5) with c5|c5|c5
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c5 c39 k15
    exact X c5 c21 k13
    exact X c36 c39 k63
    exact X c21 c37 k48
    exact X c24 c32 k50
    exact X c13 c24 k32
    exact X c32 c36 k59
    rcases f (d 11) with c11|c11|c11
    rcases f (d 17) with c17|c17|c17
    exact X c11 c17 k25
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c38 c17 k65
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    rcases f (d 39) with c39|c39|c39
    exact X c36 c39 k63
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 32) with c32|c32|c32
    exact X c10 c32 k23
    exact X c24 c32 k50
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    exact X c32 c36 k59
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c1 c2 k4
    exact X c16 c29 k37
    exact X c16 c38 k39
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c2 c22 k9
    exact X c8 c29 k18
    exact X c8 c38 k19
    exact X c2 c29 k10
    rcases f (d 31) with c31|c31|c31
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    rcases f (d 29) with c29|c29|c29
    exact X c14 c29 k35
    exact X c2 c29 k10
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    rcases f (d 18) with c18|c18|c18
    exact X c18 c19 k41
    exact X c14 c18 k34
    rcases f (d 31) with c31|c31|c31
    rcases f (d 33) with c33|c33|c33
    exact X c33 c34 k60
    exact X c14 c33 k36
    rcases f (d 17) with c17|c17|c17
    exact X c17 c31 k40
    rcases f (d 1) with c1|c1|c1
    exact X c1 c31 k6
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c38 c40 k64
    exact X c1 c11 k5
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c24 c39 k51
    exact X c11 c39 k26
    exact X c13 c24 k32
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    rcases f (d 5) with c5|c5|c5
    exact X c5 c25 k14
    rcases f (d 39) with c39|c39|c39
    rcases f (d 24) with c24|c24|c24
    exact X c24 c39 k51
    rcases f (d 36) with c36|c36|c36
    exact X c36 c39 k63
    exact X c1 c36 k7
    rcases f (d 22) with c22|c22|c22
    exact X c2 c22 k9
    rcases f (d 32) with c32|c32|c32
    rcases f (d 10) with c10|c10|c10
    exact X c10 c32 k23
    exact X c10 c22 k22
    exact X c10 c38 k24
    exact X c24 c32 k50
    exact X c32 c36 k59
    exact X c22 c36 k49
    exact X c13 c24 k32
    exact X c5 c39 k15
    exact X c11 c39 k26
    exact X c5 c21 k13
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c1 c2 k4
    exact X c2 c18 k8
    rcases f (d 11) with c11|c11|c11
    rcases f (d 40) with c40|c40|c40
    exact X c11 c40 k27
    rcases f (d 2) with c2|c2|c2
    rcases f (d 29) with c29|c29|c29
    exact X c2 c29 k10
    exact X c14 c29 k35
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    rcases f (d 5) with c5|c5|c5
    rcases f (d 21) with c21|c21|c21
    exact X c5 c21 k13
    exact X c21 c35 k47
    rcases f (d 37) with c37|c37|c37
    exact X c34 c37 k62
    rcases f (d 25) with c25|c25|c25
    exact X c5 c25 k14
    exact X c25 c37 k52
    exact X c25 c38 k53
    exact X c21 c37 k48
    exact X c5 c40 k16
    rcases f (d 21) with c21|c21|c21
    rcases f (d 24) with c24|c24|c24
    exact X c21 c24 k46
    rcases f (d 39) with c39|c39|c39
    exact X c11 c39 k26
    exact X c24 c39 k51
    exact X c5 c39 k15
    exact X c13 c24 k32
    exact X c21 c35 k47
    exact X c5 c21 k13
    exact X c1 c2 k4
    exact X c38 c40 k64
    exact X c11 c17 k25
    exact X c1 c11 k5
    exact X c38 c17 k65
    exact X c30 c31 k57
    exact X c18 c31 k42
    exact X c12 c14 k28
    exact X c34 c35 k61
    exact X c12 c34 k30
    exact X c13 c35 k33
    exact X c30 c38 k58
    exact X c9 c19 k20
    exact X c12 c19 k29
    exact X c9 c38 k21
  exact h45 (e1.symm.trans e2)
