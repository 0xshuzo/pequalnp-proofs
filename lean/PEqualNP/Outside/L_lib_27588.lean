import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27588_aux

def perm (p q r : Fin 3) : Fin 3 := if r = p then 0 else if r = q then 1 else 2

theorem perm_inj : ∀ p q r s : Fin 3, p ≠ q → perm p q r = perm p q s → r = s := by decide

theorem perm_p : ∀ p q : Fin 3, perm p q p = 0 := by decide

theorem perm_q : ∀ p q : Fin 3, p ≠ q → perm p q q = 1 := by decide

end PEqualNP.Outside.L_lib_27588_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27588 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 14), (0, 25), (0, 48), (1, 7), (1, 16), (1, 27), (1, 32), (2, 8), (2, 20), (2, 33), (2, 42), (3, 14), (3, 22), (3, 30), (4, 5), (4, 20), (4, 29), (4, 31), (4, 42), (4, 43), (5, 7), (5, 32), (6, 17), (6, 30), (6, 34), (6, 48), (7, 28), (7, 46), (8, 16), (8, 23), (8, 32), (9, 14), (9, 30), (9, 48), (10, 15), (10, 21), (10, 37), (11, 12), (11, 13), (11, 36), (11, 41), (12, 14), (12, 25), (13, 19), (13, 25), (13, 37), (13, 44), (14, 17), (14, 18), (14, 19), (14, 28), (14, 34), (14, 36), (14, 45), (15, 37), (15, 38), (15, 44), (16, 24), (16, 35), (17, 29), (18, 22), (18, 41), (19, 41), (20, 32), (21, 38), (21, 45), (22, 29), (22, 31), (23, 24), (23, 27), (23, 33), (24, 39), (24, 46), (25, 26), (26, 34), (26, 45), (26, 48), (27, 35), (27, 46), (28, 47), (29, 30), (31, 36), (31, 41), (33, 35), (33, 40), (35, 39), (37, 44), (38, 44), (39, 40), (39, 47), (40, 42), (40, 43), (43, 47), (46, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have h0 : c 0 ≠ c 14 := h (0, 14) (by simp)
  have h1 : c 0 ≠ c 25 := h (0, 25) (by simp)
  have h2 : c 0 ≠ c 48 := h (0, 48) (by simp)
  have h3 : c 1 ≠ c 7 := h (1, 7) (by simp)
  have h4 : c 1 ≠ c 16 := h (1, 16) (by simp)
  have h5 : c 1 ≠ c 27 := h (1, 27) (by simp)
  have h6 : c 1 ≠ c 32 := h (1, 32) (by simp)
  have h7 : c 2 ≠ c 8 := h (2, 8) (by simp)
  have h8 : c 2 ≠ c 20 := h (2, 20) (by simp)
  have h9 : c 2 ≠ c 33 := h (2, 33) (by simp)
  have h10 : c 2 ≠ c 42 := h (2, 42) (by simp)
  have h11 : c 3 ≠ c 14 := h (3, 14) (by simp)
  have h12 : c 3 ≠ c 22 := h (3, 22) (by simp)
  have h13 : c 3 ≠ c 30 := h (3, 30) (by simp)
  have h14 : c 4 ≠ c 5 := h (4, 5) (by simp)
  have h15 : c 4 ≠ c 20 := h (4, 20) (by simp)
  have h16 : c 4 ≠ c 29 := h (4, 29) (by simp)
  have h17 : c 4 ≠ c 31 := h (4, 31) (by simp)
  have h18 : c 4 ≠ c 42 := h (4, 42) (by simp)
  have h19 : c 4 ≠ c 43 := h (4, 43) (by simp)
  have h20 : c 5 ≠ c 7 := h (5, 7) (by simp)
  have h21 : c 5 ≠ c 32 := h (5, 32) (by simp)
  have h22 : c 6 ≠ c 17 := h (6, 17) (by simp)
  have h23 : c 6 ≠ c 30 := h (6, 30) (by simp)
  have h24 : c 6 ≠ c 34 := h (6, 34) (by simp)
  have h25 : c 6 ≠ c 48 := h (6, 48) (by simp)
  have h26 : c 7 ≠ c 28 := h (7, 28) (by simp)
  have h27 : c 7 ≠ c 46 := h (7, 46) (by simp)
  have h28 : c 8 ≠ c 16 := h (8, 16) (by simp)
  have h29 : c 8 ≠ c 23 := h (8, 23) (by simp)
  have h30 : c 8 ≠ c 32 := h (8, 32) (by simp)
  have h31 : c 9 ≠ c 14 := h (9, 14) (by simp)
  have h32 : c 9 ≠ c 30 := h (9, 30) (by simp)
  have h33 : c 9 ≠ c 48 := h (9, 48) (by simp)
  have h34 : c 10 ≠ c 15 := h (10, 15) (by simp)
  have h35 : c 10 ≠ c 21 := h (10, 21) (by simp)
  have h36 : c 10 ≠ c 37 := h (10, 37) (by simp)
  have h37 : c 11 ≠ c 12 := h (11, 12) (by simp)
  have h38 : c 11 ≠ c 13 := h (11, 13) (by simp)
  have h39 : c 11 ≠ c 36 := h (11, 36) (by simp)
  have h40 : c 11 ≠ c 41 := h (11, 41) (by simp)
  have h41 : c 12 ≠ c 14 := h (12, 14) (by simp)
  have h42 : c 12 ≠ c 25 := h (12, 25) (by simp)
  have h43 : c 13 ≠ c 19 := h (13, 19) (by simp)
  have h44 : c 13 ≠ c 25 := h (13, 25) (by simp)
  have h45 : c 13 ≠ c 37 := h (13, 37) (by simp)
  have h46 : c 13 ≠ c 44 := h (13, 44) (by simp)
  have h47 : c 14 ≠ c 17 := h (14, 17) (by simp)
  have h48 : c 14 ≠ c 18 := h (14, 18) (by simp)
  have h49 : c 14 ≠ c 19 := h (14, 19) (by simp)
  have h50 : c 14 ≠ c 28 := h (14, 28) (by simp)
  have h51 : c 14 ≠ c 34 := h (14, 34) (by simp)
  have h52 : c 14 ≠ c 36 := h (14, 36) (by simp)
  have h53 : c 14 ≠ c 45 := h (14, 45) (by simp)
  have h54 : c 15 ≠ c 37 := h (15, 37) (by simp)
  have h55 : c 15 ≠ c 38 := h (15, 38) (by simp)
  have h56 : c 15 ≠ c 44 := h (15, 44) (by simp)
  have h57 : c 16 ≠ c 24 := h (16, 24) (by simp)
  have h58 : c 16 ≠ c 35 := h (16, 35) (by simp)
  have h59 : c 17 ≠ c 29 := h (17, 29) (by simp)
  have h60 : c 18 ≠ c 22 := h (18, 22) (by simp)
  have h61 : c 18 ≠ c 41 := h (18, 41) (by simp)
  have h62 : c 19 ≠ c 41 := h (19, 41) (by simp)
  have h63 : c 20 ≠ c 32 := h (20, 32) (by simp)
  have h64 : c 21 ≠ c 38 := h (21, 38) (by simp)
  have h65 : c 21 ≠ c 45 := h (21, 45) (by simp)
  have h66 : c 22 ≠ c 29 := h (22, 29) (by simp)
  have h67 : c 22 ≠ c 31 := h (22, 31) (by simp)
  have h68 : c 23 ≠ c 24 := h (23, 24) (by simp)
  have h69 : c 23 ≠ c 27 := h (23, 27) (by simp)
  have h70 : c 23 ≠ c 33 := h (23, 33) (by simp)
  have h71 : c 24 ≠ c 39 := h (24, 39) (by simp)
  have h72 : c 24 ≠ c 46 := h (24, 46) (by simp)
  have h73 : c 25 ≠ c 26 := h (25, 26) (by simp)
  have h74 : c 26 ≠ c 34 := h (26, 34) (by simp)
  have h75 : c 26 ≠ c 45 := h (26, 45) (by simp)
  have h76 : c 26 ≠ c 48 := h (26, 48) (by simp)
  have h77 : c 27 ≠ c 35 := h (27, 35) (by simp)
  have h78 : c 27 ≠ c 46 := h (27, 46) (by simp)
  have h79 : c 28 ≠ c 47 := h (28, 47) (by simp)
  have h80 : c 29 ≠ c 30 := h (29, 30) (by simp)
  have h81 : c 31 ≠ c 36 := h (31, 36) (by simp)
  have h82 : c 31 ≠ c 41 := h (31, 41) (by simp)
  have h83 : c 33 ≠ c 35 := h (33, 35) (by simp)
  have h84 : c 33 ≠ c 40 := h (33, 40) (by simp)
  have h85 : c 35 ≠ c 39 := h (35, 39) (by simp)
  have h86 : c 37 ≠ c 44 := h (37, 44) (by simp)
  have h87 : c 38 ≠ c 44 := h (38, 44) (by simp)
  have h88 : c 39 ≠ c 40 := h (39, 40) (by simp)
  have h89 : c 39 ≠ c 47 := h (39, 47) (by simp)
  have h90 : c 40 ≠ c 42 := h (40, 42) (by simp)
  have h91 : c 40 ≠ c 43 := h (40, 43) (by simp)
  have h92 : c 43 ≠ c 47 := h (43, 47) (by simp)
  have h93 : c 46 ≠ c 47 := h (46, 47) (by simp)
  have e1 : c 4 = c 14 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27588_aux.perm (c 0) (c 14) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 0 ≠ d 14 := by rw [hd, hd]; exact fun e => h0 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k1 : d 0 ≠ d 25 := by rw [hd, hd]; exact fun e => h1 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k2 : d 0 ≠ d 48 := by rw [hd, hd]; exact fun e => h2 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k3 : d 3 ≠ d 14 := by rw [hd, hd]; exact fun e => h11 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k4 : d 3 ≠ d 22 := by rw [hd, hd]; exact fun e => h12 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k5 : d 3 ≠ d 30 := by rw [hd, hd]; exact fun e => h13 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k6 : d 4 ≠ d 29 := by rw [hd, hd]; exact fun e => h16 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k7 : d 4 ≠ d 31 := by rw [hd, hd]; exact fun e => h17 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k8 : d 6 ≠ d 17 := by rw [hd, hd]; exact fun e => h22 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k9 : d 6 ≠ d 30 := by rw [hd, hd]; exact fun e => h23 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k10 : d 6 ≠ d 34 := by rw [hd, hd]; exact fun e => h24 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k11 : d 6 ≠ d 48 := by rw [hd, hd]; exact fun e => h25 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k12 : d 9 ≠ d 14 := by rw [hd, hd]; exact fun e => h31 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k13 : d 9 ≠ d 30 := by rw [hd, hd]; exact fun e => h32 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k14 : d 9 ≠ d 48 := by rw [hd, hd]; exact fun e => h33 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k15 : d 10 ≠ d 15 := by rw [hd, hd]; exact fun e => h34 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k16 : d 10 ≠ d 21 := by rw [hd, hd]; exact fun e => h35 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k17 : d 10 ≠ d 37 := by rw [hd, hd]; exact fun e => h36 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k18 : d 11 ≠ d 12 := by rw [hd, hd]; exact fun e => h37 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k19 : d 11 ≠ d 13 := by rw [hd, hd]; exact fun e => h38 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k20 : d 11 ≠ d 36 := by rw [hd, hd]; exact fun e => h39 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k21 : d 11 ≠ d 41 := by rw [hd, hd]; exact fun e => h40 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k22 : d 12 ≠ d 14 := by rw [hd, hd]; exact fun e => h41 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k23 : d 12 ≠ d 25 := by rw [hd, hd]; exact fun e => h42 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k24 : d 13 ≠ d 19 := by rw [hd, hd]; exact fun e => h43 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k25 : d 13 ≠ d 25 := by rw [hd, hd]; exact fun e => h44 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k26 : d 13 ≠ d 37 := by rw [hd, hd]; exact fun e => h45 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k27 : d 13 ≠ d 44 := by rw [hd, hd]; exact fun e => h46 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k28 : d 14 ≠ d 17 := by rw [hd, hd]; exact fun e => h47 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k29 : d 14 ≠ d 18 := by rw [hd, hd]; exact fun e => h48 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k30 : d 14 ≠ d 19 := by rw [hd, hd]; exact fun e => h49 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k31 : d 14 ≠ d 34 := by rw [hd, hd]; exact fun e => h51 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k32 : d 14 ≠ d 36 := by rw [hd, hd]; exact fun e => h52 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k33 : d 14 ≠ d 45 := by rw [hd, hd]; exact fun e => h53 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k34 : d 15 ≠ d 37 := by rw [hd, hd]; exact fun e => h54 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k35 : d 15 ≠ d 38 := by rw [hd, hd]; exact fun e => h55 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k36 : d 15 ≠ d 44 := by rw [hd, hd]; exact fun e => h56 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k37 : d 17 ≠ d 29 := by rw [hd, hd]; exact fun e => h59 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k38 : d 18 ≠ d 22 := by rw [hd, hd]; exact fun e => h60 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k39 : d 18 ≠ d 41 := by rw [hd, hd]; exact fun e => h61 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k40 : d 19 ≠ d 41 := by rw [hd, hd]; exact fun e => h62 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k41 : d 21 ≠ d 38 := by rw [hd, hd]; exact fun e => h64 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k42 : d 21 ≠ d 45 := by rw [hd, hd]; exact fun e => h65 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k43 : d 22 ≠ d 29 := by rw [hd, hd]; exact fun e => h66 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k44 : d 22 ≠ d 31 := by rw [hd, hd]; exact fun e => h67 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k45 : d 25 ≠ d 26 := by rw [hd, hd]; exact fun e => h73 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k46 : d 26 ≠ d 34 := by rw [hd, hd]; exact fun e => h74 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k47 : d 26 ≠ d 45 := by rw [hd, hd]; exact fun e => h75 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k48 : d 26 ≠ d 48 := by rw [hd, hd]; exact fun e => h76 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k49 : d 29 ≠ d 30 := by rw [hd, hd]; exact fun e => h80 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k50 : d 31 ≠ d 36 := by rw [hd, hd]; exact fun e => h81 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k51 : d 31 ≠ d 41 := by rw [hd, hd]; exact fun e => h82 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k52 : d 37 ≠ d 44 := by rw [hd, hd]; exact fun e => h86 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k53 : d 38 ≠ d 44 := by rw [hd, hd]; exact fun e => h87 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have k54 : d 4 ≠ d 14 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h0 e)
    have c0 : d 0 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27588_aux.perm_p _ _
    have c14 : d 14 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27588_aux.perm_q _ _ h0
    rcases f (d 25) with c25|c25|c25
    exact X c0 c25 k1
    rcases f (d 13) with c13|c13|c13
    rcases f (d 19) with c19|c19|c19
    exact X c13 c19 k24
    exact X c14 c19 k30
    rcases f (d 11) with c11|c11|c11
    exact X c11 c13 k19
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    rcases f (d 22) with c22|c22|c22
    rcases f (d 3) with c3|c3|c3
    exact X c3 c22 k4
    exact X c3 c14 k3
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    rcases f (d 29) with c29|c29|c29
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    exact X c17 c29 k37
    exact X c3 c30 k5
    rcases f (d 30) with c30|c30|c30
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c30 k9
    exact X c3 c30 k5
    exact X c6 c34 k10
    exact X c25 c26 k45
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 34) with c34|c34|c34
    rcases f (d 6) with c6|c6|c6
    exact X c6 c34 k10
    exact X c6 c48 k11
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 31) with c31|c31|c31
    exact X c22 c31 k44
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 4) with c4|c4|c4
    rcases f (d 36) with c36|c36|c36
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c11 c36 k20
    exact X c31 c36 k50
    exact X c4 c29 k6
    exact X c4 c31 k7
    exact X c29 c30 k49
    exact X c3 c30 k5
    rcases f (d 4) with c4|c4|c4
    rcases f (d 30) with c30|c30|c30
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 36) with c36|c36|c36
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c11 c36 k20
    exact X c31 c36 k50
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 36) with c36|c36|c36
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c11 c36 k20
    exact X c31 c36 k50
    exact X c3 c30 k5
    exact X c4 c14 k54
    exact X c4 c29 k6
    exact X c14 c45 k33
    exact X c26 c45 k47
    exact X c14 c17 k28
    exact X c6 c17 k8
    exact X c14 c34 k31
    exact X c26 c34 k46
    exact X c26 c48 k48
    rcases f (d 31) with c31|c31|c31
    exact X c31 c41 k51
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    rcases f (d 29) with c29|c29|c29
    exact X c4 c29 k6
    exact X c22 c29 k43
    rcases f (d 17) with c17|c17|c17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 6) with c6|c6|c6
    exact X c6 c17 k8
    rcases f (d 30) with c30|c30|c30
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 34) with c34|c34|c34
    rcases f (d 26) with c26|c26|c26
    exact X c26 c34 k46
    exact X c25 c26 k45
    rcases f (d 45) with c45|c45|c45
    rcases f (d 30) with c30|c30|c30
    rcases f (d 3) with c3|c3|c3
    exact X c3 c30 k5
    exact X c3 c14 k3
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c6 c30 k9
    exact X c14 c45 k33
    exact X c26 c45 k47
    exact X c14 c34 k31
    exact X c6 c34 k10
    exact X c6 c48 k11
    exact X c11 c36 k20
    exact X c31 c36 k50
    exact X c14 c17 k28
    exact X c17 c29 k37
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c18 c22 k38
    exact X c11 c41 k21
    exact X c19 c41 k40
    rcases f (d 12) with c12|c12|c12
    rcases f (d 36) with c36|c36|c36
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c4 c31 k7
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c34 k10
    exact X c25 c26 k45
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 34) with c34|c34|c34
    rcases f (d 6) with c6|c6|c6
    exact X c6 c34 k10
    exact X c6 c48 k11
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    rcases f (d 3) with c3|c3|c3
    exact X c3 c30 k5
    exact X c3 c14 k3
    rcases f (d 22) with c22|c22|c22
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 18) with c18|c18|c18
    exact X c18 c22 k38
    exact X c14 c18 k29
    rcases f (d 31) with c31|c31|c31
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c31 c41 k51
    exact X c11 c41 k21
    rcases f (d 4) with c4|c4|c4
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c4 c29 k6
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c3 c22 k4
    exact X c29 c30 k49
    exact X c6 c30 k9
    rcases f (d 4) with c4|c4|c4
    rcases f (d 22) with c22|c22|c22
    rcases f (d 3) with c3|c3|c3
    exact X c3 c22 k4
    exact X c3 c14 k3
    rcases f (d 18) with c18|c18|c18
    exact X c18 c22 k38
    exact X c14 c18 k29
    rcases f (d 30) with c30|c30|c30
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    rcases f (d 41) with c41|c41|c41
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c31 c41 k51
    exact X c11 c41 k21
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    rcases f (d 41) with c41|c41|c41
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c31 c41 k51
    exact X c11 c41 k21
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c3 c30 k5
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    exact X c22 c31 k44
    rcases f (d 30) with c30|c30|c30
    rcases f (d 3) with c3|c3|c3
    exact X c3 c30 k5
    exact X c3 c14 k3
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    rcases f (d 37) with c37|c37|c37
    exact X c13 c37 k26
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c10 c21 k16
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 44) with c44|c44|c44
    exact X c13 c44 k27
    rcases f (d 15) with c15|c15|c15
    rcases f (d 10) with c10|c10|c10
    exact X c10 c15 k15
    rcases f (d 21) with c21|c21|c21
    exact X c21 c45 k42
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c15 c38 k35
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c10 c37 k17
    exact X c15 c44 k36
    exact X c15 c37 k34
    exact X c37 c44 k52
    exact X c6 c30 k9
    exact X c22 c29 k43
    exact X c4 c14 k54
    exact X c4 c29 k6
    exact X c14 c45 k33
    exact X c26 c45 k47
    exact X c14 c17 k28
    exact X c6 c17 k8
    exact X c14 c34 k31
    exact X c26 c34 k46
    exact X c26 c48 k48
    exact X c14 c36 k32
    exact X c11 c36 k20
    exact X c12 c14 k22
    exact X c11 c12 k18
    exact X c13 c25 k25
    rcases f (d 19) with c19|c19|c19
    rcases f (d 11) with c11|c11|c11
    rcases f (d 12) with c12|c12|c12
    exact X c11 c12 k18
    exact X c12 c14 k22
    rcases f (d 36) with c36|c36|c36
    exact X c11 c36 k20
    exact X c14 c36 k32
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 3) with c3|c3|c3
    rcases f (d 9) with c9|c9|c9
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c22 c31 k44
    exact X c4 c31 k7
    rcases f (d 3) with c3|c3|c3
    rcases f (d 18) with c18|c18|c18
    rcases f (d 30) with c30|c30|c30
    exact X c3 c30 k5
    rcases f (d 31) with c31|c31|c31
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    rcases f (d 9) with c9|c9|c9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c3 c14 k3
    exact X c3 c22 k4
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 9) with c9|c9|c9
    rcases f (d 18) with c18|c18|c18
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c31 k7
    exact X c4 c29 k6
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c22 c31 k44
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 17) with c17|c17|c17
    exact X c17 c29 k37
    exact X c6 c17 k8
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c22 c31 k44
    exact X c31 c36 k50
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 18) with c18|c18|c18
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 17) with c17|c17|c17
    exact X c17 c29 k37
    exact X c6 c17 k8
    rcases f (d 31) with c31|c31|c31
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c31 k7
    exact X c4 c29 k6
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c22 c31 k44
    exact X c22 c29 k43
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c34 k10
    exact X c25 c26 k45
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 34) with c34|c34|c34
    rcases f (d 6) with c6|c6|c6
    exact X c6 c34 k10
    exact X c6 c48 k11
    rcases f (d 17) with c17|c17|c17
    rcases f (d 45) with c45|c45|c45
    rcases f (d 29) with c29|c29|c29
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    rcases f (d 3) with c3|c3|c3
    exact X c3 c30 k5
    exact X c3 c14 k3
    rcases f (d 22) with c22|c22|c22
    rcases f (d 31) with c31|c31|c31
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 18) with c18|c18|c18
    exact X c18 c22 k38
    exact X c14 c18 k29
    exact X c18 c41 k39
    exact X c31 c36 k50
    exact X c22 c29 k43
    exact X c3 c22 k4
    exact X c29 c30 k49
    exact X c6 c30 k9
    rcases f (d 4) with c4|c4|c4
    rcases f (d 31) with c31|c31|c31
    exact X c4 c31 k7
    rcases f (d 22) with c22|c22|c22
    rcases f (d 41) with c41|c41|c41
    exact X c11 c41 k21
    exact X c31 c41 k51
    rcases f (d 18) with c18|c18|c18
    exact X c18 c22 k38
    exact X c14 c18 k29
    exact X c18 c41 k39
    exact X c22 c31 k44
    exact X c22 c29 k43
    exact X c31 c36 k50
    exact X c4 c14 k54
    exact X c4 c29 k6
    exact X c14 c45 k33
    exact X c26 c45 k47
    exact X c14 c17 k28
    exact X c6 c17 k8
    exact X c14 c34 k31
    exact X c26 c34 k46
    exact X c26 c48 k48
    rcases f (d 41) with c41|c41|c41
    exact X c19 c41 k40
    exact X c11 c41 k21
    rcases f (d 18) with c18|c18|c18
    rcases f (d 22) with c22|c22|c22
    exact X c18 c22 k38
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c31 k7
    exact X c4 c14 k54
    rcases f (d 29) with c29|c29|c29
    rcases f (d 17) with c17|c17|c17
    exact X c17 c29 k37
    exact X c14 c17 k28
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 6) with c6|c6|c6
    rcases f (d 34) with c34|c34|c34
    exact X c6 c34 k10
    exact X c14 c34 k31
    rcases f (d 26) with c26|c26|c26
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 3) with c3|c3|c3
    rcases f (d 9) with c9|c9|c9
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c25 c26 k45
    exact X c26 c34 k46
    rcases f (d 30) with c30|c30|c30
    exact X c29 c30 k49
    exact X c6 c30 k9
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 26) with c26|c26|c26
    rcases f (d 3) with c3|c3|c3
    rcases f (d 9) with c9|c9|c9
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c6 c34 k10
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c25 c26 k45
    exact X c26 c48 k48
    exact X c6 c17 k8
    exact X c22 c29 k43
    exact X c4 c29 k6
    exact X c22 c31 k44
    exact X c31 c41 k51
    rcases f (d 3) with c3|c3|c3
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 30) with c30|c30|c30
    exact X c3 c30 k5
    rcases f (d 31) with c31|c31|c31
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    rcases f (d 9) with c9|c9|c9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    exact X c9 c14 k12
    exact X c9 c30 k13
    rcases f (d 30) with c30|c30|c30
    exact X c3 c30 k5
    exact X c29 c30 k49
    rcases f (d 9) with c9|c9|c9
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c31 k7
    exact X c4 c29 k6
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c22 c31 k44
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    exact X c3 c30 k5
    exact X c6 c30 k9
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 17) with c17|c17|c17
    exact X c17 c29 k37
    exact X c6 c17 k8
    rcases f (d 31) with c31|c31|c31
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c4 c31 k7
    rcases f (d 31) with c31|c31|c31
    rcases f (d 4) with c4|c4|c4
    exact X c4 c31 k7
    exact X c4 c29 k6
    rcases f (d 36) with c36|c36|c36
    exact X c31 c36 k50
    exact X c11 c36 k20
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    rcases f (d 37) with c37|c37|c37
    rcases f (d 44) with c44|c44|c44
    exact X c37 c44 k52
    rcases f (d 15) with c15|c15|c15
    exact X c15 c37 k34
    exact X c15 c44 k36
    rcases f (d 10) with c10|c10|c10
    exact X c10 c37 k17
    rcases f (d 21) with c21|c21|c21
    rcases f (d 38) with c38|c38|c38
    exact X c21 c38 k41
    exact X c38 c44 k53
    exact X c15 c38 k35
    exact X c10 c21 k16
    exact X c21 c45 k42
    exact X c10 c15 k15
    exact X c13 c44 k27
    rcases f (d 44) with c44|c44|c44
    rcases f (d 15) with c15|c15|c15
    exact X c15 c44 k36
    exact X c15 c37 k34
    rcases f (d 10) with c10|c10|c10
    rcases f (d 21) with c21|c21|c21
    exact X c10 c21 k16
    rcases f (d 38) with c38|c38|c38
    exact X c38 c44 k53
    exact X c21 c38 k41
    exact X c15 c38 k35
    exact X c21 c45 k42
    exact X c10 c37 k17
    exact X c10 c15 k15
    exact X c37 c44 k52
    exact X c13 c44 k27
    exact X c13 c37 k26
    exact X c22 c31 k44
    exact X c22 c29 k43
    exact X c9 c14 k12
    exact X c9 c30 k13
    exact X c6 c34 k10
    exact X c25 c26 k45
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 34) with c34|c34|c34
    rcases f (d 6) with c6|c6|c6
    exact X c6 c34 k10
    exact X c6 c48 k11
    rcases f (d 30) with c30|c30|c30
    exact X c3 c30 k5
    rcases f (d 29) with c29|c29|c29
    rcases f (d 17) with c17|c17|c17
    exact X c17 c29 k37
    exact X c14 c17 k28
    exact X c6 c17 k8
    exact X c29 c30 k49
    exact X c22 c29 k43
    exact X c6 c30 k9
    exact X c14 c34 k31
    exact X c26 c34 k46
    exact X c26 c48 k48
    exact X c3 c14 k3
    exact X c3 c22 k4
    exact X c14 c18 k29
    exact X c18 c41 k39
    exact X c11 c13 k19
    exact X c14 c19 k30
    exact X c13 c19 k24
    rcases f (d 12) with c12|c12|c12
    rcases f (d 13) with c13|c13|c13
    rcases f (d 19) with c19|c19|c19
    exact X c13 c19 k24
    exact X c14 c19 k30
    rcases f (d 11) with c11|c11|c11
    exact X c11 c12 k18
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    rcases f (d 22) with c22|c22|c22
    rcases f (d 3) with c3|c3|c3
    exact X c3 c22 k4
    exact X c3 c14 k3
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    rcases f (d 29) with c29|c29|c29
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    exact X c17 c29 k37
    exact X c3 c30 k5
    rcases f (d 30) with c30|c30|c30
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c30 k9
    exact X c3 c30 k5
    exact X c6 c34 k10
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c26 c48 k48
    rcases f (d 9) with c9|c9|c9
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    rcases f (d 6) with c6|c6|c6
    rcases f (d 29) with c29|c29|c29
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    exact X c17 c29 k37
    exact X c6 c30 k9
    exact X c6 c48 k11
    exact X c3 c30 k5
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c25 c26 k45
    rcases f (d 31) with c31|c31|c31
    exact X c31 c41 k51
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    rcases f (d 29) with c29|c29|c29
    exact X c4 c29 k6
    exact X c22 c29 k43
    rcases f (d 17) with c17|c17|c17
    rcases f (d 36) with c36|c36|c36
    rcases f (d 6) with c6|c6|c6
    exact X c6 c17 k8
    rcases f (d 30) with c30|c30|c30
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    exact X c9 c30 k13
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    exact X c6 c34 k10
    exact X c26 c48 k48
    exact X c25 c26 k45
    exact X c6 c48 k11
    exact X c11 c36 k20
    exact X c31 c36 k50
    exact X c14 c17 k28
    exact X c17 c29 k37
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c18 c22 k38
    exact X c11 c41 k21
    exact X c19 c41 k40
    rcases f (d 36) with c36|c36|c36
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c4 c31 k7
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c34 k10
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c26 c48 k48
    rcases f (d 9) with c9|c9|c9
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 34) with c34|c34|c34
    exact X c6 c34 k10
    exact X c14 c34 k31
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c4 c31 k7
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c6 c48 k11
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c25 c26 k45
    exact X c14 c36 k32
    exact X c11 c36 k20
    rcases f (d 11) with c11|c11|c11
    exact X c11 c12 k18
    exact X c11 c13 k19
    rcases f (d 36) with c36|c36|c36
    rcases f (d 26) with c26|c26|c26
    rcases f (d 34) with c34|c34|c34
    exact X c26 c34 k46
    exact X c14 c34 k31
    rcases f (d 45) with c45|c45|c45
    exact X c26 c45 k47
    exact X c14 c45 k33
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c4 c31 k7
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c6 c48 k11
    rcases f (d 9) with c9|c9|c9
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c6 c34 k10
    rcases f (d 48) with c48|c48|c48
    exact X c0 c48 k2
    exact X c26 c48 k48
    rcases f (d 9) with c9|c9|c9
    rcases f (d 6) with c6|c6|c6
    rcases f (d 17) with c17|c17|c17
    exact X c6 c17 k8
    exact X c14 c17 k28
    rcases f (d 34) with c34|c34|c34
    exact X c6 c34 k10
    exact X c14 c34 k31
    rcases f (d 29) with c29|c29|c29
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 22) with c22|c22|c22
    exact X c22 c29 k43
    exact X c22 c31 k44
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c4 c31 k7
    rcases f (d 30) with c30|c30|c30
    exact X c6 c30 k9
    exact X c29 c30 k49
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    exact X c22 c29 k43
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c17 c29 k37
    rcases f (d 30) with c30|c30|c30
    exact X c9 c30 k13
    exact X c6 c30 k9
    rcases f (d 3) with c3|c3|c3
    rcases f (d 22) with c22|c22|c22
    exact X c3 c22 k4
    rcases f (d 29) with c29|c29|c29
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    exact X c22 c31 k44
    rcases f (d 4) with c4|c4|c4
    exact X c4 c29 k6
    exact X c4 c14 k54
    exact X c4 c31 k7
    exact X c22 c29 k43
    exact X c29 c30 k49
    rcases f (d 31) with c31|c31|c31
    exact X c31 c36 k50
    rcases f (d 41) with c41|c41|c41
    rcases f (d 18) with c18|c18|c18
    exact X c18 c41 k39
    exact X c14 c18 k29
    exact X c18 c22 k38
    exact X c31 c41 k51
    exact X c11 c41 k21
    exact X c22 c31 k44
    exact X c3 c14 k3
    exact X c3 c30 k5
    exact X c6 c48 k11
    exact X c9 c14 k12
    exact X c9 c48 k14
    exact X c25 c26 k45
    exact X c14 c36 k32
    exact X c11 c36 k20
    exact X c13 c25 k25
    exact X c12 c14 k22
    exact X c12 c25 k23
  have e2 : c 4 = c 28 := by
    by_contra g
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ v, d v = PEqualNP.Outside.L_lib_27588_aux.perm (c 1) (c 7) (c v) := ⟨_, fun v => rfl⟩
    have k0 : d 1 ≠ d 7 := by rw [hd, hd]; exact fun e => h3 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k1 : d 1 ≠ d 16 := by rw [hd, hd]; exact fun e => h4 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k2 : d 1 ≠ d 27 := by rw [hd, hd]; exact fun e => h5 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k3 : d 1 ≠ d 32 := by rw [hd, hd]; exact fun e => h6 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k4 : d 2 ≠ d 8 := by rw [hd, hd]; exact fun e => h7 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k5 : d 2 ≠ d 20 := by rw [hd, hd]; exact fun e => h8 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k6 : d 2 ≠ d 33 := by rw [hd, hd]; exact fun e => h9 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k7 : d 2 ≠ d 42 := by rw [hd, hd]; exact fun e => h10 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k8 : d 4 ≠ d 5 := by rw [hd, hd]; exact fun e => h14 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k9 : d 4 ≠ d 20 := by rw [hd, hd]; exact fun e => h15 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k10 : d 4 ≠ d 42 := by rw [hd, hd]; exact fun e => h18 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k11 : d 4 ≠ d 43 := by rw [hd, hd]; exact fun e => h19 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k12 : d 5 ≠ d 7 := by rw [hd, hd]; exact fun e => h20 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k13 : d 5 ≠ d 32 := by rw [hd, hd]; exact fun e => h21 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k14 : d 7 ≠ d 28 := by rw [hd, hd]; exact fun e => h26 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k15 : d 7 ≠ d 46 := by rw [hd, hd]; exact fun e => h27 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k16 : d 8 ≠ d 16 := by rw [hd, hd]; exact fun e => h28 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k17 : d 8 ≠ d 23 := by rw [hd, hd]; exact fun e => h29 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k18 : d 8 ≠ d 32 := by rw [hd, hd]; exact fun e => h30 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k19 : d 16 ≠ d 24 := by rw [hd, hd]; exact fun e => h57 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k20 : d 16 ≠ d 35 := by rw [hd, hd]; exact fun e => h58 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k21 : d 20 ≠ d 32 := by rw [hd, hd]; exact fun e => h63 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k22 : d 23 ≠ d 24 := by rw [hd, hd]; exact fun e => h68 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k23 : d 23 ≠ d 27 := by rw [hd, hd]; exact fun e => h69 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k24 : d 23 ≠ d 33 := by rw [hd, hd]; exact fun e => h70 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k25 : d 24 ≠ d 39 := by rw [hd, hd]; exact fun e => h71 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k26 : d 24 ≠ d 46 := by rw [hd, hd]; exact fun e => h72 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k27 : d 27 ≠ d 35 := by rw [hd, hd]; exact fun e => h77 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k28 : d 27 ≠ d 46 := by rw [hd, hd]; exact fun e => h78 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k29 : d 28 ≠ d 47 := by rw [hd, hd]; exact fun e => h79 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k30 : d 33 ≠ d 35 := by rw [hd, hd]; exact fun e => h83 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k31 : d 33 ≠ d 40 := by rw [hd, hd]; exact fun e => h84 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k32 : d 35 ≠ d 39 := by rw [hd, hd]; exact fun e => h85 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k33 : d 39 ≠ d 40 := by rw [hd, hd]; exact fun e => h88 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k34 : d 39 ≠ d 47 := by rw [hd, hd]; exact fun e => h89 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k35 : d 40 ≠ d 42 := by rw [hd, hd]; exact fun e => h90 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k36 : d 40 ≠ d 43 := by rw [hd, hd]; exact fun e => h91 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k37 : d 43 ≠ d 47 := by rw [hd, hd]; exact fun e => h92 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k38 : d 46 ≠ d 47 := by rw [hd, hd]; exact fun e => h93 (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have k39 : d 4 ≠ d 28 := by rw [hd, hd]; exact fun e => g (PEqualNP.Outside.L_lib_27588_aux.perm_inj _ _ _ _ h3 e)
    have c1 : d 1 = 0 := by rw [hd]; exact PEqualNP.Outside.L_lib_27588_aux.perm_p _ _
    have c7 : d 7 = 1 := by rw [hd]; exact PEqualNP.Outside.L_lib_27588_aux.perm_q _ _ h3
    rcases f (d 16) with c16|c16|c16
    exact X c1 c16 k1
    rcases f (d 8) with c8|c8|c8
    rcases f (d 2) with c2|c2|c2
    exact X c2 c8 k4
    rcases f (d 23) with c23|c23|c23
    exact X c8 c23 k17
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    exact X c2 c33 k6
    rcases f (d 46) with c46|c46|c46
    rcases f (d 24) with c24|c24|c24
    exact X c24 c46 k26
    exact X c16 c24 k19
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 28) with c28|c28|c28
    rcases f (d 42) with c42|c42|c42
    exact X c40 c42 k35
    exact X c2 c42 k7
    rcases f (d 4) with c4|c4|c4
    exact X c4 c28 k39
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c4 c42 k10
    exact X c7 c28 k14
    exact X c28 c47 k29
    exact X c39 c40 k33
    exact X c33 c40 k31
    exact X c24 c39 k25
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c16 c35 k20
    exact X c27 c35 k27
    rcases f (d 24) with c24|c24|c24
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 33) with c33|c33|c33
    rcases f (d 35) with c35|c35|c35
    exact X c33 c35 k30
    exact X c16 c35 k20
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    exact X c33 c40 k31
    exact X c39 c40 k33
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 47) with c47|c47|c47
    rcases f (d 28) with c28|c28|c28
    exact X c28 c47 k29
    exact X c7 c28 k14
    rcases f (d 42) with c42|c42|c42
    rcases f (d 4) with c4|c4|c4
    exact X c4 c42 k10
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c4 c28 k39
    exact X c2 c42 k7
    exact X c40 c42 k35
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c35 c39 k32
    exact X c2 c33 k6
    exact X c23 c33 k24
    exact X c23 c27 k23
    exact X c16 c24 k19
    exact X c23 c24 k22
    rcases f (d 23) with c23|c23|c23
    exact X c8 c23 k17
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 33) with c33|c33|c33
    rcases f (d 35) with c35|c35|c35
    exact X c33 c35 k30
    exact X c16 c35 k20
    exact X c27 c35 k27
    exact X c23 c33 k24
    exact X c2 c33 k6
    rcases f (d 24) with c24|c24|c24
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 32) with c32|c32|c32
    exact X c1 c32 k3
    rcases f (d 20) with c20|c20|c20
    rcases f (d 4) with c4|c4|c4
    exact X c4 c20 k9
    rcases f (d 42) with c42|c42|c42
    rcases f (d 33) with c33|c33|c33
    rcases f (d 35) with c35|c35|c35
    exact X c33 c35 k30
    exact X c16 c35 k20
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    exact X c33 c40 k31
    exact X c39 c40 k33
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c39 c40 k33
    exact X c2 c33 k6
    exact X c4 c42 k10
    exact X c2 c42 k7
    rcases f (d 5) with c5|c5|c5
    rcases f (d 28) with c28|c28|c28
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c2 c33 k6
    exact X c16 c35 k20
    exact X c35 c39 k32
    exact X c46 c47 k38
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c4 c5 k8
    exact X c20 c32 k21
    exact X c2 c20 k5
    rcases f (d 5) with c5|c5|c5
    rcases f (d 4) with c4|c4|c4
    exact X c4 c5 k8
    rcases f (d 20) with c20|c20|c20
    rcases f (d 42) with c42|c42|c42
    rcases f (d 33) with c33|c33|c33
    rcases f (d 35) with c35|c35|c35
    exact X c33 c35 k30
    exact X c16 c35 k20
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    exact X c33 c40 k31
    exact X c39 c40 k33
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c39 c40 k33
    exact X c2 c33 k6
    exact X c4 c42 k10
    exact X c2 c42 k7
    exact X c4 c20 k9
    exact X c2 c20 k5
    rcases f (d 28) with c28|c28|c28
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c2 c33 k6
    exact X c16 c35 k20
    exact X c35 c39 k32
    exact X c46 c47 k38
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c5 c32 k13
    exact X c23 c27 k23
    exact X c16 c24 k19
    exact X c23 c24 k22
    exact X c8 c16 k16
    rcases f (d 32) with c32|c32|c32
    exact X c1 c32 k3
    rcases f (d 2) with c2|c2|c2
    rcases f (d 20) with c20|c20|c20
    exact X c2 c20 k5
    exact X c20 c32 k21
    rcases f (d 4) with c4|c4|c4
    rcases f (d 5) with c5|c5|c5
    exact X c4 c5 k8
    exact X c5 c7 k12
    rcases f (d 28) with c28|c28|c28
    exact X c4 c28 k39
    exact X c7 c28 k14
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    exact X c16 c24 k19
    rcases f (d 46) with c46|c46|c46
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    rcases f (d 39) with c39|c39|c39
    rcases f (d 35) with c35|c35|c35
    exact X c35 c39 k32
    exact X c16 c35 k20
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    rcases f (d 40) with c40|c40|c40
    exact X c39 c40 k33
    exact X c33 c40 k31
    rcases f (d 43) with c43|c43|c43
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c40 c43 k36
    exact X c33 c35 k30
    exact X c27 c35 k27
    exact X c39 c47 k34
    exact X c24 c39 k25
    exact X c28 c47 k29
    exact X c7 c46 k15
    exact X c24 c46 k26
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    exact X c23 c33 k24
    rcases f (d 35) with c35|c35|c35
    rcases f (d 46) with c46|c46|c46
    rcases f (d 24) with c24|c24|c24
    exact X c24 c46 k26
    exact X c16 c24 k19
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    exact X c28 c47 k29
    exact X c24 c39 k25
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c16 c35 k20
    exact X c27 c35 k27
    exact X c8 c23 k17
    rcases f (d 42) with c42|c42|c42
    exact X c2 c42 k7
    exact X c4 c42 k10
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    exact X c16 c24 k19
    rcases f (d 46) with c46|c46|c46
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    rcases f (d 40) with c40|c40|c40
    rcases f (d 39) with c39|c39|c39
    exact X c39 c40 k33
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c24 c39 k25
    exact X c33 c40 k31
    exact X c40 c42 k35
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c39 c40 k33
    exact X c33 c40 k31
    exact X c24 c39 k25
    exact X c16 c35 k20
    exact X c33 c35 k30
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c39 c40 k33
    exact X c40 c42 k35
    exact X c24 c39 k25
    exact X c16 c35 k20
    exact X c27 c35 k27
    exact X c7 c46 k15
    exact X c24 c46 k26
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    exact X c23 c33 k24
    rcases f (d 35) with c35|c35|c35
    rcases f (d 46) with c46|c46|c46
    rcases f (d 24) with c24|c24|c24
    exact X c24 c46 k26
    exact X c16 c24 k19
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c39 c40 k33
    exact X c33 c40 k31
    exact X c24 c39 k25
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c16 c35 k20
    exact X c27 c35 k27
    exact X c8 c23 k17
    exact X c4 c20 k9
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    exact X c16 c24 k19
    rcases f (d 33) with c33|c33|c33
    exact X c23 c33 k24
    exact X c2 c33 k6
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 46) with c46|c46|c46
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 28) with c28|c28|c28
    rcases f (d 42) with c42|c42|c42
    exact X c40 c42 k35
    exact X c2 c42 k7
    rcases f (d 4) with c4|c4|c4
    exact X c4 c28 k39
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c4 c42 k10
    exact X c7 c28 k14
    exact X c28 c47 k29
    exact X c7 c46 k15
    exact X c24 c46 k26
    exact X c39 c40 k33
    exact X c33 c40 k31
    exact X c24 c39 k25
    exact X c16 c35 k20
    exact X c33 c35 k30
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    exact X c2 c33 k6
    rcases f (d 46) with c46|c46|c46
    rcases f (d 24) with c24|c24|c24
    exact X c24 c46 k26
    exact X c16 c24 k19
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c46 c47 k38
    exact X c39 c47 k34
    rcases f (d 28) with c28|c28|c28
    rcases f (d 42) with c42|c42|c42
    exact X c40 c42 k35
    exact X c2 c42 k7
    rcases f (d 4) with c4|c4|c4
    exact X c4 c28 k39
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c4 c43 k11
    exact X c43 c47 k37
    exact X c4 c42 k10
    exact X c7 c28 k14
    exact X c28 c47 k29
    exact X c39 c40 k33
    exact X c33 c40 k31
    exact X c24 c39 k25
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c16 c35 k20
    exact X c27 c35 k27
    exact X c8 c23 k17
    exact X c2 c8 k4
    exact X c8 c32 k18
    rcases f (d 8) with c8|c8|c8
    rcases f (d 2) with c2|c2|c2
    exact X c2 c8 k4
    rcases f (d 23) with c23|c23|c23
    exact X c8 c23 k17
    rcases f (d 24) with c24|c24|c24
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c23 c24 k22
    exact X c16 c24 k19
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 33) with c33|c33|c33
    rcases f (d 35) with c35|c35|c35
    exact X c33 c35 k30
    exact X c27 c35 k27
    exact X c16 c35 k20
    exact X c2 c33 k6
    exact X c23 c33 k24
    exact X c23 c27 k23
    rcases f (d 23) with c23|c23|c23
    exact X c8 c23 k17
    rcases f (d 24) with c24|c24|c24
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    exact X c23 c27 k23
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c23 c24 k22
    exact X c16 c24 k19
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    rcases f (d 24) with c24|c24|c24
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 32) with c32|c32|c32
    exact X c1 c32 k3
    rcases f (d 20) with c20|c20|c20
    rcases f (d 4) with c4|c4|c4
    exact X c4 c20 k9
    rcases f (d 42) with c42|c42|c42
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c39 c40 k33
    exact X c4 c42 k10
    exact X c2 c42 k7
    rcases f (d 5) with c5|c5|c5
    rcases f (d 28) with c28|c28|c28
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c46 c47 k38
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c4 c5 k8
    exact X c20 c32 k21
    exact X c2 c20 k5
    rcases f (d 5) with c5|c5|c5
    rcases f (d 4) with c4|c4|c4
    exact X c4 c5 k8
    rcases f (d 20) with c20|c20|c20
    rcases f (d 42) with c42|c42|c42
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c39 c40 k33
    exact X c4 c42 k10
    exact X c2 c42 k7
    exact X c4 c20 k9
    exact X c2 c20 k5
    rcases f (d 28) with c28|c28|c28
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c46 c47 k38
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c5 c32 k13
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 42) with c42|c42|c42
    exact X c40 c42 k35
    rcases f (d 4) with c4|c4|c4
    rcases f (d 5) with c5|c5|c5
    exact X c4 c5 k8
    exact X c5 c7 k12
    rcases f (d 32) with c32|c32|c32
    exact X c1 c32 k3
    rcases f (d 20) with c20|c20|c20
    exact X c4 c20 k9
    exact X c20 c32 k21
    exact X c2 c20 k5
    exact X c5 c32 k13
    exact X c4 c42 k10
    rcases f (d 5) with c5|c5|c5
    rcases f (d 28) with c28|c28|c28
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c4 c5 k8
    exact X c2 c42 k7
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c16 c24 k19
    exact X c2 c33 k6
    exact X c27 c35 k27
    exact X c16 c35 k20
    exact X c23 c27 k23
    rcases f (d 32) with c32|c32|c32
    exact X c1 c32 k3
    exact X c8 c32 k18
    rcases f (d 5) with c5|c5|c5
    rcases f (d 4) with c4|c4|c4
    exact X c4 c5 k8
    rcases f (d 20) with c20|c20|c20
    rcases f (d 2) with c2|c2|c2
    exact X c2 c20 k5
    exact X c2 c8 k4
    rcases f (d 42) with c42|c42|c42
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    rcases f (d 33) with c33|c33|c33
    exact X c23 c33 k24
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c33 c35 k30
    exact X c16 c35 k20
    exact X c2 c33 k6
    exact X c16 c24 k19
    exact X c8 c23 k17
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    rcases f (d 40) with c40|c40|c40
    exact X c40 c42 k35
    exact X c33 c40 k31
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    rcases f (d 24) with c24|c24|c24
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 47) with c47|c47|c47
    rcases f (d 43) with c43|c43|c43
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c40 c43 k36
    exact X c39 c47 k34
    exact X c46 c47 k38
    exact X c24 c39 k25
    exact X c16 c24 k19
    exact X c39 c40 k33
    exact X c2 c33 k6
    exact X c27 c35 k27
    exact X c16 c35 k20
    exact X c23 c27 k23
    exact X c4 c42 k10
    exact X c2 c42 k7
    exact X c4 c20 k9
    exact X c20 c32 k21
    rcases f (d 28) with c28|c28|c28
    rcases f (d 2) with c2|c2|c2
    rcases f (d 20) with c20|c20|c20
    exact X c2 c20 k5
    rcases f (d 42) with c42|c42|c42
    exact X c2 c42 k7
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c40 c42 k35
    exact X c39 c40 k33
    exact X c27 c35 k27
    exact X c16 c35 k20
    rcases f (d 46) with c46|c46|c46
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c33 c35 k30
    exact X c16 c35 k20
    rcases f (d 40) with c40|c40|c40
    rcases f (d 39) with c39|c39|c39
    exact X c39 c40 k33
    exact X c24 c39 k25
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c40 c42 k35
    exact X c33 c40 k31
    exact X c7 c46 k15
    exact X c27 c46 k28
    exact X c16 c24 k19
    exact X c8 c23 k17
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 33) with c33|c33|c33
    exact X c2 c33 k6
    rcases f (d 35) with c35|c35|c35
    rcases f (d 24) with c24|c24|c24
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c46 c47 k38
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c16 c24 k19
    exact X c27 c35 k27
    exact X c16 c35 k20
    exact X c23 c33 k24
    exact X c23 c27 k23
    exact X c4 c42 k10
    exact X c4 c20 k9
    exact X c2 c8 k4
    rcases f (d 23) with c23|c23|c23
    rcases f (d 24) with c24|c24|c24
    exact X c23 c24 k22
    rcases f (d 33) with c33|c33|c33
    exact X c23 c33 k24
    rcases f (d 35) with c35|c35|c35
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c33 c35 k30
    exact X c16 c35 k20
    exact X c2 c33 k6
    exact X c16 c24 k19
    exact X c8 c23 k17
    rcases f (d 27) with c27|c27|c27
    exact X c1 c27 k2
    rcases f (d 35) with c35|c35|c35
    rcases f (d 33) with c33|c33|c33
    exact X c33 c35 k30
    rcases f (d 24) with c24|c24|c24
    rcases f (d 46) with c46|c46|c46
    exact X c24 c46 k26
    exact X c7 c46 k15
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 39) with c39|c39|c39
    exact X c24 c39 k25
    exact X c39 c47 k34
    rcases f (d 40) with c40|c40|c40
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c46 c47 k38
    rcases f (d 39) with c39|c39|c39
    exact X c35 c39 k32
    exact X c24 c39 k25
    rcases f (d 40) with c40|c40|c40
    rcases f (d 47) with c47|c47|c47
    exact X c28 c47 k29
    rcases f (d 43) with c43|c43|c43
    exact X c40 c43 k36
    exact X c43 c47 k37
    exact X c4 c43 k11
    exact X c39 c47 k34
    exact X c33 c40 k31
    exact X c39 c40 k33
    exact X c16 c24 k19
    exact X c2 c33 k6
    exact X c27 c35 k27
    exact X c16 c35 k20
    exact X c23 c27 k23
    exact X c7 c28 k14
    exact X c4 c28 k39
    exact X c5 c7 k12
    exact X c5 c32 k13
    exact X c8 c16 k16
  exact h50 (e1.symm.trans e2)
