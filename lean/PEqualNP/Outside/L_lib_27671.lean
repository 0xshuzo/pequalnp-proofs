import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27671

private def perm (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

private theorem perm_inj :
    ∀ a b : Fin 3, a ≠ b → ∀ x y : Fin 3, perm a b x = perm a b y → x = y := by
  decide

private theorem perm_left : ∀ a b : Fin 3, perm a b a = 0 := by
  decide

private theorem perm_right : ∀ a b : Fin 3, a ≠ b → perm a b b = 1 := by
  decide

private theorem ne01 : (0 : Fin 3) ≠ 1 := by decide
private theorem ne02 : (0 : Fin 3) ≠ 2 := by decide
private theorem ne12 : (1 : Fin 3) ≠ 2 := by decide

private theorem nn {a b : Fin 3} (h : a ≠ b → False) : a = b :=
  if heq : a = b then heq else False.elim (h heq)

private theorem peel {α : Type} {P : α → Prop} {a : α} {l : List α}
    (h : ∀ x ∈ a :: l, P x) : P a ∧ ∀ x ∈ l, P x :=
  ⟨h a (List.Mem.head l), fun x hx => h x (List.Mem.tail a hx)⟩

private theorem fc {P : Prop} (x : Fin 3)
    (h0 : x = 0 → P) (h1 : x = 1 → P) (h2 : x = 2 → P) : P :=
  match x with
  | ⟨0, _⟩ => h0 rfl
  | ⟨1, _⟩ => h1 rfl
  | ⟨2, _⟩ => h2 rfl

end PEqualNP.Outside.L_lib_27671

open PEqualNP.Outside.L_lib_27671 in
theorem PEqualNP.Outside.L_lib_27671 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 4), (0, 17), (0, 40), (1, 26), (1, 30), (2, 12), (2, 27), (2, 33), (2, 54), (3, 7), (3, 20), (3, 30), (4, 30), (4, 35), (5, 11), (5, 19), (6, 9), (6, 17), (6, 28), (6, 55), (7, 24), (7, 44), (7, 46), (8, 34), (8, 36), (8, 49), (8, 51), (9, 35), (9, 39), (9, 42), (10, 13), (10, 14), (10, 36), (10, 51), (11, 19), (11, 24), (11, 25), (11, 44), (11, 47), (12, 15), (12, 21), (12, 53), (13, 30), (13, 43), (14, 43), (14, 48), (14, 55), (15, 31), (15, 33), (15, 52), (16, 18), (16, 30), (16, 53), (17, 35), (17, 50), (18, 31), (18, 34), (18, 49), (20, 37), (20, 38), (20, 46), (21, 32), (21, 45), (21, 54), (22, 23), (22, 24), (23, 24), (24, 30), (25, 30), (25, 39), (26, 32), (26, 40), (26, 54), (27, 29), (27, 37), (27, 46), (28, 42), (28, 49), (28, 51), (29, 40), (29, 48), (29, 54), (30, 32), (30, 34), (30, 36), (30, 38), (30, 45), (30, 56), (31, 41), (31, 53), (33, 44), (33, 46), (35, 56), (37, 43), (37, 48), (38, 43), (39, 47), (39, 56), (40, 50), (41, 42), (41, 49), (41, 52), (42, 47), (44, 52), (45, 53), (47, 52), (48, 50), (50, 55), (51, 55)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 24) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 4), (0, 17), (0, 40), (1, 26), (1, 30), (2, 12), (2, 27), (2, 33), (2, 54), (3, 7), (3, 20), (3, 30), (4, 30), (4, 35), (5, 11), (5, 19), (6, 9), (6, 17), (6, 28), (6, 55), (7, 24), (7, 44), (7, 46), (8, 34), (8, 36), (8, 49), (8, 51), (9, 35), (9, 39), (9, 42), (10, 13), (10, 14), (10, 36), (10, 51), (11, 19), (11, 24), (11, 25), (11, 44), (11, 47), (12, 15), (12, 21), (12, 53), (13, 30), (13, 43), (14, 43), (14, 48), (14, 55), (15, 31), (15, 33), (15, 52), (16, 18), (16, 30), (16, 53), (17, 35), (17, 50), (18, 31), (18, 34), (18, 49), (20, 37), (20, 38), (20, 46), (21, 32), (21, 45), (21, 54), (22, 23), (22, 24), (23, 24), (24, 30), (25, 30), (25, 39), (26, 32), (26, 40), (26, 54), (27, 29), (27, 37), (27, 46), (28, 42), (28, 49), (28, 51), (29, 40), (29, 48), (29, 54), (30, 32), (30, 34), (30, 36), (30, 38), (30, 45), (30, 56), (31, 41), (31, 53), (33, 44), (33, 46), (35, 56), (37, 43), (37, 48), (38, 43), (39, 47), (39, 56), (40, 50), (41, 42), (41, 49), (41, 52), (42, 47), (44, 52), (45, 53), (47, 52), (48, 50), (50, 55), (51, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 24) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 24 = 0 := perm_left (col0 24) (col0 30)
  have cv0 : c 30 = 1 := perm_right (col0 24) (col0 30) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨e9, h⟩ := peel h
  have ⟨e10, h⟩ := peel h
  have ⟨e11, h⟩ := peel h
  have ⟨e12, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨e19, h⟩ := peel h
  have ⟨e20, h⟩ := peel h
  have ⟨e21, h⟩ := peel h
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨e24, h⟩ := peel h
  have ⟨e25, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨e29, h⟩ := peel h
  have ⟨e30, h⟩ := peel h
  have ⟨e31, h⟩ := peel h
  have ⟨e32, h⟩ := peel h
  have ⟨e33, h⟩ := peel h
  have ⟨e34, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e36, h⟩ := peel h
  have ⟨e37, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨e40, h⟩ := peel h
  have ⟨e41, h⟩ := peel h
  have ⟨e42, h⟩ := peel h
  have ⟨e43, h⟩ := peel h
  have ⟨e44, h⟩ := peel h
  have ⟨e45, h⟩ := peel h
  have ⟨e46, h⟩ := peel h
  have ⟨e47, h⟩ := peel h
  have ⟨e48, h⟩ := peel h
  have ⟨e49, h⟩ := peel h
  have ⟨e50, h⟩ := peel h
  have ⟨e51, h⟩ := peel h
  have ⟨e52, h⟩ := peel h
  have ⟨e53, h⟩ := peel h
  have ⟨e54, h⟩ := peel h
  have ⟨e55, h⟩ := peel h
  have ⟨e56, h⟩ := peel h
  have ⟨e57, h⟩ := peel h
  have ⟨e58, h⟩ := peel h
  have ⟨e59, h⟩ := peel h
  have ⟨e60, h⟩ := peel h
  have ⟨e61, h⟩ := peel h
  have ⟨e62, h⟩ := peel h
  have ⟨e63, h⟩ := peel h
  have ⟨e64, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e69, h⟩ := peel h
  have ⟨e70, h⟩ := peel h
  have ⟨e71, h⟩ := peel h
  have ⟨e72, h⟩ := peel h
  have ⟨e73, h⟩ := peel h
  have ⟨e74, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨e84, h⟩ := peel h
  have ⟨e85, h⟩ := peel h
  have ⟨e86, h⟩ := peel h
  have ⟨e87, h⟩ := peel h
  have ⟨e88, h⟩ := peel h
  have ⟨e89, h⟩ := peel h
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have ⟨e98, h⟩ := peel h
  have ⟨e99, h⟩ := peel h
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have ⟨e102, h⟩ := peel h
  have ⟨e103, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have ⟨e105, h⟩ := peel h
  have ⟨e106, h⟩ := peel h
  have ⟨e107, h⟩ := peel h
  have ⟨e108, h⟩ := peel h
  have e109 := (peel h).1
  have k0 : c 24 ≠ 0 → False := fun h => h cu0
  have k1 : c 30 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k17 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k18 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k22 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k23 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k27 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k28 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k31 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k35 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k36 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k37 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k38 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k40 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k41 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k43 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k44 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k46 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k50 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k53 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k55 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k56 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k58 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k59 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k63 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k64 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k67 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k68 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k70 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k71 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k72 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k74 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k75 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k77 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k78 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k80 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k81 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k82 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k85 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k86 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k87 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k88 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k89 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k90 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k91 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k92 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k93 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k94 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k95 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k96 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k97 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k98 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k99 : c 51 = 0 → c 51 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k100 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k101 : c 51 = 1 → c 51 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k102 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k103 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k104 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k105 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k106 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k107 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k108 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k109 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k110 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k111 : c 55 = 0 → c 55 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k112 : c 55 = 0 → c 55 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k113 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k114 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k115 : c 14 = 0 → c 43 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k116 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k117 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k118 : c 8 = 0 → c 49 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k119 : c 8 = 1 → c 49 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k120 : c 8 = 2 → c 49 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k121 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k122 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k123 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k124 : c 45 = 0 → c 53 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k125 : c 45 = 2 → c 53 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k126 : c 12 = 0 → c 15 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k127 : c 12 = 1 → c 15 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k128 : c 12 = 2 → c 15 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k129 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k130 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k131 : c 50 = 0 → c 55 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k132 : c 50 = 1 → c 55 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k133 : c 50 = 2 → c 55 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k134 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k135 : c 29 = 1 → c 40 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k136 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k137 : c 15 = 0 → c 52 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k138 : c 15 = 1 → c 52 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k139 : c 15 = 2 → c 52 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k140 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k141 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k142 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k143 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k144 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k145 : c 18 = 0 → c 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k146 : c 18 = 2 → c 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k147 : c 30 = 1 → c 45 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k148 : c 3 = 1 → c 30 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k149 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k150 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k151 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k152 : c 6 = 0 → c 28 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k153 : c 6 = 1 → c 28 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k154 : c 6 = 2 → c 28 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k155 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k156 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k157 : c 35 = 0 → c 56 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k158 : c 35 = 2 → c 56 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k159 : c 15 = 0 → c 31 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k160 : c 15 = 1 → c 31 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k161 : c 15 = 2 → c 31 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k162 : c 7 = 1 → c 46 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k163 : c 7 = 2 → c 46 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k164 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k165 : c 14 = 1 → c 48 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k166 : c 14 = 2 → c 48 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k167 : c 11 = 2 → c 25 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k168 : c 27 = 0 → c 37 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k169 : c 27 = 1 → c 37 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k170 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k171 : c 48 = 0 → c 50 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k172 : c 48 = 1 → c 50 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k173 : c 48 = 2 → c 50 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k174 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k175 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k176 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k177 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k178 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k179 : c 4 = 0 → c 35 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k180 : c 4 = 2 → c 35 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k181 : c 21 = 0 → c 32 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k182 : c 21 = 2 → c 32 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k183 : c 10 = 0 → c 51 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k184 : c 10 = 1 → c 51 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k185 : c 10 = 2 → c 51 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k186 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k187 : c 6 = 0 → c 9 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k188 : c 6 = 1 → c 9 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k189 : c 6 = 2 → c 9 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k190 : c 17 = 0 → c 50 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k191 : c 17 = 1 → c 50 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k192 : c 17 = 2 → c 50 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k193 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k194 : c 41 = 0 → c 49 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k195 : c 41 = 1 → c 49 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k196 : c 41 = 2 → c 49 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k197 : c 39 = 0 → c 47 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k198 : c 39 = 1 → c 47 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k199 : c 39 = 2 → c 47 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k200 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k201 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k202 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k203 : c 14 = 0 → c 55 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k204 : c 14 = 1 → c 55 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k205 : c 14 = 2 → c 55 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k206 : c 51 = 0 → c 55 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k207 : c 51 = 1 → c 55 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k208 : c 51 = 2 → c 55 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k209 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k210 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k211 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k212 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k213 : c 21 = 0 → c 54 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k214 : c 21 = 1 → c 54 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k215 : c 21 = 2 → c 54 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k216 : c 6 = 0 → c 55 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k217 : c 6 = 1 → c 55 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k218 : c 6 = 2 → c 55 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k219 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k220 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k221 : c 41 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k222 : c 41 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k223 : c 41 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k224 : c 44 = 0 → c 52 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k225 : c 44 = 1 → c 52 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k226 : c 44 = 2 → c 52 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k227 : c 30 = 1 → c 56 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k228 : c 16 = 1 → c 30 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k229 : c 2 = 0 → c 33 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k230 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k231 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k232 : c 27 = 0 → c 46 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k233 : c 27 = 1 → c 46 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k234 : c 27 = 2 → c 46 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k235 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k236 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k237 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k238 : c 33 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k239 : c 33 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k240 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k241 : c 31 = 0 → c 53 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k242 : c 31 = 1 → c 53 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k243 : c 31 = 2 → c 53 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k244 : c 9 = 1 → c 39 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k245 : c 9 = 2 → c 39 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k246 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k247 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k248 : c 13 = 0 → c 43 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k249 : c 13 = 2 → c 43 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k250 : c 20 = 0 → c 46 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k251 : c 20 = 1 → c 46 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k252 : c 20 = 2 → c 46 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k253 : c 25 = 0 → c 39 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k254 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k255 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k256 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k257 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k258 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k259 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k260 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k261 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k262 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k263 : c 0 = 0 → c 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k264 : c 0 = 2 → c 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k265 : c 29 = 0 → c 54 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k266 : c 29 = 1 → c 54 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k267 : c 29 = 2 → c 54 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k268 : c 31 = 0 → c 41 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k269 : c 31 = 1 → c 41 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k270 : c 31 = 2 → c 41 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k271 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k272 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k273 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k274 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k275 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k276 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k277 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k278 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k279 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k280 : c 26 = 0 → c 54 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k281 : c 26 = 1 → c 54 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k282 : c 26 = 2 → c 54 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k283 : c 16 = 0 → c 53 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k284 : c 16 = 2 → c 53 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k285 : c 18 = 0 → c 49 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k286 : c 18 = 1 → c 49 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k287 : c 18 = 2 → c 49 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k288 : c 2 = 0 → c 54 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k289 : c 2 = 1 → c 54 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k290 : c 2 = 2 → c 54 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k291 : c 39 = 0 → c 56 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k292 : c 39 = 2 → c 56 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k293 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k294 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k295 : c 1 = 1 → c 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k296 : c 0 = 0 → c 40 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k297 : c 0 = 1 → c 40 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k298 : c 0 = 2 → c 40 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k299 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k300 : c 6 = 1 → c 17 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k301 : c 6 = 2 → c 17 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k302 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k303 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k304 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k305 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k306 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k307 : c 11 = 1 → c 47 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k308 : c 11 = 2 → c 47 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k309 : c 9 = 0 → c 42 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k310 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k311 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k312 : c 3 = 0 → c 20 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k313 : c 12 = 0 → c 53 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k314 : c 12 = 1 → c 53 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k315 : c 12 = 2 → c 53 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k316 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k317 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k318 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k319 : c 29 = 0 → c 48 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k320 : c 29 = 1 → c 48 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k321 : c 29 = 2 → c 48 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k322 : c 37 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k323 : c 37 = 1 → c 48 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k324 : c 37 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k325 : c 40 = 0 → c 50 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k326 : c 40 = 1 → c 50 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k327 : c 40 = 2 → c 50 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k328 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k329 : c 3 = 2 → c 7 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k330 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k331 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k332 : c 37 = 0 → c 43 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k333 : c 37 = 1 → c 43 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k334 : c 37 = 2 → c 43 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k335 : c 20 = 0 → c 38 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k336 : c 20 = 2 → c 38 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k337 : c 8 = 0 → c 51 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k338 : c 8 = 1 → c 51 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k339 : c 8 = 2 → c 51 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k340 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k341 : c 42 = 0 → c 47 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k342 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k343 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k344 : c 18 = 0 → c 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k345 : c 18 = 1 → c 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k346 : c 18 = 2 → c 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k347 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k348 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k349 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k350 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k351 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k352 : c 30 = 1 → c 32 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k353 : c 28 = 0 → c 42 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k354 : c 28 = 1 → c 42 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k355 : c 28 = 2 → c 42 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k356 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k357 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k358 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k359 : c 41 = 0 → c 42 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k360 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k361 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k362:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k147 p0 a0
  have k363:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k148 a0 p0
  have k364:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k186 a0 p0
  have k365:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k193 a0 p0
  have k366:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k212 p0 a0
  have k367:c 56 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k227 p0 a0
  have k368:c 16 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k228 a0 p0
  have k369:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k262 a0 p0
  have k370:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k295 a0 p0
  have k371:c 11 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k328 a0 p0
  have k372:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k330 p0 a0
  have k373:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k331 a0 p0
  have k374:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k340 p0 a0
  have k375:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k352 p0 a0
  have k376:c 20 = 0 → c 44 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k312 hu a0
   let p2:=fun hu=>k363 hu
   let p3:=nn (fun hu=>k8 p1 p2 hu)
   let p4:=fun hu=>k329 p3 hu
   let p5:=nn (fun hu=>k13 p0 hu p4)
   let p6:=fun hu=>k254 p5 hu
   let p7:=nn (fun hu=>k81 hu p6 a1)
   let p8:=fun hu=>k256 hu p7
   let p9:=fun hu=>k250 a0 hu
   let p10:=fun hu=>k162 p5 hu
   let p11:=nn (fun hu=>k86 p9 p10 hu)
   let p12:=fun hu=>k240 hu p11
   k58 p8 a2 p12
  have k377:c 46 = 2 → c 44 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k58 hu a2 p0)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k373 hu
   let p4:=fun hu=>k163 hu a0
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k254 p5 hu
   k81 p2 p6 a1
  have k378:c 10 = 0 → c 43 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k293 a0 hu
   let p4:=fun hu=>k365 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k249 p5 hu
   k80 a1 p2 p6
  have k379:c 47 = 1 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k70 hu p0 a1)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k371 hu
   let p5:=fun hu=>k307 hu a0
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k167 p6 hu
   k42 p2 p3 p7
  have k380:c 52 = 2 → c 27 ≠ 1 → c 33 ≠ 1 → c 15 ≠ 0 → c 31 ≠ 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k376 hu p0 a2
   let p2:=fun hu=>k379 hu a6
   let p3:=fun hu=>k151 hu a0
   let p4:=nn (fun hu=>k88 hu p2 p3)
   let p5:=fun hu=>k197 hu p4
   let p6:=nn (fun hu=>k70 p5 hu a6)
   let p7:=fun hu=>k244 hu p6
   let p8:=fun hu=>k341 hu p4
   let p9:=fun hu=>k139 hu a0
   let p10:=nn (fun hu=>k30 a3 hu p9)
   let p11:=fun hu=>k160 p10 hu
   let p12:=nn (fun hu=>k54 hu p11 a4)
   let p13:=fun hu=>k268 p12 hu
   let p14:=fun hu=>k223 hu a0
   let p15:=nn (fun hu=>k73 p13 hu p14)
   let p16:=fun hu=>k360 p15 hu
   let p17:=nn (fun hu=>k77 p8 p16 hu)
   let p18:=fun hu=>k311 hu p17
   let p19:=nn (fun hu=>k15 hu p7 p18)
   let p20:=fun hu=>k187 hu p19
   let p21:=fun hu=>k218 hu a5
   let p22:=nn (fun hu=>k10 p20 hu p21)
   let p23:=fun hu=>k153 p22 hu
   let p24:=fun hu=>k355 hu p17
   let p25:=nn (fun hu=>k49 hu p23 p24)
   let p26:=fun hu=>k316 p25 hu
   let p27:=fun hu=>k208 hu a5
   let p28:=nn (fun hu=>k98 p26 hu p27)
   let p29:=fun hu=>k184 hu p28
   let p30:=fun hu=>k338 hu p28
   let p31:=fun hu=>k200 p25 hu
   let p32:=fun hu=>k195 p15 hu
   let p33:=nn (fun hu=>k93 p31 p32 hu)
   let p34:=fun hu=>k120 hu p33
   let p35:=nn (fun hu=>k14 hu p30 p34)
   let p36:=fun hu=>k302 p35 hu
   let p37:=fun hu=>k366 hu
   let p38:=nn (fun hu=>k66 p36 p37 hu)
   let p39:=fun hu=>k247 hu p38
   let p40:=nn (fun hu=>k19 hu p29 p39)
   let p41:=fun hu=>k205 hu a5
   let p42:=nn (fun hu=>k378 p40 hu p41)
   let p43:=fun hu=>k129 hu p42
   let p44:=fun hu=>k374 hu
   let p45:=nn (fun hu=>k69 p43 p44 hu)
   let p46:=fun hu=>k336 hu p45
   let p47:=nn (fun hu=>k37 p1 hu p46)
   let p48:=fun hu=>k251 p47 hu
   let p49:=fun hu=>k377 hu p0 a2
   let p50:=nn (fun hu=>k86 hu p48 p49)
   let p51:=fun hu=>k232 hu p50
   let p52:=fun hu=>k332 hu p42
   let p53:=fun hu=>k347 p47 hu
   let p54:=nn (fun hu=>k67 p52 p53 hu)
   let p55:=fun hu=>k170 hu p54
   k45 p51 a1 p55
  have k381:c 8 = 0 → c 41 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k284 hu a2
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k271 p2 hu
   let p4:=fun hu=>k278 a0 hu
   let p5:=fun hu=>k372 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k146 hu p6
   let p8:=nn (fun hu=>k36 p3 hu p7)
   let p9:=fun hu=>k345 p8 hu
   let p10:=fun hu=>k243 hu a2
   let p11:=nn (fun hu=>k54 hu p9 p10)
   let p12:=fun hu=>k268 p11 hu
   let p13:=fun hu=>k118 a0 hu
   let p14:=fun hu=>k286 p8 hu
   let p15:=nn (fun hu=>k93 p13 p14 hu)
   let p16:=fun hu=>k196 hu p15
   k73 p12 a1 p16
  have k382:c 49 = 2 → c 41 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k284 hu a2
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k271 p2 hu
   let p4:=fun hu=>k287 hu a0
   let p5:=nn (fun hu=>k36 p3 hu p4)
   let p6:=fun hu=>k196 hu a0
   let p7:=nn (fun hu=>k73 hu a1 p6)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k243 hu a2
   let p10:=nn (fun hu=>k54 p8 hu p9)
   k345 p5 p10
  have k383:c 43 = 0 → c 10 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k115 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k248 hu a0
   let p4:=fun hu=>k365 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k294 hu p5
   k19 a1 p2 p6
  have k384:c 37 = 1 → c 43 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k335 p1 hu
   let p3:=fun hu=>k374 hu
   let p4:=fun hu=>k333 a0 hu
   let p5:=nn (fun hu=>k80 a1 p4 hu)
   let p6:=fun hu=>k130 hu p5
   k69 p2 p3 p6
  have k385:c 43 ≠ 0 → c 48 ≠ 1 → c 37 ≠ 0 → c 20 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k384 hu a0 a3
   let p1:=nn (fun hu=>k67 a2 p0 hu)
   let p2:=fun hu=>k324 p1 hu
   let p3:=nn (fun hu=>k90 hu a1 p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k334 p1 hu
   let p6:=nn (fun hu=>k80 a0 hu p5)
   let p7:=fun hu=>k116 hu p6
   k27 p4 p7 a4
  have k386:c 52 = 1 → c 27 ≠ 1 → c 33 ≠ 1 → c 15 ≠ 0 → c 53 = 2 → c 29 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k222 hu a0
   let p1:=fun hu=>k381 hu p0 a4
   let p2:=fun hu=>k138 hu a0
   let p3:=nn (fun hu=>k30 a3 p2 hu)
   let p4:=fun hu=>k277 p3 hu
   let p5:=nn (fun hu=>k58 hu a2 p4)
   let p6:=fun hu=>k238 p5 hu
   let p7:=fun hu=>k373 hu
   let p8:=fun hu=>k256 p5 hu
   let p9:=fun hu=>k225 hu a0
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   let p11:=fun hu=>k255 hu p10
   let p12:=nn (fun hu=>k13 p7 hu p11)
   let p13:=fun hu=>k162 p12 hu
   let p14:=nn (fun hu=>k86 p6 p13 hu)
   let p15:=fun hu=>k234 hu p14
   let p16:=nn (fun hu=>k45 hu a1 p15)
   let p17:=fun hu=>k356 p16 hu
   let p18:=nn (fun hu=>k52 p17 hu a5)
   let p19:=fun hu=>k320 p18 hu
   let p20:=fun hu=>k168 p16 hu
   let p21:=fun hu=>k252 hu p14
   let p22:=fun hu=>k205 hu a6
   let p23:=nn (fun hu=>k385 hu p19 p20 p21 p22)
   let p24:=nn (fun hu=>k383 p23 hu p22)
   let p25:=fun hu=>k183 p24 hu
   let p26:=fun hu=>k208 hu a6
   let p27:=nn (fun hu=>k98 p25 hu p26)
   let p28:=fun hu=>k338 hu p27
   let p29:=fun hu=>k246 p24 hu
   let p30:=fun hu=>k366 hu
   let p31:=nn (fun hu=>k66 p29 p30 hu)
   let p32:=fun hu=>k303 hu p31
   k14 p1 p28 p32
  have k387:c 53 = 2 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k125 hu a0
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k215 hu a1
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k350 hu p5
   let p7:=fun hu=>k315 hu a0
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k140 hu p8
   let p10:=fun hu=>k290 hu a1
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k236 p11 hu
   let p13:=fun hu=>k230 p11 hu
   let p14:=fun hu=>k126 p8 hu
   let p15:=fun hu=>k267 hu a1
   let p16:=fun hu=>k386 hu p12 p13 p14 a0 p15 a2
   let p17:=fun hu=>k243 hu a0
   let p18:=fun hu=>k380 hu p12 p13 p14 p17 a2 a3
   let p19:=nn (fun hu=>k102 hu p16 p18)
   let p20:=fun hu=>k224 hu p19
   let p21:=fun hu=>k371 hu
   let p22:=fun hu=>k149 hu p19
   let p23:=fun hu=>k379 hu a3
   let p24:=nn (fun hu=>k88 p22 p23 hu)
   let p25:=fun hu=>k308 hu p24
   let p26:=nn (fun hu=>k21 p21 hu p25)
   let p27:=fun hu=>k219 p26 hu
   let p28:=nn (fun hu=>k81 p20 p27 hu)
   let p29:=fun hu=>k258 hu p28
   let p30:=nn (fun hu=>k58 hu p13 p29)
   let p31:=fun hu=>k238 p30 hu
   let p32:=fun hu=>k373 hu
   let p33:=fun hu=>k255 hu p28
   let p34:=nn (fun hu=>k13 p32 hu p33)
   let p35:=fun hu=>k162 p34 hu
   let p36:=nn (fun hu=>k86 p31 p35 hu)
   let p37:=fun hu=>k234 hu p36
   let p38:=nn (fun hu=>k45 hu p12 p37)
   let p39:=fun hu=>k356 p38 hu
   let p40:=nn (fun hu=>k52 p39 hu p15)
   let p41:=fun hu=>k320 p40 hu
   let p42:=fun hu=>k168 p38 hu
   let p43:=fun hu=>k252 hu p36
   let p44:=fun hu=>k205 hu a2
   let p45:=nn (fun hu=>k385 hu p41 p42 p43 p44)
   let p46:=nn (fun hu=>k383 p45 hu p44)
   let p47:=fun hu=>k183 p46 hu
   let p48:=fun hu=>k208 hu a2
   let p49:=nn (fun hu=>k98 p47 hu p48)
   let p50:=fun hu=>k338 hu p49
   let p51:=fun hu=>k246 p46 hu
   let p52:=fun hu=>k366 hu
   let p53:=nn (fun hu=>k66 p51 p52 hu)
   let p54:=fun hu=>k303 hu p53
   let p55:=nn (fun hu=>k14 hu p50 p54)
   let p56:=nn (fun hu=>k381 p55 hu a0)
   let p57:=fun hu=>k360 p56 hu
   let p58:=fun hu=>k343 hu p24
   let p59:=nn (fun hu=>k77 hu p57 p58)
   let p60:=fun hu=>k353 hu p59
   let p61:=fun hu=>k317 hu p49
   let p62:=fun hu=>k118 p55 hu
   let p63:=fun hu=>k195 p56 hu
   let p64:=nn (fun hu=>k93 p62 p63 hu)
   let p65:=fun hu=>k202 hu p64
   k49 p60 p61 p65
  have k388:c 41 = 1 → c 52 ≠ 2 → c 49 ≠ 0 → c 28 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k93 a2 p0 hu)
   let p2:=fun hu=>k202 hu p1
   let p3:=nn (fun hu=>k49 hu a3 p2)
   let p4:=fun hu=>k353 p3 hu
   let p5:=fun hu=>k360 a0 hu
   let p6:=fun hu=>k222 a0 hu
   let p7:=nn (fun hu=>k102 hu p6 a1)
   let p8:=fun hu=>k149 hu p7
   let p9:=nn (fun hu=>k88 p8 a4 hu)
   let p10:=fun hu=>k343 hu p9
   k77 p4 p5 p10
  have k389:c 31 = 1 → c 15 ≠ 0 → c 12 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a3)
   let p2:=fun hu=>k313 hu p1
   let p3:=fun hu=>k160 hu a0
   let p4:=nn (fun hu=>k30 a1 p3 hu)
   let p5:=fun hu=>k128 hu p4
   k22 p2 a2 p5
  have k390:c 41 = 2 → c 31 ≠ 1 → c 8 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k54 hu a1 p0)
   let p2:=fun hu=>k344 hu p1
   let p3:=fun hu=>k118 a2 hu
   let p4:=fun hu=>k196 a0 hu
   let p5:=nn (fun hu=>k93 p3 hu p4)
   let p6:=fun hu=>k286 hu p5
   let p7:=fun hu=>k278 a2 hu
   let p8:=fun hu=>k372 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k146 hu p9
   k36 p2 p6 p10
  have k391:c 2 = 1 → c 46 = 2 → c 8 = 0 → c 28 ≠ 1 → c 53 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=fun hu=>k240 hu a1
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=nn (fun hu=>k377 a1 hu p0)
   let p5:=fun hu=>k226 p4 hu
   let p6:=fun hu=>k118 a2 hu
   let p7:=fun hu=>k388 hu p5 p6 a3 a5
   let p8:=fun hu=>k141 a0 hu
   let p9:=fun hu=>k389 hu p3 p8 a4
   let p10:=fun hu=>k390 hu p9 a2
   let p11:=nn (fun hu=>k73 hu p7 p10)
   let p12:=fun hu=>k221 p11 hu
   let p13:=nn (fun hu=>k102 p12 hu p5)
   let p14:=fun hu=>k138 hu p13
   let p15:=fun hu=>k268 hu p11
   let p16:=nn (fun hu=>k54 p15 p9 hu)
   let p17:=fun hu=>k161 hu p16
   k30 p3 p14 p17
  have k392:c 27 = 1 → c 48 ≠ 1 → c 37 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a3)
   let p2:=fun hu=>k319 p1 hu
   let p3:=fun hu=>k169 a0 hu
   let p4:=nn (fun hu=>k67 a2 p3 hu)
   let p5:=fun hu=>k324 p4 hu
   k90 p2 a1 p5
  have k393:c 27 = 2 → c 43 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k332 hu a1
   let p2:=fun hu=>k170 a0 hu
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k347 hu p3
   let p5:=fun hu=>k129 hu a1
   let p6:=fun hu=>k374 hu
   let p7:=nn (fun hu=>k69 p5 p6 hu)
   let p8:=fun hu=>k336 hu p7
   let p9:=nn (fun hu=>k37 hu p4 p8)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k234 a0 hu
   let p12:=nn (fun hu=>k86 p10 hu p11)
   let p13:=fun hu=>k162 hu p12
   let p14:=fun hu=>k312 hu p9
   let p15:=fun hu=>k363 hu
   let p16:=nn (fun hu=>k8 p14 p15 hu)
   let p17:=fun hu=>k329 p16 hu
   k13 p0 p13 p17
  have k394:c 43 = 0 → c 53 ≠ 2 → c 2 ≠ 2 → c 29 ≠ 2 → c 55 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k115 hu a0
   let p1:=fun hu=>k205 hu a4
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k332 hu a0
   let p5:=fun hu=>k392 hu p3 p4 a3
   let p6:=fun hu=>k393 hu a0
   let p7:=nn (fun hu=>k45 hu p5 p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k235 hu p7
   let p10:=nn (fun hu=>k5 p9 hu a2)
   let p11:=nn (fun hu=>k383 a0 hu p1)
   let p12:=fun hu=>k183 p11 hu
   let p13:=fun hu=>k208 hu a4
   let p14:=nn (fun hu=>k98 p12 hu p13)
   let p15:=fun hu=>k338 hu p14
   let p16:=fun hu=>k246 p11 hu
   let p17:=fun hu=>k366 hu
   let p18:=nn (fun hu=>k66 p16 p17 hu)
   let p19:=fun hu=>k303 hu p18
   let p20:=nn (fun hu=>k14 hu p15 p19)
   let p21:=fun hu=>k317 hu p14
   let p22:=fun hu=>k391 p10 hu p20 p21 a1 a5
   let p23:=nn (fun hu=>k86 p8 hu p22)
   let p24:=fun hu=>k251 hu p23
   let p25:=fun hu=>k129 hu a0
   let p26:=fun hu=>k374 hu
   let p27:=nn (fun hu=>k69 p25 p26 hu)
   let p28:=fun hu=>k336 hu p27
   let p29:=nn (fun hu=>k37 hu p24 p28)
   let p30:=fun hu=>k373 hu
   let p31:=fun hu=>k162 hu p23
   let p32:=nn (fun hu=>k13 p30 p31 hu)
   let p33:=fun hu=>k255 p32 hu
   let p34:=fun hu=>k230 p10 hu
   k376 p29 p33 p34
  have k395:c 31 = 2 → c 15 ≠ 0 → c 41 ≠ 0 → c 42 ≠ 2 → c 44 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k161 hu a0
   let p1:=nn (fun hu=>k30 a1 hu p0)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k73 a2 hu p3)
   let p5:=fun hu=>k360 p4 hu
   let p6:=nn (fun hu=>k77 hu p5 a3)
   let p7:=fun hu=>k341 p6 hu
   let p8:=nn (fun hu=>k88 p7 a5 hu)
   let p9:=fun hu=>k151 p8 hu
   let p10:=nn (fun hu=>k102 hu p2 p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=fun hu=>k371 hu
   let p13:=fun hu=>k308 hu p8
   let p14:=nn (fun hu=>k21 p12 hu p13)
   let p15:=fun hu=>k219 p14 hu
   k81 p11 p15 a4
  have k396:c 52 = 0 → c 44 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k224 hu a0
   let p2:=nn (fun hu=>k81 p1 hu a1)
   let p3:=fun hu=>k219 hu p2
   let p4:=fun hu=>k149 hu a0
   let p5:=nn (fun hu=>k88 p4 a2 hu)
   let p6:=fun hu=>k308 hu p5
   k21 p0 p3 p6
  have k397:c 15 ≠ 0 → c 41 ≠ 0 → c 42 ≠ 2 → c 44 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 1 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k379 hu a7
   let p1:=fun hu=>k396 hu a3 p0
   let p2:=fun hu=>k395 hu a0 a1 a2 a3 p0
   let p3:=fun hu=>k380 hu a5 a4 a0 p2 a6 a7
   let p4:=nn (fun hu=>k102 p1 hu p3)
   let p5:=fun hu=>k225 hu p4
   let p6:=nn (fun hu=>k81 hu p5 a3)
   let p7:=fun hu=>k256 hu p6
   let p8:=fun hu=>k138 hu p4
   let p9:=nn (fun hu=>k30 a0 p8 hu)
   let p10:=fun hu=>k277 p9 hu
   k58 p7 a4 p10
  have k398:c 31 = 1 → c 18 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a2)
   let p2:=fun hu=>k283 hu p1
   let p3:=fun hu=>k368 hu
   let p4:=fun hu=>k345 hu a0
   let p5:=nn (fun hu=>k36 a1 p4 hu)
   let p6:=fun hu=>k272 hu p5
   k34 p2 p3 p6
  have k399:c 28 = 2 → c 49 ≠ 1 → c 44 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 1 → c 53 ≠ 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k93 hu a1 p0)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k355 a0 hu
   let p4:=nn (fun hu=>k397 hu p2 p3 a2 a3 a4 a6 a7)
   let p5:=fun hu=>k159 p4 hu
   let p6:=fun hu=>k285 hu p1
   let p7:=fun hu=>k398 hu p6 a5
   let p8:=nn (fun hu=>k54 p5 p7 hu)
   let p9:=fun hu=>k270 p8 hu
   let p10:=nn (fun hu=>k73 p2 hu p9)
   let p11:=fun hu=>k360 p10 hu
   let p12:=nn (fun hu=>k77 hu p11 p3)
   let p13:=fun hu=>k341 p12 hu
   let p14:=fun hu=>k379 hu a7
   let p15:=fun hu=>k396 hu a2 p14
   let p16:=fun hu=>k222 p10 hu
   let p17:=nn (fun hu=>k102 p15 p16 hu)
   let p18:=fun hu=>k151 hu p17
   k88 p13 p14 p18
  have k400:c 47 = 0 → c 9 ≠ 0 → c 42 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k70 p0 hu a3)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k341 hu a0
   let p4:=nn (fun hu=>k77 p3 a2 hu)
   let p5:=fun hu=>k311 hu p4
   k15 a1 p2 p5
  have k401:c 8 = 1 → c 44 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 1 → c 53 ≠ 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=fun hu=>k208 hu a5
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k119 a0 hu
   let p5:=fun hu=>k399 hu p4 a1 a2 a3 a4 a5 a6
   let p6:=nn (fun hu=>k49 p3 hu p5)
   let p7:=fun hu=>k354 p6 hu
   let p8:=fun hu=>k153 hu p6
   let p9:=fun hu=>k218 hu a5
   let p10:=nn (fun hu=>k10 hu p8 p9)
   let p11:=fun hu=>k187 p10 hu
   let p12:=fun hu=>k400 hu p11 p7 a6
   let p13:=fun hu=>k379 hu a6
   let p14:=nn (fun hu=>k88 p12 p13 hu)
   let p15:=fun hu=>k343 hu p14
   let p16:=nn (fun hu=>k77 hu p7 p15)
   let p17:=fun hu=>k359 hu p16
   let p18:=nn (fun hu=>k397 hu p17 p15 a1 a2 a3 a5 a6)
   let p19:=fun hu=>k159 p18 hu
   let p20:=fun hu=>k396 hu a1 p13
   let p21:=fun hu=>k151 p14 hu
   let p22:=nn (fun hu=>k102 p20 hu p21)
   let p23:=fun hu=>k222 hu p22
   let p24:=nn (fun hu=>k73 p17 p23 hu)
   let p25:=fun hu=>k270 hu p24
   let p26:=nn (fun hu=>k54 p19 hu p25)
   let p27:=fun hu=>k196 p24 hu
   let p28:=nn (fun hu=>k93 hu p4 p27)
   let p29:=fun hu=>k285 hu p28
   k398 p26 p29 a4
  have k402:c 52 = 1 → c 31 ≠ 1 → c 18 ≠ 0 → c 49 ≠ 2 → c 44 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k222 hu a0
   let p1:=fun hu=>k138 hu a0
   let p2:=fun hu=>k225 hu a0
   let p3:=nn (fun hu=>k81 hu p2 a4)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k58 p4 a5 hu)
   let p6:=fun hu=>k277 hu p5
   let p7:=nn (fun hu=>k30 hu p1 p6)
   let p8:=fun hu=>k159 p7 hu
   let p9:=nn (fun hu=>k54 p8 a1 hu)
   let p10:=fun hu=>k270 p9 hu
   let p11:=nn (fun hu=>k73 hu p0 p10)
   let p12:=fun hu=>k194 p11 hu
   let p13:=fun hu=>k346 hu p9
   let p14:=nn (fun hu=>k36 a2 hu p13)
   let p15:=fun hu=>k286 p14 hu
   k93 p12 p15 a3
  have k403:c 41 = 0 → c 31 ≠ 1 → c 18 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=nn (fun hu=>k93 p0 hu a3)
   let p2:=fun hu=>k286 hu p1
   let p3:=fun hu=>k268 hu a0
   let p4:=nn (fun hu=>k54 p3 a1 hu)
   let p5:=fun hu=>k346 hu p4
   k36 a2 p2 p5
  have k404:c 8 = 2 → c 44 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 1 → c 53 ≠ 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k379 hu a6
   let p1:=fun hu=>k396 hu a1 p0
   let p2:=fun hu=>k372 hu
   let p3:=fun hu=>k279 a0 hu
   let p4:=nn (fun hu=>k62 hu p2 p3)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k398 hu p5 a4
   let p7:=fun hu=>k120 a0 hu
   let p8:=fun hu=>k402 hu p6 p5 p7 a1 a2
   let p9:=nn (fun hu=>k102 p1 p8 hu)
   let p10:=fun hu=>k151 hu p9
   let p11:=nn (fun hu=>k88 hu p0 p10)
   let p12:=fun hu=>k403 hu p6 p5 p7
   let p13:=fun hu=>k223 hu p9
   let p14:=nn (fun hu=>k73 p12 hu p13)
   let p15:=fun hu=>k360 p14 hu
   let p16:=nn (fun hu=>k400 p11 hu p15 a6)
   let p17:=fun hu=>k187 hu p16
   let p18:=fun hu=>k218 hu a5
   let p19:=nn (fun hu=>k10 p17 hu p18)
   let p20:=fun hu=>k195 p14 hu
   let p21:=nn (fun hu=>k93 hu p20 p7)
   let p22:=fun hu=>k200 hu p21
   let p23:=fun hu=>k399 hu p20 a1 a2 a3 a4 a5 a6
   let p24:=nn (fun hu=>k49 p22 hu p23)
   k153 p19 p24
  have k405:c 8 = 0 → c 10 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k337 a0 hu
   let p1:=nn (fun hu=>k98 p0 hu a2)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k302 a0 hu
   let p4:=fun hu=>k366 hu
   let p5:=nn (fun hu=>k66 p3 p4 hu)
   let p6:=fun hu=>k247 hu p5
   k19 a1 p2 p6
  have k406:c 2 = 1 → c 44 = 2 → c 37 ≠ 0 → c 43 ≠ 0 → c 29 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=fun hu=>k230 a0 hu
   let p2:=fun hu=>k258 hu a1
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k373 hu
   let p6:=fun hu=>k255 hu a1
   let p7:=nn (fun hu=>k13 p5 hu p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=nn (fun hu=>k86 p4 p8 hu)
   let p10:=fun hu=>k234 hu p9
   let p11:=nn (fun hu=>k45 hu p0 p10)
   let p12:=fun hu=>k356 p11 hu
   let p13:=fun hu=>k252 hu p9
   let p14:=nn (fun hu=>k385 a3 hu a2 p13 a5)
   let p15:=fun hu=>k320 hu p14
   k52 p12 p15 a4
  have k407:c 49 = 2 → c 28 ≠ 0 → c 37 ≠ 0 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k49 a1 hu p0)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k153 hu p1
   let p4:=fun hu=>k218 hu a4
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k400 hu p6 p2 a5
   let p8:=fun hu=>k379 hu a5
   let p9:=nn (fun hu=>k88 p7 p8 hu)
   let p10:=fun hu=>k343 hu p9
   let p11:=nn (fun hu=>k77 hu p2 p10)
   let p12:=fun hu=>k359 hu p11
   let p13:=fun hu=>k196 hu a0
   let p14:=nn (fun hu=>k73 p12 hu p13)
   let p15:=fun hu=>k269 hu p14
   let p16:=fun hu=>k222 p14 hu
   let p17:=fun hu=>k151 p9 hu
   let p18:=nn (fun hu=>k102 hu p16 p17)
   let p19:=fun hu=>k137 hu p18
   let p20:=nn (fun hu=>k396 p18 hu p8)
   let p21:=fun hu=>k387 hu a3 a4 a5
   let p22:=fun hu=>k290 hu a3
   let p23:=fun hu=>k267 hu a3
   let p24:=fun hu=>k394 hu p21 p22 p23 a4 p8
   let p25:=fun hu=>k205 hu a4
   let p26:=fun hu=>k406 hu p20 a2 p24 p23 p25
   let p27:=nn (fun hu=>k5 hu p26 p22)
   let p28:=fun hu=>k229 p27 hu
   let p29:=fun hu=>k258 hu p20
   let p30:=nn (fun hu=>k58 p28 hu p29)
   let p31:=fun hu=>k276 hu p30
   let p32:=nn (fun hu=>k30 p19 p31 hu)
   let p33:=fun hu=>k161 p32 hu
   let p34:=nn (fun hu=>k54 hu p15 p33)
   let p35:=fun hu=>k241 p34 hu
   let p36:=fun hu=>k140 p27 hu
   let p37:=fun hu=>k128 hu p32
   let p38:=nn (fun hu=>k22 p36 hu p37)
   let p39:=fun hu=>k314 p38 hu
   k105 p35 p39 p21
  have k408:c 15 = 2 → c 12 ≠ 0 → c 31 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k54 hu a2 p0)
   let p2:=fun hu=>k241 p1 hu
   let p3:=fun hu=>k128 hu a0
   let p4:=nn (fun hu=>k22 a1 hu p3)
   let p5:=fun hu=>k314 p4 hu
   k105 p2 p5 a3
  have k409:c 44 = 2 → c 49 = 0 → c 37 ≠ 0 → c 43 ≠ 0 → c 53 ≠ 2 → c 2 ≠ 2 → c 29 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k194 hu a1
   let p1:=fun hu=>k406 hu a0 a2 a3 a6 a7
   let p2:=nn (fun hu=>k5 hu p1 a5)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k258 hu a0
   let p5:=nn (fun hu=>k58 p3 hu p4)
   let p6:=fun hu=>k276 hu p5
   let p7:=fun hu=>k140 p2 hu
   let p8:=fun hu=>k285 hu a1
   let p9:=fun hu=>k398 hu p8 a4
   let p10:=fun hu=>k408 hu p7 p9 a4
   let p11:=nn (fun hu=>k30 hu p6 p10)
   let p12:=fun hu=>k137 p11 hu
   let p13:=fun hu=>k226 a0 hu
   let p14:=nn (fun hu=>k102 p12 hu p13)
   let p15:=fun hu=>k222 hu p14
   let p16:=fun hu=>k159 p11 hu
   let p17:=nn (fun hu=>k54 p16 p9 hu)
   let p18:=fun hu=>k270 p17 hu
   k73 p0 p15 p18
  have k410:c 41 = 1 → c 52 ≠ 0 → c 28 ≠ 0 → c 6 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k379 hu a4
   let p1:=fun hu=>k222 a0 hu
   let p2:=nn (fun hu=>k102 a1 p1 hu)
   let p3:=fun hu=>k151 hu p2
   let p4:=nn (fun hu=>k88 hu p0 p3)
   let p5:=fun hu=>k360 a0 hu
   let p6:=nn (fun hu=>k400 p4 hu p5 a4)
   let p7:=fun hu=>k187 hu p6
   let p8:=nn (fun hu=>k10 p7 hu a3)
   let p9:=fun hu=>k341 hu p4
   let p10:=nn (fun hu=>k77 p9 p5 hu)
   let p11:=fun hu=>k355 hu p10
   let p12:=nn (fun hu=>k49 a2 hu p11)
   k153 p8 p12
  have k411:c 8 = 1 → c 37 ≠ 0 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k338 a0 hu
   let p2:=fun hu=>k208 hu a3
   let p3:=nn (fun hu=>k98 hu p1 p2)
   let p4:=fun hu=>k316 hu p3
   let p5:=fun hu=>k407 hu p4 a1 a2 a3 a4
   let p6:=nn (fun hu=>k93 hu p0 p5)
   let p7:=fun hu=>k387 hu a2 a3 a4
   let p8:=fun hu=>k290 hu a2
   let p9:=fun hu=>k267 hu a2
   let p10:=fun hu=>k379 hu a4
   let p11:=fun hu=>k394 hu p7 p8 p9 a3 p10
   let p12:=fun hu=>k205 hu a3
   let p13:=fun hu=>k409 hu p6 a1 p11 p7 p8 p9 p12
   let p14:=fun hu=>k396 hu p13 p10
   let p15:=fun hu=>k194 hu p6
   let p16:=fun hu=>k218 hu a3
   let p17:=fun hu=>k410 hu p14 p4 p16 a4
   let p18:=nn (fun hu=>k73 p15 p17 hu)
   let p19:=fun hu=>k223 p18 hu
   let p20:=nn (fun hu=>k102 p14 hu p19)
   let p21:=fun hu=>k285 hu p6
   let p22:=fun hu=>k398 hu p21 p7
   let p23:=nn (fun hu=>k402 p20 p22 p21 p5 p13 hu)
   let p24:=fun hu=>k230 hu p23
   let p25:=nn (fun hu=>k5 hu p24 p8)
   let p26:=fun hu=>k270 hu p18
   let p27:=nn (fun hu=>k54 hu p22 p26)
   let p28:=fun hu=>k159 hu p27
   let p29:=fun hu=>k138 hu p20
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   let p31:=nn (fun hu=>k408 p30 hu p22 p7)
   k140 p25 p31
  have k412:c 41 = 2 → c 52 ≠ 0 → c 44 ≠ 2 → c 8 = 2 → c 53 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k279 a3 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k398 hu p3 a4
   let p5:=fun hu=>k270 hu a0
   let p6:=nn (fun hu=>k54 hu p4 p5)
   let p7:=fun hu=>k159 hu p6
   let p8:=fun hu=>k223 a0 hu
   let p9:=nn (fun hu=>k102 a1 hu p8)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k30 p7 p10 hu)
   let p12:=fun hu=>k120 a3 hu
   let p13:=nn (fun hu=>k402 p9 p4 p3 p12 a2 hu)
   let p14:=fun hu=>k230 hu p13
   let p15:=nn (fun hu=>k5 hu p14 a5)
   let p16:=fun hu=>k140 p15 hu
   k408 p11 p16 p4 a4
  have k413:c 44 ≠ 2 → c 8 = 2 → c 53 ≠ 2 → c 2 ≠ 2 → c 6 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k279 a1 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k398 hu p3 a2
   let p5:=fun hu=>k120 a1 hu
   let p6:=fun hu=>k403 hu p4 p3 p5
   let p7:=fun hu=>k379 hu a5
   let p8:=fun hu=>k396 hu a0 p7
   let p9:=fun hu=>k412 hu p8 a0 a1 a2 a3
   let p10:=nn (fun hu=>k73 p6 hu p9)
   let p11:=nn (fun hu=>k410 p10 p8 hu a4 a5)
   let p12:=fun hu=>k195 p10 hu
   let p13:=nn (fun hu=>k93 hu p12 p5)
   k200 p11 p13
  have k414:c 37 ≠ 0 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu a1 a2 a3
   let p1:=fun hu=>k290 hu a1
   let p2:=fun hu=>k267 hu a1
   let p3:=fun hu=>k379 hu a3
   let p4:=fun hu=>k394 hu p0 p1 p2 a2 p3
   let p5:=fun hu=>k205 hu a2
   let p6:=fun hu=>k378 hu p4 p5
   let p7:=fun hu=>k208 hu a2
   let p8:=fun hu=>k405 hu p6 p7
   let p9:=fun hu=>k411 hu a0 a1 a2 a3
   let p10:=nn (fun hu=>k14 p8 p9 hu)
   let p11:=fun hu=>k218 hu a2
   let p12:=nn (fun hu=>k413 hu p10 p0 p1 p11 a3)
   let p13:=fun hu=>k406 hu p12 a0 p4 p2 p5
   let p14:=nn (fun hu=>k5 hu p13 p1)
   let p15:=fun hu=>k229 p14 hu
   let p16:=fun hu=>k258 hu p12
   let p17:=nn (fun hu=>k58 p15 hu p16)
   let p18:=fun hu=>k276 hu p17
   let p19:=fun hu=>k140 p14 hu
   let p20:=fun hu=>k372 hu
   let p21:=fun hu=>k279 p10 hu
   let p22:=nn (fun hu=>k62 hu p20 p21)
   let p23:=fun hu=>k145 hu p22
   let p24:=fun hu=>k398 hu p23 p0
   let p25:=fun hu=>k408 hu p19 p24 p0
   let p26:=nn (fun hu=>k30 hu p18 p25)
   let p27:=fun hu=>k120 p10 hu
   let p28:=fun hu=>k403 hu p24 p23 p27
   let p29:=fun hu=>k409 p12 hu a0 p4 p0 p1 p2 p5
   let p30:=nn (fun hu=>k93 p29 hu p27)
   let p31:=fun hu=>k195 hu p30
   let p32:=nn (fun hu=>k73 p28 p31 hu)
   let p33:=fun hu=>k270 hu p32
   let p34:=nn (fun hu=>k54 hu p24 p33)
   k159 p26 p34
  have k415:c 33 = 0 → c 46 ≠ 1 → c 27 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a3)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k86 p3 a1 hu)
   let p5:=fun hu=>k234 hu p4
   k45 a2 p2 p5
  have k416:c 31 ≠ 1 → c 31 ≠ 2 → c 12 ≠ 0 → c 15 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k54 hu a0 a1)
   let p1:=fun hu=>k159 hu p0
   let p2:=fun hu=>k408 hu a2 a0 a4
   k30 p1 a3 p2
  have k417:c 41 = 2 → c 12 ≠ 0 → c 15 ≠ 1 → c 8 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k416 hu p0 a1 a2 a4)
   let p2:=nn (fun hu=>k398 p1 hu a4)
   let p3:=fun hu=>k285 p2 hu
   let p4:=fun hu=>k196 a0 hu
   let p5:=nn (fun hu=>k93 p3 hu p4)
   let p6:=fun hu=>k119 hu p5
   let p7:=fun hu=>k145 p2 hu
   let p8:=fun hu=>k372 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k279 hu p9
   k14 a3 p6 p10
  have k418:c 41 = 1 → c 12 ≠ 0 → c 15 ≠ 1 → c 52 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 hu a0
   let p1:=fun hu=>k408 hu a1 p0 a4
   let p2:=nn (fun hu=>k30 hu a2 p1)
   let p3:=fun hu=>k222 a0 hu
   let p4:=nn (fun hu=>k102 hu p3 a3)
   k137 p2 p4
  have k419:c 28 = 1 → c 42 ≠ 0 → c 6 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a2)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k354 a0 hu
   let p4:=fun hu=>k400 hu p2 p3 a3
   let p5:=fun hu=>k379 hu a3
   let p6:=nn (fun hu=>k77 a1 p3 hu)
   let p7:=fun hu=>k343 p6 hu
   k88 p4 p5 p7
  have k420:c 49 ≠ 2 → c 31 ≠ 1 → c 41 = 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a2 hu
   let p1:=nn (fun hu=>k93 p0 hu a0)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k14 a3 p2 hu)
   let p4:=nn (fun hu=>k403 a2 a1 hu a0)
   let p5:=fun hu=>k145 p4 hu
   let p6:=fun hu=>k372 hu
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   k279 p3 p7
  have k421:c 49 = 2 → c 28 ≠ 1 → c 8 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k49 hu a1 p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k14 a2 hu p3)
   let p5:=fun hu=>k338 p4 hu
   k98 p2 p5 a3
  have k422:c 41 = 0 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=fun hu=>k218 hu a2
   let p2:=fun hu=>k419 hu p0 p1 a3
   let p3:=fun hu=>k387 hu a1 a2 a3
   let p4:=fun hu=>k290 hu a1
   let p5:=fun hu=>k267 hu a1
   let p6:=fun hu=>k379 hu a3
   let p7:=fun hu=>k394 hu p3 p4 p5 a2 p6
   let p8:=fun hu=>k205 hu a2
   let p9:=fun hu=>k378 hu p7 p8
   let p10:=fun hu=>k208 hu a2
   let p11:=fun hu=>k405 hu p9 p10
   let p12:=fun hu=>k421 hu p2 p11 p10
   let p13:=nn (fun hu=>k420 p12 hu a0 p11)
   let p14:=nn (fun hu=>k398 p13 hu p3)
   let p15:=fun hu=>k372 hu
   let p16:=fun hu=>k194 a0 hu
   let p17:=nn (fun hu=>k93 p16 hu p12)
   let p18:=fun hu=>k119 hu p17
   let p19:=nn (fun hu=>k14 p11 p18 hu)
   let p20:=fun hu=>k279 p19 hu
   let p21:=nn (fun hu=>k62 hu p15 p20)
   k145 p14 p21
  have k423:c 31 = 1 → c 41 ≠ 0 → c 8 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k73 a1 p0 hu)
   let p2:=fun hu=>k242 a0 hu
   let p3:=nn (fun hu=>k105 hu p2 a3)
   let p4:=fun hu=>k313 hu p3
   let p5:=fun hu=>k160 hu a0
   k417 p1 p4 p5 a2 a3
  have k424:c 15 ≠ 1 → c 41 = 2 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k387 hu a2 a3 a4
   let p2:=fun hu=>k290 hu a2
   let p3:=fun hu=>k267 hu a2
   let p4:=fun hu=>k379 hu a4
   let p5:=fun hu=>k394 hu p1 p2 p3 a3 p4
   let p6:=fun hu=>k205 hu a3
   let p7:=fun hu=>k378 hu p5 p6
   let p8:=fun hu=>k208 hu a3
   let p9:=fun hu=>k405 hu p7 p8
   let p10:=nn (fun hu=>k417 a1 hu a0 p9 p1)
   let p11:=fun hu=>k126 p10 hu
   let p12:=fun hu=>k75 hu a1
   let p13:=fun hu=>k361 a1 hu
   let p14:=fun hu=>k140 hu p10
   let p15:=nn (fun hu=>k5 p14 hu p2)
   let p16:=fun hu=>k230 p15 hu
   let p17:=fun hu=>k236 p15 hu
   let p18:=nn (fun hu=>k397 p11 p12 p13 hu p16 p17 a3 a4)
   let p19:=fun hu=>k255 hu p18
   let p20:=nn (fun hu=>k13 p0 hu p19)
   let p21:=nn (fun hu=>k30 p11 a0 hu)
   let p22:=fun hu=>k277 p21 hu
   let p23:=nn (fun hu=>k58 hu p16 p22)
   let p24:=nn (fun hu=>k414 hu a2 a3 a4)
   let p25:=fun hu=>k168 hu p24
   let p26:=nn (fun hu=>k415 p23 hu p25 p2)
   k162 p20 p26
  have k425:c 41 = 2 → c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k424 hu a0 a1 a2 a3)
   let p1:=fun hu=>k276 p0 hu
   let p2:=fun hu=>k138 p0 hu
   let p3:=fun hu=>k223 a0 hu
   let p4:=nn (fun hu=>k102 hu p2 p3)
   let p5:=fun hu=>k379 hu a3
   let p6:=nn (fun hu=>k396 p4 hu p5)
   let p7:=fun hu=>k258 hu p6
   let p8:=nn (fun hu=>k58 hu p1 p7)
   let p9:=fun hu=>k373 hu
   let p10:=fun hu=>k255 hu p6
   let p11:=nn (fun hu=>k13 p9 hu p10)
   let p12:=fun hu=>k162 p11 hu
   let p13:=nn (fun hu=>k414 hu a1 a2 a3)
   let p14:=fun hu=>k168 hu p13
   let p15:=fun hu=>k290 hu a1
   k415 p8 p12 p14 p15
  have k426:c 44 = 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k13 p2 hu p3)
   let p5:=fun hu=>k162 p4 hu
   k415 p1 p5 a2 a3
  have k427:c 28 = 0 → c 49 ≠ 1 → c 8 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=fun hu=>k50 a0 hu
   let p2:=fun hu=>k421 hu p1 a2 a3
   k93 p0 a1 p2
  have k428:c 54 = 2 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k422 hu a0 a1 a2
   let p1:=fun hu=>k425 hu a0 a1 a2
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k195 p2 hu
   let p4:=fun hu=>k387 hu a0 a1 a2
   let p5:=fun hu=>k290 hu a0
   let p6:=fun hu=>k267 hu a0
   let p7:=fun hu=>k379 hu a2
   let p8:=fun hu=>k394 hu p4 p5 p6 a1 p7
   let p9:=fun hu=>k205 hu a1
   let p10:=fun hu=>k378 hu p8 p9
   let p11:=fun hu=>k208 hu a1
   let p12:=fun hu=>k405 hu p10 p11
   let p13:=fun hu=>k427 hu p3 p12 p11
   let p14:=fun hu=>k218 hu a1
   let p15:=nn (fun hu=>k410 p2 hu p13 p14 a2)
   let p16:=nn (fun hu=>k396 p15 hu p7)
   let p17:=nn (fun hu=>k414 hu a0 a1 a2)
   let p18:=fun hu=>k168 hu p17
   let p19:=nn (fun hu=>k426 p16 hu p18 p5)
   let p20:=fun hu=>k230 hu p19
   let p21:=nn (fun hu=>k5 hu p20 p5)
   let p22:=fun hu=>k276 hu p19
   let p23:=fun hu=>k103 p15 hu
   let p24:=nn (fun hu=>k418 p2 hu p22 p23 p4)
   k140 p21 p24
  have k429:c 40 = 1 → c 0 ≠ 0 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k2 a1 p1 hu)
   let p3:=fun hu=>k144 p2 hu
   let p4:=nn (fun hu=>k9 hu p0 p3)
   let p5:=fun hu=>k179 p4 hu
   let p6:=fun hu=>k326 a0 hu
   let p7:=nn (fun hu=>k95 hu p6 a2)
   let p8:=fun hu=>k190 hu p7
   let p9:=fun hu=>k178 p2 hu
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k260 p10 hu
   k63 p5 p11 a3
  have k430:c 2 = 0 → c 12 ≠ 2 → c 15 ≠ 1 → c 43 ≠ 0 → c 41 = 1 → c 52 ≠ 2 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k375 hu
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k140 a0 hu
   let p4:=nn (fun hu=>k418 a4 p3 a2 a5 hu)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k85 hu p2 p5)
   let p7:=fun hu=>k273 hu p6
   let p8:=fun hu=>k288 a0 hu
   let p9:=nn (fun hu=>k106 p8 hu a6)
   let p10:=fun hu=>k214 hu p9
   let p11:=nn (fun hu=>k39 p7 p10 hu)
   let p12:=fun hu=>k182 p11 hu
   let p13:=nn (fun hu=>k57 hu p1 p12)
   let p14:=fun hu=>k174 hu p13
   let p15:=fun hu=>k281 hu p9
   let p16:=nn (fun hu=>k43 p14 p15 hu)
   let p17:=fun hu=>k156 hu p16
   let p18:=nn (fun hu=>k4 hu p0 p17)
   let p19:=fun hu=>k263 hu p18
   let p20:=fun hu=>k429 hu p19 a8 a9
   let p21:=fun hu=>k123 p16 hu
   let p22:=nn (fun hu=>k71 hu p20 p21)
   let p23:=fun hu=>k325 p22 hu
   let p24:=nn (fun hu=>k95 p23 hu a8)
   let p25:=fun hu=>k172 hu p24
   let p26:=fun hu=>k134 hu p22
   let p27:=fun hu=>k266 hu p9
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k321 p28 hu
   let p30:=nn (fun hu=>k90 hu p25 p29)
   let p31:=fun hu=>k322 hu p30
   let p32:=nn (fun hu=>k385 a3 p25 p31 hu a7)
   let p33:=fun hu=>k235 a0 hu
   let p34:=fun hu=>k358 hu p28
   let p35:=nn (fun hu=>k45 p33 hu p34)
   let p36:=fun hu=>k169 p35 hu
   let p37:=nn (fun hu=>k67 p31 p36 hu)
   k348 p32 p37
  have k431:c 27 = 1 → c 29 ≠ 0 → c 48 ≠ 1 → c 43 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=nn (fun hu=>k52 a1 p0 hu)
   let p2:=fun hu=>k321 p1 hu
   let p3:=nn (fun hu=>k90 hu a2 p2)
   let p4:=fun hu=>k322 hu p3
   let p5:=nn (fun hu=>k385 a3 a2 p4 hu a4)
   let p6:=fun hu=>k169 a0 hu
   let p7:=nn (fun hu=>k67 p4 p6 hu)
   k348 p5 p7
  have k432:c 27 = 0 → c 48 ≠ 1 → c 43 ≠ 0 → c 46 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k385 a2 a1 p0 hu a4)
   let p2:=fun hu=>k232 a0 hu
   let p3:=nn (fun hu=>k86 p2 a3 hu)
   k252 p1 p3
  have k433:c 21 = 0 → c 15 ≠ 1 → c 41 = 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k85 p0 p1 hu)
   let p3:=fun hu=>k349 hu a0
   let p4:=nn (fun hu=>k418 a2 p3 a1 a3 hu)
   k125 p2 p4
  have k434:c 50 = 1 → c 26 ≠ 0 → c 27 ≠ 2 → c 43 ≠ 0 → c 46 ≠ 1 → c 54 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k432 hu p0 a3 a4 a6
   let p2:=nn (fun hu=>k45 p1 hu a2)
   let p3:=nn (fun hu=>k431 p2 hu p0 a3 a6)
   let p4:=fun hu=>k265 p3 hu
   let p5:=nn (fun hu=>k106 p4 hu a5)
   let p6:=fun hu=>k281 hu p5
   let p7:=fun hu=>k134 p3 hu
   let p8:=fun hu=>k326 hu a0
   let p9:=nn (fun hu=>k71 p7 p8 hu)
   let p10:=fun hu=>k123 hu p9
   k43 a1 p6 p10
  have k435:c 26 = 2 → c 40 ≠ 0 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k71 a1 hu p0)
   let p2:=fun hu=>k370 hu
   let p3:=fun hu=>k156 hu a0
   let p4:=nn (fun hu=>k4 hu p2 p3)
   let p5:=fun hu=>k263 hu p4
   k429 p1 p5 a2 a3
  have k436:c 29 = 1 → c 27 ≠ 2 → c 43 ≠ 0 → c 46 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k432 hu p0 a2 a3 a4
   let p2:=fun hu=>k357 hu a0
   k45 p1 p2 a1
  have k437:c 29 = 0 → c 21 ≠ 0 → c 54 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k106 p0 hu a2)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k134 a0 hu
   let p4:=fun hu=>k435 hu p3 a3 a4
   let p5:=nn (fun hu=>k43 hu p2 p4)
   let p6:=fun hu=>k174 p5 hu
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k214 hu p1
   let p9:=nn (fun hu=>k39 a1 p8 hu)
   let p10:=fun hu=>k182 p9 hu
   k57 p6 p7 p10
  have k438:c 26 = 0 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=nn (fun hu=>k106 p0 hu a2)
   let p2:=fun hu=>k214 hu p1
   let p3:=fun hu=>k174 a0 hu
   let p4:=fun hu=>k375 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k182 hu p5
   k39 a1 p2 p6
  have k439:c 27 ≠ 2 → c 21 ≠ 0 → c 43 ≠ 0 → c 46 ≠ 1 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k438 hu a1 a4
   let p1:=fun hu=>k434 hu p0 a0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k95 hu p1 a6)
   let p3:=fun hu=>k325 hu p2
   let p4:=fun hu=>k435 hu p3 a6 a7
   let p5:=nn (fun hu=>k43 p0 hu p4)
   let p6:=fun hu=>k437 hu a1 a4 a6 a7
   let p7:=fun hu=>k436 hu a0 a2 a3 a5
   let p8:=nn (fun hu=>k52 p6 p7 hu)
   let p9:=fun hu=>k136 p8 hu
   let p10:=nn (fun hu=>k71 p3 hu p9)
   k122 p5 p10
  have k440:c 15 ≠ 1 → c 43 ≠ 0 → c 41 = 1 → c 44 = 2 → c 15 ≠ 0 → c 52 ≠ 2 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k30 a4 a0 hu)
   let p1:=fun hu=>k128 hu p0
   let p2:=fun hu=>k430 hu p1 a0 a1 a2 a5 a6 a7 a8 a9
   let p3:=fun hu=>k433 hu a0 a2 a5
   let p4:=fun hu=>k373 hu
   let p5:=fun hu=>k255 hu a3
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k162 p6 hu
   let p8:=nn (fun hu=>k439 hu p3 a1 p7 a6 a7 a8 a9)
   let p9:=fun hu=>k237 hu p8
   let p10:=nn (fun hu=>k5 p2 hu p9)
   let p11:=fun hu=>k47 hu p8
   let p12:=nn (fun hu=>k426 a3 hu p11 p9)
   k230 p10 p12
  have k441:c 43 ≠ 0 → c 41 = 1 → c 44 = 2 → c 15 ≠ 0 → c 52 ≠ 2 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k440 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k276 p0 hu
   let p2:=fun hu=>k258 hu a2
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k229 hu p3
   let p5:=fun hu=>k238 p3 hu
   let p6:=fun hu=>k373 hu
   let p7:=fun hu=>k255 hu a2
   let p8:=nn (fun hu=>k13 p6 hu p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k86 p5 p9 hu)
   let p11:=fun hu=>k234 hu p10
   let p12:=nn (fun hu=>k439 p11 hu a0 p9 a5 a6 a7 a8)
   let p13:=fun hu=>k213 p12 hu
   let p14:=nn (fun hu=>k106 p13 hu a5)
   let p15:=fun hu=>k289 hu p14
   let p16:=fun hu=>k349 hu p12
   let p17:=fun hu=>k127 hu p0
   let p18:=nn (fun hu=>k22 p16 p17 hu)
   let p19:=fun hu=>k142 hu p18
   k5 p4 p15 p19
  have k442:c 10 = 0 → c 8 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k98 p0 hu a2)
   let p2:=fun hu=>k338 hu p1
   let p3:=fun hu=>k246 a0 hu
   let p4:=fun hu=>k366 hu
   let p5:=nn (fun hu=>k66 p3 p4 hu)
   let p6:=fun hu=>k303 hu p5
   k14 a1 p2 p6
  have k443:c 15 = 1 → c 43 ≠ 0 → c 44 = 2 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=fun hu=>k258 hu a2
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k238 p2 hu
   let p5:=fun hu=>k373 hu
   let p6:=fun hu=>k255 hu a2
   let p7:=nn (fun hu=>k13 p5 hu p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=nn (fun hu=>k86 p4 p8 hu)
   let p10:=fun hu=>k234 hu p9
   let p11:=nn (fun hu=>k439 p10 hu a1 p8 a3 a4 a5 a6)
   let p12:=fun hu=>k213 p11 hu
   let p13:=nn (fun hu=>k106 p12 hu a3)
   let p14:=fun hu=>k289 hu p13
   let p15:=fun hu=>k349 hu p11
   let p16:=fun hu=>k127 hu a0
   let p17:=nn (fun hu=>k22 p15 p16 hu)
   let p18:=fun hu=>k142 hu p17
   k5 p3 p14 p18
  have k444:c 21 = 0 → c 15 ≠ 1 → c 41 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k85 p0 p1 hu)
   let p3:=fun hu=>k349 hu a0
   let p4:=nn (fun hu=>k417 a2 p3 a1 a3 hu)
   k125 p2 p4
  have k445:c 8 ≠ 0 → c 44 = 2 → c 41 ≠ 0 → c 15 ≠ 0 → c 52 ≠ 2 → c 54 ≠ 2 → c 51 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k442 hu a0 a6
   let p1:=fun hu=>k383 hu p0 a7
   let p2:=fun hu=>k443 hu p1 a1 a5 a7 a8 a9
   let p3:=fun hu=>k441 p1 hu a1 a3 a4 a5 a7 a8 a9
   let p4:=nn (fun hu=>k73 a2 p3 hu)
   let p5:=fun hu=>k444 hu p2 p4 a0
   let p6:=fun hu=>k373 hu
   let p7:=fun hu=>k255 hu a1
   let p8:=nn (fun hu=>k13 p6 hu p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k439 hu p5 p1 p9 a5 a7 a8 a9)
   let p11:=fun hu=>k47 hu p10
   let p12:=fun hu=>k237 hu p10
   let p13:=nn (fun hu=>k426 a1 hu p11 p12)
   let p14:=fun hu=>k230 hu p13
   let p15:=nn (fun hu=>k5 hu p14 p12)
   let p16:=fun hu=>k437 hu p5 a5 a8 a9
   let p17:=fun hu=>k358 p10 hu
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k266 p18 hu
   let p20:=nn (fun hu=>k106 hu p19 a5)
   k288 p15 p20
  have k446:c 29 = 2 → c 40 ≠ 0 → c 48 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=nn (fun hu=>k90 hu a2 p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k136 a0 hu
   let p4:=nn (fun hu=>k71 a1 hu p3)
   let p5:=fun hu=>k326 p4 hu
   k95 p2 p5 a3
  have k447:c 52 = 0 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k103 a0 hu
   let p2:=fun hu=>k292 hu a2
   let p3:=fun hu=>k379 hu p2
   let p4:=nn (fun hu=>k396 a0 hu p3)
   let p5:=fun hu=>k137 hu a0
   let p6:=fun hu=>k428 hu a1 p2
   let p7:=fun hu=>k208 hu a1
   let p8:=fun hu=>k205 hu a1
   let p9:=fun hu=>k133 hu a1
   let p10:=fun hu=>k158 hu a2
   let p11:=nn (fun hu=>k445 hu p4 p0 p5 p1 p6 p7 p8 p9 p10)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k337 p11 hu
   let p14:=nn (fun hu=>k98 p13 hu p7)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k388 hu p1 p12 p15 p3
   let p17:=nn (fun hu=>k73 p0 p16 hu)
   let p18:=nn (fun hu=>k390 p17 hu p11)
   let p19:=fun hu=>k381 p11 p16 hu
   let p20:=nn (fun hu=>k389 p18 p5 hu p19)
   let p21:=fun hu=>k350 p20 hu
   let p22:=fun hu=>k242 p18 hu
   let p23:=nn (fun hu=>k105 hu p22 p19)
   let p24:=fun hu=>k124 hu p23
   let p25:=fun hu=>k362 hu
   let p26:=nn (fun hu=>k85 p24 p25 hu)
   let p27:=fun hu=>k274 hu p26
   let p28:=nn (fun hu=>k39 hu p21 p27)
   let p29:=fun hu=>k213 p28 hu
   let p30:=nn (fun hu=>k106 p29 hu p6)
   let p31:=fun hu=>k266 hu p30
   let p32:=fun hu=>k281 hu p30
   let p33:=fun hu=>k181 p28 hu
   let p34:=fun hu=>k375 hu
   let p35:=nn (fun hu=>k57 p33 p34 hu)
   let p36:=fun hu=>k175 hu p35
   let p37:=nn (fun hu=>k43 hu p32 p36)
   let p38:=fun hu=>k121 p37 hu
   let p39:=nn (fun hu=>k405 p11 hu p7)
   let p40:=fun hu=>k209 p39 hu
   let p41:=nn (fun hu=>k27 p40 hu p8)
   let p42:=fun hu=>k165 p41 hu
   let p43:=fun hu=>k446 hu p38 p42 p9
   let p44:=nn (fun hu=>k52 hu p31 p43)
   let p45:=fun hu=>k356 hu p44
   let p46:=nn (fun hu=>k378 p39 hu p8)
   let p47:=fun hu=>k332 hu p46
   let p48:=fun hu=>k392 hu p42 p47 p43
   let p49:=fun hu=>k393 hu p46
   k45 p45 p48 p49
  have k448:c 53 = 0 → c 12 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k350 p1 hu
   let p3:=fun hu=>k124 hu a0
   let p4:=fun hu=>k362 hu
   let p5:=nn (fun hu=>k85 p3 p4 hu)
   let p6:=fun hu=>k274 hu p5
   k39 a2 p2 p6
  have k449:c 52 ≠ 2 → c 15 ≠ 0 → c 41 ≠ 2 → c 31 ≠ 1 → c 28 ≠ 1 → c 49 ≠ 0 → c 52 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k102 a6 hu a0)
   let p1:=fun hu=>k222 hu p0
   let p2:=nn (fun hu=>k73 hu p1 a2)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k138 hu p0
   let p5:=nn (fun hu=>k30 a1 p4 hu)
   let p6:=fun hu=>k161 p5 hu
   k54 p3 a3 p6
  have k450:c 53 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 2 → c 43 = 0 → c 52 ≠ 0 → c 55 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k394 a3 a0 hu a2 a5 a6)
   let p1:=fun hu=>k142 p0 hu
   let p2:=fun hu=>k448 hu p1 a1
   let p3:=nn (fun hu=>k105 p2 hu a0)
   let p4:=fun hu=>k314 hu p3
   let p5:=nn (fun hu=>k22 hu p4 p1)
   let p6:=fun hu=>k126 p5 hu
   let p7:=fun hu=>k242 hu p3
   let p8:=fun hu=>k205 hu a5
   let p9:=nn (fun hu=>k383 a3 hu p8)
   let p10:=fun hu=>k208 hu a5
   let p11:=nn (fun hu=>k442 p9 hu p10)
   let p12:=fun hu=>k390 hu p7 p11
   let p13:=fun hu=>k183 p9 hu
   let p14:=nn (fun hu=>k98 p13 hu p10)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k118 p11 hu
   let p17:=nn (fun hu=>k449 hu p6 p12 p7 p15 p16 a4 a6)
   let p18:=fun hu=>k226 hu p17
   let p19:=fun hu=>k139 hu p17
   let p20:=nn (fun hu=>k30 p6 hu p19)
   let p21:=fun hu=>k276 p20 hu
   let p22:=fun hu=>k376 hu p18 p21
   let p23:=fun hu=>k129 hu a3
   let p24:=fun hu=>k374 hu
   let p25:=nn (fun hu=>k69 p23 p24 hu)
   let p26:=fun hu=>k336 hu p25
   let p27:=nn (fun hu=>k37 p22 hu p26)
   let p28:=fun hu=>k115 hu a3
   let p29:=nn (fun hu=>k27 p28 hu p8)
   let p30:=fun hu=>k165 p29 hu
   let p31:=fun hu=>k332 hu a3
   let p32:=fun hu=>k392 hu p30 p31 a2
   let p33:=fun hu=>k393 hu a3
   let p34:=nn (fun hu=>k45 hu p32 p33)
   let p35:=fun hu=>k232 p34 hu
   let p36:=fun hu=>k377 hu p18 p21
   let p37:=nn (fun hu=>k86 p35 hu p36)
   k251 p27 p37
  have k451:c 29 ≠ 2 → c 43 = 0 → c 52 ≠ 0 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 hu a3
   let p1:=nn (fun hu=>k383 a1 hu p0)
   let p2:=fun hu=>k208 hu a3
   let p3:=nn (fun hu=>k442 p1 hu p2)
   let p4:=fun hu=>k115 hu a1
   let p5:=nn (fun hu=>k27 p4 hu p0)
   let p6:=fun hu=>k165 p5 hu
   let p7:=fun hu=>k332 hu a1
   let p8:=fun hu=>k392 hu p6 p7 a0
   let p9:=fun hu=>k393 hu a1
   let p10:=nn (fun hu=>k45 hu p8 p9)
   let p11:=fun hu=>k356 p10 hu
   let p12:=nn (fun hu=>k52 p11 hu a0)
   let p13:=fun hu=>k266 p12 hu
   let p14:=fun hu=>k428 hu a3 a4
   let p15:=nn (fun hu=>k106 hu p13 p14)
   let p16:=fun hu=>k213 hu p15
   let p17:=fun hu=>k379 hu a4
   let p18:=nn (fun hu=>k450 hu p16 a0 a1 a2 a3 p17)
   let p19:=nn (fun hu=>k381 p3 hu p18)
   let p20:=fun hu=>k269 hu p19
   let p21:=fun hu=>k243 hu p18
   let p22:=nn (fun hu=>k54 hu p20 p21)
   let p23:=fun hu=>k159 hu p22
   let p24:=fun hu=>k118 p3 hu
   let p25:=fun hu=>k183 p1 hu
   let p26:=nn (fun hu=>k98 p25 hu p2)
   let p27:=fun hu=>k317 hu p26
   let p28:=nn (fun hu=>k388 p19 hu p24 p27 p17)
   let p29:=fun hu=>k139 hu p28
   let p30:=nn (fun hu=>k30 p23 hu p29)
   let p31:=nn (fun hu=>k380 p28 p8 hu p23 p21 a3 a4)
   k276 p30 p31
  have k452:c 15 = 1 → c 44 ≠ 2 → c 26 ≠ 0 → c 20 ≠ 2 → c 27 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=fun hu=>k376 hu a1 p0
   let p2:=nn (fun hu=>k37 p1 hu a3)
   let p3:=fun hu=>k251 p2 hu
   let p4:=fun hu=>k377 hu a1 p0
   let p5:=nn (fun hu=>k86 hu p3 p4)
   let p6:=fun hu=>k232 hu p5
   let p7:=nn (fun hu=>k45 p6 hu a4)
   let p8:=fun hu=>k236 hu p7
   let p9:=fun hu=>k238 hu p5
   let p10:=nn (fun hu=>k58 p9 p0 hu)
   let p11:=fun hu=>k231 hu p10
   let p12:=nn (fun hu=>k5 hu p8 p11)
   let p13:=fun hu=>k288 p12 hu
   let p14:=nn (fun hu=>k106 p13 hu a5)
   let p15:=fun hu=>k214 hu p14
   let p16:=fun hu=>k140 p12 hu
   let p17:=fun hu=>k127 hu a0
   let p18:=nn (fun hu=>k22 p16 p17 hu)
   let p19:=fun hu=>k351 p18 hu
   let p20:=nn (fun hu=>k39 hu p15 p19)
   let p21:=fun hu=>k181 p20 hu
   let p22:=fun hu=>k375 hu
   let p23:=fun hu=>k281 hu p14
   let p24:=nn (fun hu=>k43 a2 p23 hu)
   let p25:=fun hu=>k175 p24 hu
   k57 p21 p22 p25
  have k453:c 21 = 0 → c 26 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k106 p0 hu a2)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k181 a0 hu
   let p4:=fun hu=>k375 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k175 hu p5
   k43 a1 p2 p6
  have k454:c 53 = 2 → c 31 ≠ 0 → c 8 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k54 a1 hu p0)
   let p2:=nn (fun hu=>k381 a2 hu a0)
   k269 p1 p2
  have k455:c 2 = 1 → c 53 ≠ 2 → c 44 ≠ 2 → c 28 ≠ 1 → c 20 ≠ 2 → c 8 = 0 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a6)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k230 a0 hu
   let p4:=fun hu=>k376 hu a2 p3
   let p5:=nn (fun hu=>k37 p4 hu a4)
   let p6:=fun hu=>k251 p5 hu
   let p7:=fun hu=>k377 hu a2 p3
   k86 p2 p6 p7
  have k456:c 12 ≠ 2 → c 53 ≠ 2 → c 12 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k448 hu a0 a3
   let p1:=nn (fun hu=>k22 a2 hu a0)
   let p2:=fun hu=>k314 p1 hu
   k105 p0 p2 a1
  have k457:c 52 = 2 → c 26 ≠ 0 → c 28 ≠ 1 → c 20 ≠ 2 → c 8 = 0 → c 27 ≠ 2 → c 54 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k452 hu p0 a1 a3 a5 a6
   let p2:=fun hu=>k139 hu a0
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k454 hu p4 a4
   let p6:=fun hu=>k455 hu p5 p0 a2 a3 a4 a5 a7
   let p7:=fun hu=>k126 hu p3
   let p8:=fun hu=>k453 hu a1 a6
   let p9:=nn (fun hu=>k456 hu p5 p7 p8)
   let p10:=fun hu=>k142 hu p9
   let p11:=nn (fun hu=>k5 hu p6 p10)
   let p12:=fun hu=>k288 p11 hu
   let p13:=fun hu=>k351 p9 hu
   let p14:=nn (fun hu=>k39 p8 hu p13)
   let p15:=fun hu=>k214 p14 hu
   k106 p12 p15 a6
  have k458:c 15 = 0 → c 53 ≠ 2 → c 21 ≠ 0 → c 28 ≠ 1 → c 20 ≠ 2 → c 8 = 0 → c 27 ≠ 2 → c 54 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k126 hu a0
   let p2:=nn (fun hu=>k456 hu a1 p1 a2)
   let p3:=fun hu=>k351 p2 hu
   let p4:=nn (fun hu=>k39 a2 hu p3)
   let p5:=fun hu=>k214 p4 hu
   let p6:=nn (fun hu=>k106 hu p5 a7)
   let p7:=fun hu=>k288 hu p6
   let p8:=fun hu=>k142 hu p2
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k58 p0 p10 hu)
   let p12:=nn (fun hu=>k455 p9 a1 hu a3 a4 a5 a6 a8)
   k258 p11 p12
  have k459:c 43 = 0 → c 52 ≠ 0 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k451 hu a0 a1 a2 a3)
   let p1:=fun hu=>k115 hu a0
   let p2:=fun hu=>k205 hu a2
   let p3:=nn (fun hu=>k27 p1 hu p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k133 hu a2
   let p6:=nn (fun hu=>k446 p0 hu p4 p5)
   let p7:=fun hu=>k121 hu p6
   let p8:=nn (fun hu=>k383 a0 hu p2)
   let p9:=fun hu=>k183 p8 hu
   let p10:=fun hu=>k208 hu a2
   let p11:=nn (fun hu=>k98 p9 hu p10)
   let p12:=fun hu=>k317 hu p11
   let p13:=fun hu=>k129 hu a0
   let p14:=fun hu=>k374 hu
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k336 hu p15
   let p17:=nn (fun hu=>k442 p8 hu p10)
   let p18:=fun hu=>k393 hu a0
   let p19:=fun hu=>k428 hu a2 a3
   let p20:=fun hu=>k379 hu a3
   let p21:=fun hu=>k457 hu p7 p12 p16 p17 p18 p19 p20
   let p22:=nn (fun hu=>k102 a1 hu p21)
   let p23:=fun hu=>k222 hu p22
   let p24:=fun hu=>k381 p17 p23 hu
   let p25:=fun hu=>k453 hu p7 p19
   let p26:=fun hu=>k458 hu p24 p25 p12 p16 p17 p18 p19 p20
   let p27:=fun hu=>k138 hu p22
   let p28:=nn (fun hu=>k30 p26 p27 hu)
   let p29:=fun hu=>k128 hu p28
   let p30:=fun hu=>k448 hu p29 p25
   let p31:=nn (fun hu=>k105 p30 hu p24)
   let p32:=fun hu=>k242 hu p31
   let p33:=fun hu=>k390 hu p32 p17
   let p34:=fun hu=>k118 p17 hu
   k449 p21 p26 p33 p32 p12 p34 a1 p20
  have k460:c 46 = 1 → c 53 ≠ 2 → c 8 ≠ 0 → c 55 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k162 hu a0
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k255 p2 hu
   let p4:=fun hu=>k239 hu a0
   let p5:=fun hu=>k233 hu a0
   let p6:=fun hu=>k401 hu p3 p4 p5 a1 a3 a4
   let p7:=fun hu=>k404 hu p3 p4 p5 a1 a3 a4
   k14 a2 p6 p7
  have k461:c 21 ≠ 0 → c 53 ≠ 2 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k447 hu a2 a3
   let p1:=fun hu=>k292 hu a3
   let p2:=fun hu=>k459 hu p0 a2 p1
   let p3:=fun hu=>k205 hu a2
   let p4:=fun hu=>k378 hu p2 p3
   let p5:=fun hu=>k208 hu a2
   let p6:=fun hu=>k405 hu p4 p5
   let p7:=fun hu=>k428 hu a2 p1
   let p8:=fun hu=>k133 hu a2
   let p9:=fun hu=>k158 hu a3
   let p10:=fun hu=>k437 hu a0 p7 p8 p9
   let p11:=fun hu=>k460 hu a1 p6 a2 p1
   let p12:=nn (fun hu=>k439 hu a0 p2 p11 p7 p3 p8 p9)
   let p13:=fun hu=>k358 p12 hu
   let p14:=nn (fun hu=>k52 p10 hu p13)
   let p15:=fun hu=>k266 p14 hu
   let p16:=nn (fun hu=>k106 hu p15 p7)
   let p17:=fun hu=>k288 hu p16
   let p18:=fun hu=>k237 hu p12
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k230 p19 hu
   let p21:=fun hu=>k47 hu p12
   let p22:=fun hu=>k426 hu p20 p21 p18
   let p23:=fun hu=>k48 hu p12
   let p24:=fun hu=>k401 hu p22 p20 p23 a1 a2 p1
   let p25:=fun hu=>k404 hu p22 p20 p23 a1 a2 p1
   k14 p6 p24 p25
  have k462:c 41 = 0 → c 49 ≠ 1 → c 8 ≠ 0 → c 6 ≠ 2 → c 51 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=fun hu=>k359 a0 hu
   let p2:=fun hu=>k419 hu p1 a3 a5
   let p3:=fun hu=>k421 hu p2 a2 a4
   k93 p0 a1 p3
  have k463:c 41 = 2 → c 21 = 0 → c 8 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k444 a1 hu a0 a2)
   let p1:=fun hu=>k223 a0 hu
   let p2:=nn (fun hu=>k102 a3 hu p1)
   k138 p0 p2
  have k464:c 41 = 1 → c 8 ≠ 0 → c 52 ≠ 0 → c 6 ≠ 2 → c 51 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k410 a0 a2 hu a3 a5)
   let p1:=fun hu=>k195 a0 hu
   k427 p0 p1 a1 a4
  have k465:c 53 ≠ 2 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k447 hu a1 a2
   let p1:=fun hu=>k292 hu a2
   let p2:=fun hu=>k459 hu p0 a1 p1
   let p3:=fun hu=>k205 hu a1
   let p4:=fun hu=>k378 hu p2 p3
   let p5:=fun hu=>k208 hu a1
   let p6:=fun hu=>k405 hu p4 p5
   let p7:=fun hu=>k218 hu a1
   let p8:=fun hu=>k464 hu p6 p0 p7 p5 p1
   let p9:=nn (fun hu=>k461 hu a0 a1 a2)
   let p10:=fun hu=>k463 hu p9 p6 p0
   let p11:=nn (fun hu=>k73 hu p8 p10)
   let p12:=fun hu=>k359 p11 hu
   let p13:=fun hu=>k419 hu p12 p7 p1
   let p14:=fun hu=>k421 hu p13 p6 p5
   let p15:=nn (fun hu=>k420 p14 hu p11 p6)
   let p16:=nn (fun hu=>k398 p15 hu a0)
   let p17:=fun hu=>k372 hu
   let p18:=nn (fun hu=>k462 p11 hu p6 p7 p5 p1)
   let p19:=fun hu=>k119 hu p18
   let p20:=nn (fun hu=>k14 p6 p19 hu)
   let p21:=fun hu=>k279 p20 hu
   let p22:=nn (fun hu=>k62 hu p17 p21)
   k145 p16 p22
  have k466:c 33 = 1 → c 21 ≠ 0 → c 43 ≠ 0 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a0
   let p1:=fun hu=>k239 a0 hu
   let p2:=nn (fun hu=>k439 hu a1 a2 p1 a3 a4 a5 a6)
   let p3:=fun hu=>k237 hu p2
   let p4:=nn (fun hu=>k5 hu p0 p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=fun hu=>k437 hu a1 a3 a5 a6
   let p7:=fun hu=>k358 p2 hu
   let p8:=nn (fun hu=>k52 p6 hu p7)
   let p9:=fun hu=>k266 p8 hu
   k106 p5 p9 a3
  have k467:c 2 = 0 → c 21 ≠ 0 → c 43 ≠ 0 → c 54 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=fun hu=>k437 hu a1 a3 a5 a6
   let p2:=fun hu=>k288 a0 hu
   let p3:=nn (fun hu=>k106 p2 hu a3)
   let p4:=fun hu=>k266 hu p3
   let p5:=nn (fun hu=>k52 p1 p4 hu)
   let p6:=fun hu=>k358 hu p5
   let p7:=nn (fun hu=>k45 p0 hu p6)
   let p8:=nn (fun hu=>k439 p6 a1 a2 hu a3 a4 a5 a6)
   k233 p7 p8
  have k468:c 2 = 1 → c 52 = 1 → c 15 ≠ 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 55 = 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k236 a0 hu
   let p2:=fun hu=>k230 a0 hu
   let p3:=fun hu=>k141 a0 hu
   let p4:=fun hu=>k315 hu a3
   let p5:=nn (fun hu=>k22 hu p3 p4)
   let p6:=fun hu=>k126 p5 hu
   let p7:=nn (fun hu=>k386 a1 p1 p2 p6 a3 hu a6)
   let p8:=fun hu=>k358 hu p7
   let p9:=fun hu=>k289 a0 hu
   let p10:=nn (fun hu=>k106 hu p9 a5)
   let p11:=fun hu=>k213 hu p10
   let p12:=fun hu=>k205 hu a6
   let p13:=fun hu=>k133 hu a6
   let p14:=nn (fun hu=>k439 p8 p11 a4 hu a5 p12 p13 a7)
   let p15:=fun hu=>k162 hu p14
   let p16:=nn (fun hu=>k13 p0 p15 hu)
   let p17:=nn (fun hu=>k30 p6 a2 hu)
   let p18:=fun hu=>k277 p17 hu
   let p19:=nn (fun hu=>k58 hu p2 p18)
   let p20:=fun hu=>k256 p19 hu
   let p21:=fun hu=>k225 hu a1
   let p22:=nn (fun hu=>k81 p20 p21 hu)
   k255 p16 p22
  have k469:c 52 = 1 → c 15 ≠ 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 55 = 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k125 hu a2
   let p3:=nn (fun hu=>k85 hu p1 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k205 hu a5
   let p6:=fun hu=>k133 hu a5
   let p7:=fun hu=>k467 hu p4 a3 a4 p5 p6 a6
   let p8:=fun hu=>k468 hu a0 a1 a2 a3 a4 a5 a6
   let p9:=nn (fun hu=>k5 p7 p8 hu)
   let p10:=fun hu=>k237 p9 hu
   let p11:=nn (fun hu=>k439 p10 p4 a3 hu a4 p5 p6 a6)
   let p12:=fun hu=>k162 hu p11
   let p13:=nn (fun hu=>k13 p0 p12 hu)
   let p14:=fun hu=>k466 hu p4 a3 a4 p5 p6 a6
   let p15:=fun hu=>k231 p9 hu
   let p16:=nn (fun hu=>k58 hu p14 p15)
   let p17:=fun hu=>k256 p16 hu
   let p18:=fun hu=>k225 hu a0
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   k255 p13 p19
  have k470:c 15 = 0 → c 2 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a3)
   let p2:=fun hu=>k141 hu p1
   let p3:=fun hu=>k275 a0 hu
   let p4:=nn (fun hu=>k58 p3 a2 hu)
   let p5:=fun hu=>k231 hu p4
   k5 a1 p2 p5
  have k471:c 52 = 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 55 = 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 hu a0
   k469 a0 p0 a1 a2 a3 a4 a5
  have k472:c 55 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k362 hu
   let p1:=nn (fun hu=>k465 hu a0 a1)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k85 hu p0 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k447 hu a0 a1
   let p6:=fun hu=>k292 hu a1
   let p7:=fun hu=>k459 hu p5 a0 p6
   let p8:=fun hu=>k428 hu a0 p6
   let p9:=fun hu=>k205 hu a0
   let p10:=fun hu=>k133 hu a0
   let p11:=fun hu=>k158 hu a1
   let p12:=fun hu=>k467 hu p4 p7 p8 p9 p10 p11
   let p13:=fun hu=>k466 hu p4 p7 p8 p9 p10 p11
   let p14:=fun hu=>k315 hu p1
   let p15:=fun hu=>k470 hu p12 p13 p14
   let p16:=fun hu=>k471 hu p1 p7 p8 a0 p11
   let p17:=nn (fun hu=>k102 p5 p16 hu)
   let p18:=fun hu=>k139 hu p17
   let p19:=nn (fun hu=>k30 p15 hu p18)
   let p20:=fun hu=>k378 hu p7 p9
   let p21:=fun hu=>k208 hu a0
   let p22:=fun hu=>k405 hu p20 p21
   let p23:=fun hu=>k218 hu a0
   let p24:=fun hu=>k464 hu p22 p5 p23 p21 p6
   let p25:=fun hu=>k223 hu p17
   let p26:=nn (fun hu=>k73 hu p24 p25)
   let p27:=fun hu=>k368 hu
   let p28:=fun hu=>k284 hu p1
   let p29:=nn (fun hu=>k34 hu p27 p28)
   let p30:=fun hu=>k271 p29 hu
   let p31:=fun hu=>k382 hu p24 p1
   let p32:=nn (fun hu=>k403 p26 hu p30 p31)
   k160 p19 p32
  have k473:c 51 ≠ 2 → c 8 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 1 → c 28 ≠ 2 → c 41 = 1 → c 52 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k292 hu a7
   let p1:=nn (fun hu=>k464 a5 a1 a6 hu a0 p0)
   let p2:=fun hu=>k301 p1 hu
   let p3:=nn (fun hu=>k35 hu a3 p2)
   let p4:=fun hu=>k190 p3 hu
   let p5:=nn (fun hu=>k95 p4 hu a2)
   let p6:=fun hu=>k195 a5 hu
   let p7:=fun hu=>k427 hu p6 a1 a0
   let p8:=nn (fun hu=>k49 p7 hu a4)
   let p9:=fun hu=>k317 p8 hu
   let p10:=nn (fun hu=>k98 hu p9 a0)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k472 hu a7
   let p13:=nn (fun hu=>k110 p11 hu p12)
   k132 p5 p13
  have k474:c 55 = 1 → c 50 ≠ 2 → c 17 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k95 hu p0 a1)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k217 hu a0
   let p4:=nn (fun hu=>k10 a3 p3 hu)
   let p5:=fun hu=>k301 p4 hu
   k35 p2 a2 p5
  have k475:c 14 ≠ 2 → c 14 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 1 → c 28 ≠ 2 → c 41 = 1 → c 52 ≠ 0 → c 43 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k378 hu a7 a0
   let p1:=nn (fun hu=>k27 a1 hu a0)
   let p2:=fun hu=>k210 hu p1
   let p3:=nn (fun hu=>k19 p0 p2 hu)
   let p4:=fun hu=>k185 p3 hu
   let p5:=fun hu=>k405 hu p0 p4
   k473 p4 p5 a2 a3 a4 a5 a6 a8
  have k476:c 37 = 2 → c 44 ≠ 2 → c 15 = 1 → c 26 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k348 hu a0
   let p1:=fun hu=>k170 hu a0
   k452 a2 a1 a3 p0 p1 a4
  have k477:c 50 ≠ 2 → c 14 ≠ 2 → c 17 ≠ 1 → c 28 ≠ 2 → c 6 ≠ 0 → c 41 = 1 → c 52 ≠ 0 → c 43 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k475 a1 hu a0 a2 a3 a5 a6 a7 a8)
   let p1:=fun hu=>k474 hu a0 a2 a4
   let p2:=fun hu=>k472 hu a8
   let p3:=nn (fun hu=>k110 hu p1 p2)
   k203 p0 p3
  have k478:c 37 = 1 → c 17 ≠ 1 → c 28 ≠ 2 → c 6 ≠ 0 → c 41 = 1 → c 52 ≠ 0 → c 43 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k195 a4 hu
   let p1:=fun hu=>k333 a0 hu
   let p2:=nn (fun hu=>k80 a6 p1 hu)
   let p3:=fun hu=>k117 hu p2
   let p4:=fun hu=>k378 hu a6 p3
   let p5:=fun hu=>k323 a0 hu
   let p6:=nn (fun hu=>k477 hu p3 a1 a2 a3 a4 a5 a6 a7)
   let p7:=fun hu=>k173 hu p6
   let p8:=nn (fun hu=>k90 hu p5 p7)
   let p9:=fun hu=>k164 hu p8
   let p10:=nn (fun hu=>k27 p9 hu p3)
   let p11:=fun hu=>k210 hu p10
   let p12:=nn (fun hu=>k19 p4 p11 hu)
   let p13:=fun hu=>k185 p12 hu
   let p14:=fun hu=>k405 hu p4 p13
   let p15:=fun hu=>k427 hu p0 p14 p13
   let p16:=nn (fun hu=>k49 p15 hu a2)
   let p17:=fun hu=>k204 p10 hu
   let p18:=fun hu=>k472 hu a7
   let p19:=nn (fun hu=>k110 hu p17 p18)
   let p20:=fun hu=>k206 hu p19
   let p21:=nn (fun hu=>k98 p20 hu p13)
   k317 p16 p21
  have k479:c 27 = 1 → c 46 ≠ 2 → c 2 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k86 hu p0 a1)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k5 a2 p3 hu)
   let p5:=fun hu=>k231 p4 hu
   k58 p2 a3 p5
  have k480:c 52 ≠ 0 → c 41 ≠ 0 → c 2 ≠ 0 → c 15 = 1 → c 26 ≠ 0 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k292 hu a7
   let p1:=fun hu=>k379 hu p0
   let p2:=fun hu=>k138 a3 hu
   let p3:=nn (fun hu=>k102 a0 p2 hu)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k88 hu p1 p4)
   let p6:=fun hu=>k223 hu p3
   let p7:=nn (fun hu=>k73 a1 hu p6)
   let p8:=fun hu=>k360 p7 hu
   let p9:=nn (fun hu=>k400 p5 hu p8 p0)
   let p10:=fun hu=>k304 p9 hu
   let p11:=fun hu=>k158 hu a7
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k260 hu p12
   let p14:=fun hu=>k341 hu p5
   let p15:=nn (fun hu=>k77 p14 p8 hu)
   let p16:=fun hu=>k355 hu p15
   let p17:=fun hu=>k187 hu p9
   let p18:=fun hu=>k478 hu p13 p16 p17 p7 a0 a5 a7
   let p19:=fun hu=>k226 hu p3
   let p20:=fun hu=>k476 hu p19 a3 a4 a6
   let p21:=nn (fun hu=>k67 hu p18 p20)
   let p22:=fun hu=>k322 p21 hu
   let p23:=fun hu=>k168 hu p21
   let p24:=fun hu=>k276 a3 hu
   let p25:=fun hu=>k377 hu p19 p24
   let p26:=fun hu=>k479 hu p25 a2 p24
   let p27:=nn (fun hu=>k45 p23 p26 hu)
   let p28:=fun hu=>k237 hu p27
   let p29:=nn (fun hu=>k5 a2 hu p28)
   let p30:=fun hu=>k289 p29 hu
   let p31:=nn (fun hu=>k106 hu p30 a6)
   let p32:=fun hu=>k265 hu p31
   let p33:=fun hu=>k358 p27 hu
   let p34:=nn (fun hu=>k52 p32 hu p33)
   let p35:=fun hu=>k320 p34 hu
   let p36:=nn (fun hu=>k90 p22 p35 hu)
   let p37:=fun hu=>k173 p36 hu
   let p38:=fun hu=>k166 hu p36
   k477 p37 p38 p13 p16 p17 p7 a0 a5 a7
  have k481:c 50 = 0 → c 50 ≠ 2 → c 48 ≠ 2 → c 29 ≠ 0 → c 26 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k171 hu a0
   let p1:=nn (fun hu=>k90 p0 hu a2)
   let p2:=fun hu=>k320 hu p1
   let p3:=nn (fun hu=>k52 a3 p2 hu)
   let p4:=fun hu=>k325 hu a0
   let p5:=fun hu=>k435 hu p4 a1 a5
   let p6:=nn (fun hu=>k43 a4 hu p5)
   let p7:=fun hu=>k122 p6 hu
   let p8:=nn (fun hu=>k71 p4 p7 hu)
   k136 p3 p8
  have k482:c 41 = 1 → c 9 ≠ 1 → c 6 ≠ 0 → c 51 ≠ 0 → c 10 ≠ 2 → c 52 = 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k103 a5 hu
   let p1:=fun hu=>k360 a0 hu
   let p2:=fun hu=>k149 hu a5
   let p3:=nn (fun hu=>k88 p2 a6 hu)
   let p4:=fun hu=>k343 hu p3
   let p5:=nn (fun hu=>k77 hu p1 p4)
   let p6:=fun hu=>k309 hu p5
   let p7:=nn (fun hu=>k15 p6 a1 hu)
   let p8:=fun hu=>k189 hu p7
   let p9:=nn (fun hu=>k10 a2 hu p8)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k388 a0 p0 hu p10 a6)
   let p12:=fun hu=>k118 hu p11
   let p13:=fun hu=>k353 hu p5
   let p14:=nn (fun hu=>k49 p13 p10 hu)
   let p15:=fun hu=>k318 p14 hu
   let p16:=fun hu=>k442 hu p12 p15
   let p17:=nn (fun hu=>k19 p16 hu a4)
   let p18:=nn (fun hu=>k98 a3 hu p15)
   k184 p17 p18
  have k483:c 51 ≠ 2 → c 8 ≠ 0 → c 51 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k442 hu a1 a0
   let p1:=nn (fun hu=>k98 a2 hu a0)
   let p2:=fun hu=>k184 hu p1
   k19 p0 p2 a3
  have k484:c 9 ≠ 1 → c 6 ≠ 0 → c 51 ≠ 0 → c 10 ≠ 2 → c 52 = 0 → c 53 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k482 hu a0 a1 a2 a3 a4 a6
   let p1:=fun hu=>k381 hu p0 a5
   let p2:=nn (fun hu=>k483 hu p1 a2 a3)
   let p3:=fun hu=>k339 hu p2
   let p4:=nn (fun hu=>k14 p1 hu p3)
   let p5:=fun hu=>k119 p4 hu
   let p6:=fun hu=>k221 hu a4
   let p7:=nn (fun hu=>k73 p6 p0 hu)
   let p8:=fun hu=>k196 p7 hu
   let p9:=nn (fun hu=>k93 hu p5 p8)
   let p10:=fun hu=>k200 hu p9
   let p11:=fun hu=>k318 hu p2
   let p12:=nn (fun hu=>k49 p10 hu p11)
   let p13:=fun hu=>k354 p12 hu
   let p14:=fun hu=>k149 hu a4
   let p15:=nn (fun hu=>k88 p14 a6 hu)
   let p16:=fun hu=>k343 hu p15
   let p17:=nn (fun hu=>k77 hu p13 p16)
   let p18:=fun hu=>k309 hu p17
   let p19:=fun hu=>k153 hu p12
   let p20:=nn (fun hu=>k10 a1 p19 hu)
   let p21:=fun hu=>k189 p20 hu
   k15 p18 a0 p21
  have k485:c 50 ≠ 2 → c 27 = 0 → c 15 = 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k160 a2 hu
   let p1:=fun hu=>k243 hu a3
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k235 hu a1
   let p5:=fun hu=>k362 hu
   let p6:=fun hu=>k125 hu a3
   let p7:=nn (fun hu=>k85 hu p5 p6)
   let p8:=fun hu=>k273 hu p7
   let p9:=fun hu=>k438 hu p8 a5
   let p10:=nn (fun hu=>k480 hu p3 p4 a2 p9 a4 a5 a6)
   let p11:=fun hu=>k292 hu a6
   let p12:=fun hu=>k379 hu p11
   let p13:=nn (fun hu=>k396 p10 hu p12)
   let p14:=fun hu=>k158 hu a6
   let p15:=nn (fun hu=>k443 a2 a4 p13 a5 hu a0 p14)
   let p16:=fun hu=>k166 p15 hu
   let p17:=fun hu=>k356 a1 hu
   let p18:=fun hu=>k481 hu a0 p16 p17 p9 p14
   let p19:=nn (fun hu=>k95 p18 hu a0)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k472 hu a6
   let p22:=nn (fun hu=>k110 hu p20 p21)
   let p23:=fun hu=>k216 hu p22
   let p24:=fun hu=>k206 hu p22
   let p25:=fun hu=>k211 hu p15
   let p26:=nn (fun hu=>k484 hu p23 p24 p25 p10 a3 p12)
   let p27:=fun hu=>k305 p26 hu
   let p28:=nn (fun hu=>k63 hu p27 p14)
   let p29:=fun hu=>k259 hu p28
   let p30:=fun hu=>k191 hu p19
   let p31:=fun hu=>k188 hu p26
   let p32:=nn (fun hu=>k10 p23 p31 hu)
   let p33:=fun hu=>k301 p32 hu
   k35 p29 p30 p33
  have k486:c 0 = 0 → c 40 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a1)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k263 a0 hu
   let p4:=fun hu=>k370 hu
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k156 p5 hu
   k43 a2 p2 p6
  have k487:c 35 = 1 → c 10 ≠ 2 → c 17 ≠ 2 → c 52 = 0 → c 53 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k260 hu a0
   let p2:=nn (fun hu=>k35 hu p1 a2)
   let p3:=fun hu=>k299 hu p2
   let p4:=fun hu=>k292 hu a5
   let p5:=fun hu=>k379 hu p4
   let p6:=nn (fun hu=>k484 p0 p3 hu a1 a3 a4 p5)
   let p7:=fun hu=>k206 p6 hu
   let p8:=fun hu=>k447 a3 hu a5
   let p9:=nn (fun hu=>k110 p7 hu p8)
   let p10:=fun hu=>k217 hu p9
   let p11:=nn (fun hu=>k10 p3 p10 hu)
   let p12:=fun hu=>k189 p11 hu
   let p13:=nn (fun hu=>k15 hu p0 p12)
   let p14:=fun hu=>k309 p13 hu
   let p15:=fun hu=>k316 hu p6
   let p16:=fun hu=>k154 p11 hu
   let p17:=nn (fun hu=>k49 p15 hu p16)
   let p18:=fun hu=>k354 p17 hu
   let p19:=fun hu=>k149 hu a3
   let p20:=nn (fun hu=>k88 p19 p5 hu)
   let p21:=fun hu=>k343 hu p20
   k77 p14 p18 p21
  have k488:c 35 = 0 → c 0 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a2)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k179 hu a0
   let p4:=fun hu=>k369 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k144 hu p5
   k2 a1 p2 p6
  have k489:c 27 = 0 → c 15 = 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k485 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k327 hu p0
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k125 hu a2
   let p4:=nn (fun hu=>k85 hu p2 p3)
   let p5:=fun hu=>k273 hu p4
   let p6:=fun hu=>k438 hu p5 a4
   let p7:=fun hu=>k486 hu p1 p6
   let p8:=fun hu=>k192 hu p0
   let p9:=fun hu=>k488 hu p7 p8
   let p10:=fun hu=>k158 hu a5
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=fun hu=>k305 hu p11
   let p13:=fun hu=>k260 hu p11
   let p14:=nn (fun hu=>k35 hu p13 p8)
   let p15:=fun hu=>k299 hu p14
   let p16:=fun hu=>k373 hu
   let p17:=fun hu=>k160 a1 hu
   let p18:=fun hu=>k243 hu a2
   let p19:=nn (fun hu=>k54 hu p17 p18)
   let p20:=fun hu=>k268 p19 hu
   let p21:=fun hu=>k235 hu a0
   let p22:=nn (fun hu=>k480 hu p20 p21 a1 p6 a3 a4 a5)
   let p23:=fun hu=>k292 hu a5
   let p24:=fun hu=>k379 hu p23
   let p25:=nn (fun hu=>k396 p22 hu p24)
   let p26:=fun hu=>k255 hu p25
   let p27:=nn (fun hu=>k13 p16 hu p26)
   let p28:=fun hu=>k162 p27 hu
   let p29:=nn (fun hu=>k487 p11 hu p8 p22 a2 a5)
   let p30:=fun hu=>k211 p29 hu
   let p31:=nn (fun hu=>k432 a0 hu a3 p28 p30)
   let p32:=fun hu=>k165 hu p31
   let p33:=nn (fun hu=>k27 hu p32 p30)
   let p34:=fun hu=>k203 p33 hu
   let p35:=fun hu=>k472 hu a5
   let p36:=nn (fun hu=>k110 p34 hu p35)
   let p37:=fun hu=>k217 hu p36
   let p38:=nn (fun hu=>k10 p15 p37 hu)
   let p39:=fun hu=>k189 p38 hu
   let p40:=nn (fun hu=>k15 hu p12 p39)
   let p41:=fun hu=>k309 p40 hu
   let p42:=fun hu=>k207 hu p36
   let p43:=fun hu=>k185 p29 hu
   let p44:=nn (fun hu=>k98 hu p42 p43)
   let p45:=fun hu=>k316 hu p44
   let p46:=fun hu=>k154 p38 hu
   let p47:=nn (fun hu=>k49 p45 hu p46)
   let p48:=fun hu=>k354 p47 hu
   let p49:=fun hu=>k149 hu p22
   let p50:=nn (fun hu=>k88 p49 p24 hu)
   let p51:=fun hu=>k343 hu p50
   k77 p41 p48 p51
  have k490:c 55 = 1 → c 6 ≠ 0 → c 51 ≠ 2 → c 9 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k10 a1 p0 hu)
   let p2:=fun hu=>k189 p1 hu
   let p3:=nn (fun hu=>k15 hu a3 p2)
   let p4:=fun hu=>k309 p3 hu
   let p5:=fun hu=>k207 hu a0
   let p6:=nn (fun hu=>k98 hu p5 a2)
   let p7:=fun hu=>k316 hu p6
   let p8:=fun hu=>k154 p1 hu
   let p9:=nn (fun hu=>k49 p7 hu p8)
   let p10:=fun hu=>k354 p9 hu
   k77 p4 p10 a4
  have k491:c 50 = 2 → c 27 = 1 → c 52 = 0 → c 26 ≠ 0 → c 53 = 2 → c 43 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k486 hu p0 a3
   let p2:=fun hu=>k192 hu a0
   let p3:=fun hu=>k488 hu p1 p2
   let p4:=fun hu=>k158 hu a6
   let p5:=nn (fun hu=>k63 p3 hu p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=nn (fun hu=>k35 hu p6 p2)
   let p8:=fun hu=>k299 hu p7
   let p9:=nn (fun hu=>k487 p5 hu p2 a2 a4 a6)
   let p10:=fun hu=>k185 p9 hu
   let p11:=fun hu=>k305 hu p5
   let p12:=fun hu=>k149 hu a2
   let p13:=fun hu=>k292 hu a6
   let p14:=fun hu=>k379 hu p13
   let p15:=nn (fun hu=>k88 p12 p14 hu)
   let p16:=fun hu=>k343 hu p15
   let p17:=fun hu=>k490 hu p8 p10 p11 p16
   let p18:=fun hu=>k133 a0 hu
   let p19:=nn (fun hu=>k110 hu p17 p18)
   let p20:=fun hu=>k203 hu p19
   let p21:=fun hu=>k211 p9 hu
   let p22:=nn (fun hu=>k27 p20 hu p21)
   let p23:=fun hu=>k165 p22 hu
   let p24:=nn (fun hu=>k431 a1 hu p23 a5 p21)
   let p25:=fun hu=>k173 hu a0
   let p26:=nn (fun hu=>k90 hu p23 p25)
   k319 p24 p26
  have k492:c 15 = 1 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k489 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k160 a0 hu
   let p2:=fun hu=>k243 hu a1
   let p3:=nn (fun hu=>k54 hu p1 p2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=fun hu=>k127 hu a0
   let p6:=fun hu=>k315 hu a1
   let p7:=nn (fun hu=>k22 hu p5 p6)
   let p8:=fun hu=>k140 hu p7
   let p9:=fun hu=>k362 hu
   let p10:=fun hu=>k125 hu a1
   let p11:=nn (fun hu=>k85 hu p9 p10)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k438 hu p12 a3
   let p14:=nn (fun hu=>k480 hu p4 p8 a0 p13 a2 a3 a4)
   let p15:=fun hu=>k292 hu a4
   let p16:=fun hu=>k379 hu p15
   let p17:=nn (fun hu=>k396 p14 hu p16)
   let p18:=fun hu=>k276 a0 hu
   let p19:=nn (fun hu=>k426 p17 p18 p0 hu)
   let p20:=fun hu=>k237 p19 hu
   let p21:=nn (fun hu=>k45 p0 hu p20)
   let p22:=fun hu=>k491 hu p21 p14 p13 a1 a2 a4
   let p23:=fun hu=>k373 hu
   let p24:=fun hu=>k255 hu p17
   let p25:=nn (fun hu=>k13 p23 hu p24)
   let p26:=fun hu=>k162 p25 hu
   let p27:=fun hu=>k158 hu a4
   let p28:=nn (fun hu=>k439 p20 p12 a2 p26 a3 hu p22 p27)
   let p29:=fun hu=>k166 p28 hu
   let p30:=fun hu=>k437 hu p12 a3 p22 p27
   let p31:=fun hu=>k481 hu p22 p29 p30 p13 p27
   let p32:=nn (fun hu=>k95 p31 hu p22)
   let p33:=fun hu=>k132 p32 hu
   let p34:=fun hu=>k472 hu a4
   let p35:=nn (fun hu=>k110 hu p33 p34)
   let p36:=fun hu=>k216 hu p35
   let p37:=fun hu=>k206 hu p35
   let p38:=fun hu=>k211 hu p28
   let p39:=nn (fun hu=>k484 hu p36 p37 p38 p14 a1 p16)
   let p40:=fun hu=>k305 p39 hu
   let p41:=nn (fun hu=>k63 hu p40 p27)
   let p42:=fun hu=>k357 p21 hu
   let p43:=nn (fun hu=>k52 p30 p42 hu)
   let p44:=fun hu=>k136 p43 hu
   let p45:=fun hu=>k486 hu p44 p13
   let p46:=fun hu=>k188 hu p39
   let p47:=nn (fun hu=>k10 p36 p46 hu)
   let p48:=fun hu=>k301 p47 hu
   k488 p41 p45 p48
  have k493:c 17 ≠ 2 → c 50 ≠ 0 → c 35 = 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k488 a2 hu a0)
   let p1:=nn (fun hu=>k486 p0 hu a3)
   let p2:=fun hu=>k259 hu a2
   let p3:=nn (fun hu=>k35 p2 hu a0)
   let p4:=fun hu=>k191 p3 hu
   let p5:=nn (fun hu=>k95 a1 p4 hu)
   k327 p1 p5
  have k494:c 41 ≠ 1 → c 10 ≠ 2 → c 28 ≠ 1 → c 51 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu a0 a4
   let p1:=nn (fun hu=>k483 hu p0 a3 a1)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k49 hu a2 p2)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k339 hu p1
   let p6:=nn (fun hu=>k14 p0 hu p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k382 hu a0 a4
   k93 p4 p7 p8
  have k495:c 10 ≠ 2 → c 42 ≠ 2 → c 6 ≠ 2 → c 6 ≠ 0 → c 51 ≠ 0 → c 53 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k10 a3 hu a2)
   let p1:=fun hu=>k153 p0 hu
   let p2:=nn (fun hu=>k494 hu a0 p1 a4 a5)
   let p3:=fun hu=>k188 p0 hu
   let p4:=fun hu=>k379 hu a6
   let p5:=fun hu=>k484 p3 a3 a4 a0 hu a5 p4
   let p6:=nn (fun hu=>k410 p2 p5 hu a2 a6)
   let p7:=fun hu=>k360 p2 hu
   let p8:=nn (fun hu=>k77 hu p7 a1)
   k353 p6 p8
  have k496:c 46 ≠ 1 → c 46 ≠ 0 → c 14 ≠ 2 → c 50 ≠ 2 → c 21 ≠ 0 → c 43 ≠ 0 → c 54 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k86 a1 a0 hu)
   let p1:=fun hu=>k234 hu p0
   k439 p1 a4 a5 a0 a6 a2 a3 a7
  have k497:c 55 = 0 → c 35 = 0 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k125 hu a2
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k304 hu a1
   let p5:=fun hu=>k216 hu a0
   let p6:=fun hu=>k131 hu a0
   let p7:=fun hu=>k438 hu p3 a4
   let p8:=nn (fun hu=>k493 hu p6 a1 p7)
   let p9:=fun hu=>k301 hu p8
   let p10:=nn (fun hu=>k10 p5 hu p9)
   let p11:=fun hu=>k188 p10 hu
   let p12:=nn (fun hu=>k15 p4 p11 hu)
   let p13:=fun hu=>k311 p12 hu
   let p14:=fun hu=>k206 hu a0
   let p15:=fun hu=>k292 hu a5
   let p16:=nn (fun hu=>k495 hu p13 p9 p5 p14 a2 p15)
   let p17:=fun hu=>k211 p16 hu
   let p18:=fun hu=>k192 p8 hu
   let p19:=fun hu=>k65 a1 hu
   let p20:=fun hu=>k466 hu p3 a3 a4 p17 p18 p19
   let p21:=fun hu=>k467 hu p3 a3 a4 p17 p18 p19
   let p22:=fun hu=>k315 hu a2
   let p23:=fun hu=>k470 hu p21 p20 p22
   let p24:=fun hu=>k492 hu a2 a3 a4 a5
   let p25:=nn (fun hu=>k30 p23 p24 hu)
   let p26:=fun hu=>k277 p25 hu
   let p27:=nn (fun hu=>k58 hu p20 p26)
   let p28:=fun hu=>k256 p27 hu
   let p29:=fun hu=>k373 hu
   let p30:=fun hu=>k238 p27 hu
   let p31:=nn (fun hu=>k496 hu p30 p17 p18 p3 a3 a4 p19)
   let p32:=fun hu=>k162 hu p31
   let p33:=nn (fun hu=>k13 p29 p32 hu)
   let p34:=fun hu=>k255 p33 hu
   let p35:=nn (fun hu=>k81 p28 hu p34)
   let p36:=fun hu=>k379 hu p15
   let p37:=fun hu=>k396 hu p34 p36
   let p38:=fun hu=>k139 p25 hu
   let p39:=nn (fun hu=>k102 p37 hu p38)
   k225 p35 p39
  have k498:c 50 ≠ 2 → c 14 ≠ 2 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k125 hu a2
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k158 hu a5
   let p5:=fun hu=>k466 hu p3 a3 a4 a1 a0 p4
   let p6:=fun hu=>k467 hu p3 a3 a4 a1 a0 p4
   let p7:=fun hu=>k315 hu a2
   let p8:=fun hu=>k470 hu p6 p5 p7
   let p9:=fun hu=>k492 hu a2 a3 a4 a5
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   let p11:=fun hu=>k277 p10 hu
   let p12:=nn (fun hu=>k58 hu p5 p11)
   let p13:=fun hu=>k256 p12 hu
   let p14:=fun hu=>k373 hu
   let p15:=fun hu=>k238 p12 hu
   let p16:=nn (fun hu=>k496 hu p15 a1 a0 p3 a3 a4 p4)
   let p17:=fun hu=>k162 hu p16
   let p18:=nn (fun hu=>k13 p14 p17 hu)
   let p19:=fun hu=>k255 p18 hu
   let p20:=nn (fun hu=>k81 p13 hu p19)
   let p21:=fun hu=>k292 hu a5
   let p22:=fun hu=>k379 hu p21
   let p23:=fun hu=>k396 hu p19 p22
   let p24:=fun hu=>k139 p10 hu
   let p25:=nn (fun hu=>k102 p23 hu p24)
   k225 p20 p25
  have k499:c 50 = 2 → c 35 = 0 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k486 hu p0 a2
   let p2:=fun hu=>k192 hu a0
   k488 a1 p1 p2
  have k500:c 35 = 0 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k125 hu a1
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k438 hu p3 a3
   let p5:=fun hu=>k499 hu a0 p4
   let p6:=nn (fun hu=>k498 p5 hu a1 a2 a3 a4)
   let p7:=fun hu=>k497 hu a0 a1 a2 a3 a4
   let p8:=fun hu=>k472 hu a4
   let p9:=nn (fun hu=>k110 p7 hu p8)
   let p10:=fun hu=>k132 hu p9
   let p11:=nn (fun hu=>k95 hu p10 p5)
   let p12:=fun hu=>k65 a0 hu
   let p13:=fun hu=>k437 hu p3 a3 p5 p12
   let p14:=nn (fun hu=>k481 p11 p5 hu p13 p4 p12)
   k166 p6 p14
  have k501:c 46 = 1 → c 20 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k162 hu a0
   let p4:=nn (fun hu=>k13 p2 p3 hu)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k239 hu a0
   k376 p1 p5 p6
  have k502:c 41 ≠ 1 → c 6 ≠ 0 → c 51 ≠ 0 → c 10 ≠ 2 → c 9 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k494 a0 a3 hu a2 a5)
   let p1:=fun hu=>k153 hu p0
   let p2:=nn (fun hu=>k10 a1 p1 hu)
   let p3:=fun hu=>k189 p2 hu
   let p4:=nn (fun hu=>k15 hu a4 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k354 p0 hu
   let p7:=fun hu=>k201 p0 hu
   let p8:=fun hu=>k382 hu a0 a5
   let p9:=nn (fun hu=>k93 hu p7 p8)
   let p10:=fun hu=>k194 hu p9
   let p11:=nn (fun hu=>k73 p10 a0 hu)
   let p12:=fun hu=>k361 p11 hu
   k77 p5 p6 p12
  have k503:c 50 ≠ 2 → c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k498 a0 hu a1 a2 a3 a4)
   let p1:=fun hu=>k166 p0 hu
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k125 hu a1
   let p4:=nn (fun hu=>k85 hu p2 p3)
   let p5:=fun hu=>k273 hu p4
   let p6:=fun hu=>k158 hu a4
   let p7:=fun hu=>k437 hu p5 a3 a0 p6
   let p8:=fun hu=>k438 hu p5 a3
   let p9:=fun hu=>k481 hu a0 p1 p7 p8 p6
   let p10:=nn (fun hu=>k95 p9 hu a0)
   let p11:=fun hu=>k132 p10 hu
   let p12:=fun hu=>k472 hu a4
   let p13:=nn (fun hu=>k110 hu p11 p12)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k206 hu p13
   let p16:=fun hu=>k211 hu p0
   let p17:=fun hu=>k500 hu a1 a2 a3 a4
   let p18:=nn (fun hu=>k63 p17 hu p6)
   let p19:=fun hu=>k305 hu p18
   let p20:=nn (fun hu=>k502 hu p14 p15 p16 p19 a1)
   let p21:=fun hu=>k269 hu p20
   let p22:=fun hu=>k243 hu a1
   let p23:=nn (fun hu=>k54 hu p21 p22)
   let p24:=fun hu=>k159 hu p23
   let p25:=fun hu=>k492 hu a1 a2 a3 a4
   let p26:=fun hu=>k292 hu a4
   let p27:=fun hu=>k379 hu p26
   let p28:=fun hu=>k484 p19 p14 p15 p16 hu a1 p27
   let p29:=fun hu=>k222 p20 hu
   let p30:=nn (fun hu=>k102 p28 p29 hu)
   let p31:=fun hu=>k139 hu p30
   k30 p24 p25 p31
  have k504:c 41 = 1 → c 52 ≠ 0 → c 15 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k54 hu p0 a3)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k222 a0 hu
   let p4:=nn (fun hu=>k102 a1 p3 hu)
   let p5:=fun hu=>k139 hu p4
   k30 p2 a2 p5
  have k505:c 10 ≠ 2 → c 17 ≠ 2 → c 35 = 1 → c 15 ≠ 1 → c 53 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k487 a2 a0 a1 hu a4 a5
   let p1:=fun hu=>k243 hu a4
   let p2:=fun hu=>k504 hu p0 a3 p1
   let p3:=fun hu=>k260 hu a2
   let p4:=nn (fun hu=>k35 hu p3 a1)
   let p5:=fun hu=>k299 hu p4
   let p6:=fun hu=>k305 hu a2
   let p7:=nn (fun hu=>k502 p2 p5 hu a0 p6 a4)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k472 hu a5
   let p10:=nn (fun hu=>k110 p8 hu p9)
   let p11:=fun hu=>k100 p7 hu
   let p12:=nn (fun hu=>k490 p10 p5 p11 p6 hu)
   let p13:=fun hu=>k361 hu p12
   let p14:=nn (fun hu=>k73 hu p2 p13)
   let p15:=fun hu=>k194 p14 hu
   let p16:=fun hu=>k316 hu p7
   let p17:=fun hu=>k217 hu p10
   let p18:=nn (fun hu=>k10 p5 p17 hu)
   let p19:=fun hu=>k154 p18 hu
   let p20:=nn (fun hu=>k49 p16 hu p19)
   let p21:=fun hu=>k201 p20 hu
   let p22:=fun hu=>k382 hu p2 a4
   k93 p15 p21 p22
  have k506:c 51 = 0 → c 51 ≠ 2 → c 6 ≠ 0 → c 9 ≠ 1 → c 15 ≠ 1 → c 53 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k292 hu a6
   let p1:=fun hu=>k379 hu p0
   let p2:=fun hu=>k206 a0 hu
   let p3:=fun hu=>k472 hu a6
   let p4:=nn (fun hu=>k110 p2 hu p3)
   let p5:=nn (fun hu=>k490 p4 a2 a1 a3 hu)
   let p6:=fun hu=>k343 p5 hu
   let p7:=nn (fun hu=>k88 hu p1 p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=fun hu=>k243 hu a5
   let p10:=fun hu=>k504 hu p8 a4 p9
   let p11:=fun hu=>k361 hu p5
   let p12:=nn (fun hu=>k73 hu p10 p11)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k316 hu a0
   let p15:=fun hu=>k217 hu p4
   let p16:=nn (fun hu=>k10 a2 p15 hu)
   let p17:=fun hu=>k154 p16 hu
   let p18:=nn (fun hu=>k49 p14 hu p17)
   let p19:=fun hu=>k201 p18 hu
   let p20:=fun hu=>k382 hu p10 a5
   k93 p13 p19 p20
  have k507:c 27 = 2 → c 2 ≠ 1 → c 29 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k288 p1 hu
   let p3:=fun hu=>k358 a0 hu
   let p4:=nn (fun hu=>k52 a2 hu p3)
   let p5:=fun hu=>k266 p4 hu
   k106 p2 p5 a3
  have k508:c 15 = 0 → c 29 ≠ 0 → c 48 ≠ 1 → c 14 ≠ 2 → c 12 ≠ 2 → c 43 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k431 hu a1 a2 a5 a3
   let p1:=fun hu=>k126 hu a0
   let p2:=nn (fun hu=>k22 p1 hu a4)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k507 hu p3 a1 a6
   let p5:=nn (fun hu=>k45 hu p0 p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=nn (fun hu=>k470 a0 p6 hu a4)
   let p8:=nn (fun hu=>k432 p5 a2 a5 hu a3)
   k239 p7 p8
  have k509:c 46 = 1 → c 44 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu a0
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k373 hu
   let p4:=fun hu=>k162 hu a0
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k255 p5 hu
   k81 p2 a1 p6
  have k510:c 46 ≠ 1 → c 33 ≠ 2 → c 46 ≠ 2 → c 29 ≠ 0 → c 48 ≠ 1 → c 14 ≠ 2 → c 43 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k86 hu a0 a2)
   let p1:=fun hu=>k232 hu p0
   let p2:=fun hu=>k431 hu a3 a4 a6 a5
   let p3:=nn (fun hu=>k45 p1 p2 hu)
   let p4:=fun hu=>k238 hu p0
   let p5:=nn (fun hu=>k58 p4 hu a1)
   let p6:=fun hu=>k230 hu p5
   k507 p3 p6 a3 a7
  have k511:c 53 = 2 → c 43 ≠ 0 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k503 hu a0 a1 a2 a3)
   let p1:=fun hu=>k192 hu p0
   let p2:=fun hu=>k500 hu a0 a1 a2 a3
   let p3:=fun hu=>k158 hu a3
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k492 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k505 hu p1 p4 p5 a0 a3)
   let p7:=fun hu=>k185 p6 hu
   let p8:=fun hu=>k260 hu p4
   let p9:=nn (fun hu=>k35 hu p8 p1)
   let p10:=fun hu=>k299 hu p9
   let p11:=fun hu=>k305 hu p4
   let p12:=fun hu=>k506 hu p7 p10 p11 p5 a0 a3
   let p13:=nn (fun hu=>k98 p12 hu p7)
   let p14:=fun hu=>k207 p13 hu
   let p15:=fun hu=>k472 hu a3
   let p16:=nn (fun hu=>k110 hu p14 p15)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k211 p6 hu
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=fun hu=>k173 hu p0
   let p22:=nn (fun hu=>k90 hu p20 p21)
   let p23:=fun hu=>k319 hu p22
   let p24:=fun hu=>k315 hu a0
   let p25:=fun hu=>k508 hu p23 p20 p18 p24 a1 a2
   let p26:=nn (fun hu=>k30 p25 p5 hu)
   let p27:=fun hu=>k277 p26 hu
   let p28:=fun hu=>k322 hu p22
   let p29:=nn (fun hu=>k385 a1 p20 p28 hu p18)
   let p30:=fun hu=>k252 p29 hu
   let p31:=nn (fun hu=>k510 hu p27 p30 p23 p20 p18 a1 a2)
   let p32:=nn (fun hu=>k509 p31 hu p27)
   let p33:=fun hu=>k84 p32 hu
   let p34:=fun hu=>k292 hu a3
   let p35:=fun hu=>k379 hu p34
   let p36:=fun hu=>k396 hu p33 p35
   let p37:=fun hu=>k225 p32 hu
   let p38:=fun hu=>k139 p26 hu
   k102 p36 p37 p38
  have k512:c 44 = 1 → c 52 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k84 a0 hu
   let p1:=fun hu=>k396 hu p0 a2
   let p2:=fun hu=>k225 a0 hu
   k102 p1 p2 a1
  have k513:c 29 ≠ 0 → c 48 ≠ 1 → c 46 ≠ 1 → c 33 ≠ 2 → c 14 ≠ 2 → c 43 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k432 hu a1 a5 a2 a4
   let p1:=fun hu=>k431 hu a0 a1 a5 a4
   let p2:=nn (fun hu=>k45 p0 p1 hu)
   let p3:=nn (fun hu=>k510 a2 a3 hu a0 a1 a4 a5 a6)
   k234 p2 p3
  have k514:c 21 ≠ 0 → c 35 = 0 → c 35 ≠ 2 → c 29 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k437 a3 a0 a4 hu a2)
   let p1:=fun hu=>k438 hu a0 a4
   k499 p0 a1 p1
  have k515:c 41 = 2 → c 21 = 0 → c 51 ≠ 1 → c 28 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k444 a1 a4 a0 hu)
   let p1:=fun hu=>k118 p0 hu
   let p2:=fun hu=>k196 a0 hu
   let p3:=nn (fun hu=>k93 p1 hu p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k337 p0 hu
   let p6:=nn (fun hu=>k98 p5 a2 hu)
   let p7:=fun hu=>k318 hu p6
   k49 a3 p4 p7
  have k516:c 44 ≠ 2 → c 44 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k81 a1 hu a0)
   let p1:=fun hu=>k257 hu p0
   let p2:=nn (fun hu=>k58 hu p1 a4)
   let p3:=fun hu=>k229 hu p2
   let p4:=nn (fun hu=>k5 p3 a2 hu)
   let p5:=fun hu=>k377 hu a0 p1
   let p6:=fun hu=>k479 hu p5 p3 p1
   let p7:=nn (fun hu=>k45 a3 p6 hu)
   k237 p4 p7
  have k517:c 51 = 2 → c 53 = 2 → c 35 = 2 → c 47 ≠ 1 → c 52 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k158 a2 hu
   let p2:=nn (fun hu=>k114 hu p0 p1)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k149 hu a4
   let p5:=nn (fun hu=>k88 p4 a3 hu)
   let p6:=fun hu=>k199 hu p5
   let p7:=nn (fun hu=>k70 p3 hu p6)
   let p8:=fun hu=>k244 hu p7
   let p9:=fun hu=>k100 hu a0
   let p10:=fun hu=>k185 hu a0
   let p11:=nn (fun hu=>k484 p8 hu p9 p10 a4 a1 a3)
   let p12:=fun hu=>k306 hu a2
   let p13:=nn (fun hu=>k15 hu p8 p12)
   k187 p11 p13
  have k518:c 50 = 2 → c 14 ≠ 2 → c 55 ≠ 1 → c 48 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k110 hu a2 p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k173 hu a0
   let p4:=nn (fun hu=>k90 a3 hu p3)
   let p5:=fun hu=>k165 hu p4
   k27 p2 p5 a1
  have k519:c 50 = 0 → c 55 ≠ 1 → c 6 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a3)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k131 a0 hu
   let p4:=nn (fun hu=>k110 p3 a1 hu)
   let p5:=fun hu=>k218 hu p4
   k10 a2 p2 p5
  have k520:c 29 = 0 → c 48 ≠ 1 → c 14 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 hu a0
   let p1:=fun hu=>k319 a0 hu
   let p2:=nn (fun hu=>k90 p1 a1 hu)
   let p3:=fun hu=>k166 hu p2
   let p4:=nn (fun hu=>k27 a2 hu p3)
   let p5:=fun hu=>k210 hu p4
   let p6:=nn (fun hu=>k19 hu p5 a3)
   let p7:=nn (fun hu=>k378 p6 hu p3)
   let p8:=fun hu=>k393 hu p7
   let p9:=nn (fun hu=>k45 p0 hu p8)
   let p10:=fun hu=>k332 hu p7
   let p11:=fun hu=>k53 a0 hu
   k392 p9 a1 p10 p11
  have k521:c 28 = 1 → c 42 ≠ 2 → c 9 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k309 hu p1
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k10 a3 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k15 p2 a2 p5
  have k522:c 6 = 1 → c 17 ≠ 0 → c 50 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k110 hu p0 a3)
   let p2:=fun hu=>k131 hu p1
   let p3:=fun hu=>k300 a0 hu
   let p4:=nn (fun hu=>k35 a1 p3 hu)
   let p5:=fun hu=>k192 p4 hu
   k95 p2 a2 p5
  have k523:c 54 ≠ 2 → c 21 = 0 → c 29 ≠ 0 → c 55 ≠ 2 → c 9 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k453 a1 hu a0)
   let p1:=fun hu=>k121 p0 hu
   let p2:=fun hu=>k213 a1 hu
   let p3:=nn (fun hu=>k106 p2 hu a0)
   let p4:=fun hu=>k266 hu p3
   let p5:=nn (fun hu=>k52 a2 p4 hu)
   let p6:=fun hu=>k136 p5 hu
   let p7:=nn (fun hu=>k71 p1 hu p6)
   let p8:=fun hu=>k297 hu p7
   let p9:=fun hu=>k155 hu p0
   let p10:=fun hu=>k370 hu
   let p11:=nn (fun hu=>k4 p9 p10 hu)
   let p12:=fun hu=>k264 hu p11
   let p13:=nn (fun hu=>k2 hu p8 p12)
   let p14:=fun hu=>k176 p13 hu
   let p15:=fun hu=>k326 p7 hu
   let p16:=fun hu=>k522 hu p14 p15 a3
   let p17:=nn (fun hu=>k10 a5 p16 hu)
   let p18:=fun hu=>k189 p17 hu
   let p19:=nn (fun hu=>k15 hu a4 p18)
   let p20:=fun hu=>k304 p19 hu
   let p21:=fun hu=>k301 p17 hu
   let p22:=nn (fun hu=>k35 p14 hu p21)
   let p23:=fun hu=>k260 p22 hu
   let p24:=fun hu=>k143 p13 hu
   let p25:=fun hu=>k369 hu
   let p26:=nn (fun hu=>k9 p24 p25 hu)
   let p27:=fun hu=>k180 p26 hu
   k63 p20 p23 p27
  have k524:c 20 = 2 → c 14 ≠ 0 → c 37 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k348 a0 hu
   let p5:=nn (fun hu=>k67 a2 hu p4)
   let p6:=fun hu=>k333 p5 hu
   let p7:=nn (fun hu=>k80 p3 p6 hu)
   let p8:=fun hu=>k117 hu p7
   let p9:=fun hu=>k378 hu p3 p8
   let p10:=nn (fun hu=>k19 p9 hu a3)
   let p11:=nn (fun hu=>k27 a1 hu p8)
   k210 p10 p11
  have k525:c 27 = 0 → c 55 ≠ 2 → c 9 ≠ 1 → c 6 ≠ 0 → c 20 = 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k524 a4 hu p0 a5)
   let p2:=fun hu=>k203 p1 hu
   let p3:=nn (fun hu=>k110 p2 hu a1)
   let p4:=fun hu=>k164 p1 hu
   let p5:=fun hu=>k348 a4 hu
   let p6:=nn (fun hu=>k67 p0 hu p5)
   let p7:=fun hu=>k323 p6 hu
   let p8:=nn (fun hu=>k90 p4 p7 hu)
   let p9:=fun hu=>k173 p8 hu
   let p10:=nn (fun hu=>k474 p3 p9 hu a3)
   let p11:=fun hu=>k177 hu p10
   let p12:=fun hu=>k132 hu p3
   let p13:=nn (fun hu=>k95 hu p12 p9)
   let p14:=fun hu=>k325 hu p13
   let p15:=fun hu=>k356 a0 hu
   let p16:=fun hu=>k321 hu p8
   let p17:=nn (fun hu=>k52 p15 hu p16)
   let p18:=fun hu=>k135 p17 hu
   let p19:=nn (fun hu=>k71 p14 p18 hu)
   let p20:=fun hu=>k298 hu p19
   let p21:=nn (fun hu=>k2 hu p11 p20)
   let p22:=fun hu=>k143 p21 hu
   let p23:=fun hu=>k369 hu
   let p24:=fun hu=>k217 hu p3
   let p25:=nn (fun hu=>k10 a3 p24 hu)
   let p26:=fun hu=>k189 p25 hu
   let p27:=nn (fun hu=>k15 hu a2 p26)
   let p28:=fun hu=>k304 p27 hu
   let p29:=fun hu=>k260 p10 hu
   let p30:=nn (fun hu=>k63 p28 p29 hu)
   let p31:=fun hu=>k180 hu p30
   k9 p22 p23 p31
  have k526:c 50 ≠ 2 → c 35 ≠ 0 → c 55 = 1 → c 29 ≠ 2 → c 54 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k132 hu a2
   let p1:=nn (fun hu=>k95 hu p0 a0)
   let p2:=fun hu=>k325 hu p1
   let p3:=fun hu=>k369 hu
   let p4:=nn (fun hu=>k474 a2 a0 hu a5)
   let p5:=fun hu=>k260 p4 hu
   let p6:=nn (fun hu=>k63 a1 p5 hu)
   let p7:=fun hu=>k180 hu p6
   let p8:=nn (fun hu=>k9 hu p3 p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k177 hu p4
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k298 p11 hu
   let p13:=nn (fun hu=>k71 p2 hu p12)
   let p14:=fun hu=>k135 hu p13
   let p15:=nn (fun hu=>k52 hu p14 a3)
   let p16:=fun hu=>k265 p15 hu
   let p17:=fun hu=>k370 hu
   let p18:=fun hu=>k264 p11 hu
   let p19:=nn (fun hu=>k4 hu p17 p18)
   let p20:=fun hu=>k155 p19 hu
   let p21:=fun hu=>k122 hu p13
   let p22:=nn (fun hu=>k43 p20 p21 hu)
   let p23:=fun hu=>k282 p22 hu
   k106 p16 a4 p23
  have k527:c 55 = 1 → c 48 ≠ 0 → c 29 ≠ 2 → c 54 ≠ 1 → c 9 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k10 a5 p0 hu)
   let p2:=fun hu=>k189 p1 hu
   let p3:=nn (fun hu=>k15 hu a4 p2)
   let p4:=fun hu=>k304 p3 hu
   let p5:=nn (fun hu=>k526 hu p4 a0 a2 a3 a5)
   let p6:=fun hu=>k173 hu p5
   let p7:=nn (fun hu=>k90 a1 hu p6)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k52 hu p8 a2)
   let p10:=fun hu=>k134 p9 hu
   let p11:=fun hu=>k327 hu p5
   let p12:=nn (fun hu=>k71 p10 hu p11)
   let p13:=fun hu=>k297 hu p12
   let p14:=fun hu=>k122 hu p12
   let p15:=fun hu=>k265 p9 hu
   let p16:=nn (fun hu=>k106 p15 a3 hu)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k43 hu p14 p17)
   let p19:=fun hu=>k155 hu p18
   let p20:=fun hu=>k370 hu
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k264 hu p21
   let p23:=nn (fun hu=>k2 hu p13 p22)
   let p24:=fun hu=>k176 p23 hu
   let p25:=fun hu=>k301 p1 hu
   let p26:=nn (fun hu=>k35 p24 hu p25)
   let p27:=fun hu=>k260 p26 hu
   let p28:=fun hu=>k143 p23 hu
   let p29:=fun hu=>k369 hu
   let p30:=nn (fun hu=>k9 p28 p29 hu)
   let p31:=fun hu=>k180 p30 hu
   k63 p4 p27 p31
  have k528:c 2 = 1 → c 27 ≠ 0 → c 49 ≠ 1 → c 41 ≠ 0 → c 52 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k512 hu a4 a5
   let p1:=fun hu=>k230 a0 hu
   let p2:=fun hu=>k7 a0 hu
   let p3:=fun hu=>k426 hu p1 a1 p2
   let p4:=nn (fun hu=>k81 hu p0 p3)
   let p5:=fun hu=>k224 p4 hu
   let p6:=nn (fun hu=>k102 p5 hu a4)
   let p7:=fun hu=>k138 hu p6
   let p8:=fun hu=>k256 hu p4
   let p9:=nn (fun hu=>k58 p8 p1 hu)
   let p10:=fun hu=>k277 hu p9
   let p11:=nn (fun hu=>k30 hu p7 p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k222 hu p6
   let p14:=nn (fun hu=>k73 a3 p13 hu)
   let p15:=fun hu=>k270 hu p14
   let p16:=nn (fun hu=>k54 p12 hu p15)
   let p17:=fun hu=>k196 p14 hu
   let p18:=nn (fun hu=>k93 hu a2 p17)
   let p19:=fun hu=>k285 hu p18
   let p20:=fun hu=>k6 hu a0
   let p21:=nn (fun hu=>k470 p11 p20 p1 hu)
   let p22:=fun hu=>k315 p21 hu
   k398 p16 p19 p22
  have k529:c 52 = 1 → c 12 ≠ 0 → c 51 ≠ 1 → c 49 ≠ 1 → c 41 ≠ 0 → c 28 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k73 a4 p0 hu)
   let p2:=fun hu=>k138 hu a0
   let p3:=fun hu=>k515 p1 hu a2 a5 p2
   let p4:=nn (fun hu=>k39 p3 hu a6)
   let p5:=fun hu=>k350 hu p4
   let p6:=nn (fun hu=>k22 a1 p5 hu)
   let p7:=fun hu=>k196 p1 hu
   let p8:=nn (fun hu=>k93 hu a3 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k417 p1 a1 p2 p9 hu)
   k315 p6 p10
  have k530:c 2 ≠ 2 → c 27 ≠ 0 → c 51 ≠ 1 → c 49 ≠ 1 → c 41 ≠ 0 → c 28 ≠ 0 → c 52 ≠ 2 → c 47 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k528 hu a1 a3 a4 a6 a7
   let p1:=nn (fun hu=>k5 hu p0 a0)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k529 hu p2 a2 a3 a4 a5 a8
   let p4:=nn (fun hu=>k102 hu p3 a6)
   let p5:=fun hu=>k137 hu p4
   let p6:=nn (fun hu=>k396 p4 hu a7)
   let p7:=nn (fun hu=>k426 p6 hu a1 a0)
   let p8:=fun hu=>k276 hu p7
   let p9:=nn (fun hu=>k30 p5 p8 hu)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k22 p2 hu p10)
   let p12:=fun hu=>k350 p11 hu
   let p13:=nn (fun hu=>k39 hu p12 a8)
   let p14:=fun hu=>k433 p13 p8 hu a6
   let p15:=fun hu=>k515 hu p13 a2 a5 p8
   k73 a4 p14 p15
  have k531:c 2 = 2 → c 51 ≠ 1 → c 41 ≠ 0 → c 28 ≠ 0 → c 52 ≠ 2 → c 26 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k438 a5 hu p0)
   let p2:=fun hu=>k349 hu p1
   let p3:=fun hu=>k142 a0 hu
   let p4:=nn (fun hu=>k22 p2 hu p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k273 p1 hu
   let p7:=fun hu=>k362 hu
   let p8:=nn (fun hu=>k85 p6 p7 hu)
   let p9:=fun hu=>k125 p8 hu
   let p10:=fun hu=>k418 hu p2 p5 a4 p9
   let p11:=fun hu=>k515 hu p1 a1 a3 p5
   k73 a2 p10 p11
  have k532:c 0 = 0 → c 9 ≠ 2 → c 28 ≠ 2 → c 35 ≠ 1 → c 40 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k72 a4 hu
   let p1:=nn (fun hu=>k486 a0 p0 hu)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k143 a0 hu
   let p4:=fun hu=>k369 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k180 p5 hu
   let p7:=nn (fun hu=>k63 hu a3 p6)
   let p8:=fun hu=>k304 hu p7
   let p9:=nn (fun hu=>k15 p8 hu a1)
   let p10:=fun hu=>k310 p9 hu
   let p11:=fun hu=>k157 p7 hu
   let p12:=fun hu=>k367 hu
   let p13:=nn (fun hu=>k114 p11 p12 hu)
   let p14:=fun hu=>k292 hu p13
   let p15:=fun hu=>k400 hu p8 p10 p14
   let p16:=fun hu=>k379 hu p14
   let p17:=nn (fun hu=>k88 p15 p16 hu)
   let p18:=fun hu=>k343 hu p17
   let p19:=nn (fun hu=>k77 hu p10 p18)
   let p20:=fun hu=>k353 hu p19
   let p21:=nn (fun hu=>k49 p20 hu a2)
   let p22:=fun hu=>k317 p21 hu
   let p23:=fun hu=>k359 hu p19
   let p24:=fun hu=>k151 p17 hu
   let p25:=fun hu=>k531 hu p22 p23 p20 p24 p1
   let p26:=fun hu=>k201 p21 hu
   let p27:=fun hu=>k174 p1 hu
   let p28:=fun hu=>k375 hu
   let p29:=nn (fun hu=>k57 p27 p28 hu)
   let p30:=fun hu=>k182 hu p29
   let p31:=nn (fun hu=>k530 p25 hu p22 p26 p23 p20 p24 p16 p30)
   let p32:=fun hu=>k235 hu p31
   let p33:=nn (fun hu=>k5 p32 hu p25)
   let p34:=fun hu=>k289 p33 hu
   let p35:=fun hu=>k356 p31 hu
   let p36:=fun hu=>k135 hu a4
   let p37:=nn (fun hu=>k52 p35 p36 hu)
   let p38:=fun hu=>k267 p37 hu
   k106 p2 p34 p38
  have k533:c 35 = 2 → c 39 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k158 a0 hu
   let p2:=nn (fun hu=>k114 hu p0 p1)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k306 hu a0
   let p5:=nn (fun hu=>k15 a2 hu p4)
   let p6:=fun hu=>k244 p5 hu
   k70 p3 p6 a1
  have k534:c 17 ≠ 2 → c 0 ≠ 0 → c 35 ≠ 2 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k488 hu a1 a0
   let p1:=nn (fun hu=>k63 p0 hu a2)
   let p2:=fun hu=>k305 hu p1
   let p3:=nn (fun hu=>k521 a4 a3 p2 hu)
   let p4:=fun hu=>k260 hu p1
   let p5:=nn (fun hu=>k35 hu p4 a0)
   k299 p3 p5
  have k535:c 50 = 1 → c 55 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 1 → c 33 ≠ 1 → c 27 = 0 → c 42 ≠ 2 → c 41 ≠ 0 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k132 a0 hu
   let p2:=nn (fun hu=>k110 a1 p1 hu)
   let p3:=fun hu=>k208 hu p2
   let p4:=nn (fun hu=>k98 hu a8 p3)
   let p5:=fun hu=>k183 hu p4
   let p6:=fun hu=>k205 hu p2
   let p7:=fun hu=>k383 hu p5 p6
   let p8:=nn (fun hu=>k432 a5 p0 p7 hu p6)
   let p9:=nn (fun hu=>k509 p8 a3 hu)
   let p10:=fun hu=>k258 p9 hu
   let p11:=fun hu=>k46 a5 hu
   let p12:=nn (fun hu=>k397 hu a7 a6 p10 a4 p11 p2 a2)
   let p13:=fun hu=>k235 hu a5
   let p14:=fun hu=>k337 hu p4
   let p15:=nn (fun hu=>k460 p8 hu p14 p2 a2)
   let p16:=fun hu=>k315 hu p15
   k470 p12 p13 a4 p16
  have k536:c 44 ≠ 2 → c 15 ≠ 0 → c 33 ≠ 1 → c 46 ≠ 0 → c 47 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu a0 a4
   let p1:=nn (fun hu=>k102 p0 hu a5)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k30 a1 p2 hu)
   let p4:=fun hu=>k377 hu a0 a2
   let p5:=nn (fun hu=>k86 a3 hu p4)
   let p6:=fun hu=>k512 hu a5 a4
   let p7:=nn (fun hu=>k509 p5 p6 hu)
   k277 p3 p7
  have k537:c 14 ≠ 2 → c 44 = 2 → c 14 ≠ 1 → c 2 = 1 → c 29 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k27 hu a2 a0)
   let p1:=fun hu=>k115 p0 hu
   k406 a3 a1 a5 p1 a4 a0
  have k538:c 50 = 2 → c 40 ≠ 1 → c 35 ≠ 2 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k534 p0 hu a2 a3 a4)
   let p2:=fun hu=>k327 hu a0
   let p3:=nn (fun hu=>k71 hu a1 p2)
   k296 p1 p3
  have k539:c 54 = 2 → c 27 = 0 → c 55 ≠ 0 → c 35 ≠ 2 → c 39 ≠ 2 → c 42 ≠ 2 → c 41 ≠ 0 → c 52 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k379 hu a4
   let p1:=fun hu=>k512 hu a7 p0
   let p2:=fun hu=>k428 a0 hu a4
   let p3:=nn (fun hu=>k110 a2 hu p2)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k356 a1 hu
   let p6:=fun hu=>k267 hu a0
   let p7:=nn (fun hu=>k52 p5 hu p6)
   let p8:=fun hu=>k135 p7 hu
   let p9:=fun hu=>k538 hu p8 a3 a5 a8
   let p10:=nn (fun hu=>k95 hu p4 p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k320 p7 hu
   let p13:=nn (fun hu=>k90 p11 p12 hu)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k204 hu p3
   let p16:=fun hu=>k235 hu a1
   let p17:=fun hu=>k290 hu a0
   let p18:=nn (fun hu=>k5 p16 hu p17)
   let p19:=fun hu=>k168 a1 hu
   let p20:=fun hu=>k537 p14 hu p15 p18 p6 p19
   let p21:=nn (fun hu=>k81 hu p1 p20)
   let p22:=fun hu=>k224 p21 hu
   let p23:=nn (fun hu=>k102 p22 hu a7)
   let p24:=fun hu=>k230 p18 hu
   let p25:=fun hu=>k232 a1 hu
   let p26:=nn (fun hu=>k536 p20 hu p24 p25 p0 a7)
   let p27:=fun hu=>k126 hu p26
   let p28:=fun hu=>k317 a8 hu
   let p29:=fun hu=>k201 a8 hu
   let p30:=fun hu=>k50 hu a8
   let p31:=fun hu=>k215 hu a0
   k529 p23 p27 p28 p29 a6 p30 p31
  have k540:c 43 = 0 → c 14 ≠ 2 → c 55 ≠ 0 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k383 a0 hu a1)
   let p1:=fun hu=>k183 p0 hu
   let p2:=nn (fun hu=>k98 p1 a3 hu)
   let p3:=fun hu=>k115 hu a0
   let p4:=nn (fun hu=>k27 p3 hu a1)
   let p5:=fun hu=>k204 p4 hu
   let p6:=nn (fun hu=>k110 a2 p5 hu)
   k208 p2 p6
  have k541:c 21 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 1 → c 54 ≠ 2 → c 35 ≠ 2 → c 43 ≠ 0 → c 14 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k439 hu a0 a5 a2 a3 a6 a7 a4)
   let p1:=fun hu=>k437 hu a0 a3 a7 a4
   k507 p0 a1 p1 a3
  have k542:c 46 ≠ 1 → c 52 ≠ 2 → c 41 ≠ 0 → c 54 ≠ 2 → c 47 ≠ 1 → c 35 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 14 ≠ 2 → c 50 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k432 hu a6 a7 a0 a8
   let p1:=fun hu=>k317 a10 hu
   let p2:=fun hu=>k201 a10 hu
   let p3:=fun hu=>k50 hu a10
   let p4:=fun hu=>k528 hu p0 p2 a2 a1 a4
   let p5:=nn (fun hu=>k541 hu p4 a0 a3 a5 a7 a8 a9)
   let p6:=fun hu=>k41 p5 hu
   let p7:=nn (fun hu=>k530 hu p0 p1 p2 a2 p3 a1 a4 p6)
   let p8:=nn (fun hu=>k453 p5 hu a3)
   k531 p7 p1 a2 p3 a1 p8
  have k543:c 35 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 55 = 2 → c 50 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k153 hu a5
   let p1:=fun hu=>k218 hu a3
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k354 a5 hu
   let p5:=fun hu=>k367 hu
   let p6:=fun hu=>k472 a3 hu
   let p7:=nn (fun hu=>k114 hu p5 p6)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k63 p8 hu a0)
   let p10:=fun hu=>k305 hu p9
   let p11:=nn (fun hu=>k15 p3 p10 hu)
   let p12:=fun hu=>k245 p11 hu
   let p13:=fun hu=>k400 hu p3 p4 p12
   let p14:=fun hu=>k379 hu p12
   let p15:=nn (fun hu=>k88 p13 p14 hu)
   let p16:=fun hu=>k151 p15 hu
   let p17:=fun hu=>k201 a5 hu
   let p18:=fun hu=>k205 hu a3
   let p19:=fun hu=>k378 hu a2 p18
   let p20:=fun hu=>k208 hu a3
   let p21:=fun hu=>k405 hu p19 p20
   let p22:=fun hu=>k462 hu p17 p21 p1 p20 p12
   let p23:=fun hu=>k428 hu a3 p12
   let p24:=nn (fun hu=>k542 hu p16 p22 p23 p14 a0 a1 a2 p18 a4 a5)
   let p25:=nn (fun hu=>k460 p24 hu p21 a3 p12)
   let p26:=fun hu=>k471 hu p25 a2 p23 a3 a0
   let p27:=nn (fun hu=>k102 hu p26 p16)
   let p28:=fun hu=>k373 hu
   let p29:=fun hu=>k162 hu p24
   let p30:=nn (fun hu=>k13 p28 p29 hu)
   let p31:=fun hu=>k255 p30 hu
   k396 p27 p31 p14
  have k544:c 29 = 2 → c 46 = 1 → c 50 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k233 hu a1
   let p1:=fun hu=>k358 hu a0
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k168 p2 hu
   let p4:=fun hu=>k325 hu a2
   let p5:=fun hu=>k97 a2 hu
   let p6:=nn (fun hu=>k446 a0 p4 hu p5)
   let p7:=fun hu=>k323 hu p6
   let p8:=nn (fun hu=>k501 a1 hu)
   let p9:=fun hu=>k348 p8 hu
   k67 p3 p7 p9
  have k545:c 47 ≠ 1 → c 15 ≠ 1 → c 53 = 2 → c 44 ≠ 2 → c 42 ≠ 1 → c 47 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k88 hu a0 a5)
   let p1:=fun hu=>k149 p0 hu
   let p2:=fun hu=>k243 hu a2
   let p3:=fun hu=>k504 hu p1 a1 p2
   let p4:=fun hu=>k341 hu p0
   let p5:=nn (fun hu=>k77 p4 a4 hu)
   let p6:=fun hu=>k361 hu p5
   let p7:=nn (fun hu=>k73 hu p3 p6)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k355 hu p5
   let p10:=nn (fun hu=>k49 a6 hu p9)
   let p11:=fun hu=>k201 p10 hu
   let p12:=fun hu=>k382 hu p3 a2
   k93 p8 p11 p12
  have k546:c 46 = 1 → c 21 ≠ 0 → c 54 ≠ 2 → c 29 ≠ 1 → c 42 ≠ 1 → c 47 ≠ 2 → c 28 ≠ 0 → c 50 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k544 hu a0 a7
   let p1:=nn (fun hu=>k52 hu a3 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k106 p2 hu a2)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k356 hu p1
   let p6:=fun hu=>k233 hu a0
   let p7:=nn (fun hu=>k45 p5 p6 hu)
   let p8:=fun hu=>k237 hu p7
   let p9:=nn (fun hu=>k5 hu p4 p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k214 hu p3
   let p12:=nn (fun hu=>k39 a1 p11 hu)
   let p13:=fun hu=>k351 hu p12
   let p14:=nn (fun hu=>k22 p10 hu p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=fun hu=>k229 p9 hu
   let p17:=fun hu=>k239 hu a0
   let p18:=nn (fun hu=>k58 p16 p17 hu)
   let p19:=fun hu=>k277 hu p18
   let p20:=nn (fun hu=>k30 hu p15 p19)
   let p21:=fun hu=>k137 p20 hu
   let p22:=nn (fun hu=>k456 p13 hu p10 a1)
   let p23:=fun hu=>k243 hu p22
   let p24:=fun hu=>k504 hu p21 p15 p23
   let p25:=fun hu=>k373 hu
   let p26:=fun hu=>k162 hu a0
   let p27:=nn (fun hu=>k13 p25 p26 hu)
   let p28:=fun hu=>k255 p27 hu
   let p29:=nn (fun hu=>k545 hu p15 p22 p28 a4 a5 a6)
   let p30:=fun hu=>k150 p29 hu
   let p31:=nn (fun hu=>k102 p21 p30 hu)
   let p32:=fun hu=>k223 hu p31
   let p33:=nn (fun hu=>k73 hu p24 p32)
   let p34:=fun hu=>k194 p33 hu
   let p35:=fun hu=>k382 hu p24 p22
   let p36:=nn (fun hu=>k93 p34 hu p35)
   let p37:=fun hu=>k201 hu p36
   let p38:=fun hu=>k359 p33 hu
   let p39:=nn (fun hu=>k77 p38 a4 hu)
   let p40:=fun hu=>k355 hu p39
   k49 a6 p37 p40
  have k547:c 29 = 0 → c 50 ≠ 0 → c 26 ≠ 0 → c 54 ≠ 2 → c 55 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k106 p0 hu a3)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k43 a2 p2 hu)
   let p4:=fun hu=>k134 a0 hu
   let p5:=fun hu=>k319 a0 hu
   let p6:=fun hu=>k518 hu a5 a4 p5
   let p7:=nn (fun hu=>k95 a1 hu p6)
   let p8:=fun hu=>k326 hu p7
   let p9:=nn (fun hu=>k71 p4 p8 hu)
   k123 p3 p9
  have k548:c 50 ≠ 0 → c 26 ≠ 0 → c 54 ≠ 2 → c 55 ≠ 1 → c 15 = 0 → c 43 ≠ 0 → c 14 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k547 hu a0 a1 a2 a3 a6
   let p1:=nn (fun hu=>k508 a4 p0 hu a6 a7 a5 a2)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k91 hu p1
   let p4:=fun hu=>k518 hu a6 a3 p3
   k95 a0 p2 p4
  have k549:c 53 = 2 → c 51 ≠ 0 → c 6 ≠ 0 → c 28 ≠ 1 → c 15 ≠ 2 → c 31 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k54 a5 hu p0)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k30 hu p2 a4)
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k125 hu a0
   let p6:=nn (fun hu=>k85 hu p4 p5)
   let p7:=fun hu=>k273 hu p6
   let p8:=nn (fun hu=>k494 a6 hu a3 a1 a0)
   let p9:=fun hu=>k20 hu p8
   let p10:=fun hu=>k211 p8 hu
   let p11:=fun hu=>k383 hu p9 p10
   let p12:=fun hu=>k126 hu p3
   let p13:=fun hu=>k315 hu a0
   let p14:=nn (fun hu=>k22 p12 hu p13)
   let p15:=fun hu=>k350 p14 hu
   let p16:=nn (fun hu=>k39 p7 p15 hu)
   let p17:=fun hu=>k215 p16 hu
   let p18:=fun hu=>k438 hu p7 p17
   let p19:=fun hu=>k185 p8 hu
   let p20:=nn (fun hu=>k98 a1 hu p19)
   let p21:=fun hu=>k207 p20 hu
   let p22:=nn (fun hu=>k548 hu p18 p17 p21 p3 p11 p10 p13)
   let p23:=fun hu=>k97 p22 hu
   let p24:=nn (fun hu=>k519 p22 p21 a2 hu)
   let p25:=fun hu=>k261 p24 hu
   let p26:=fun hu=>k467 hu p7 p11 p17 p10 p23 p25
   let p27:=fun hu=>k466 hu p7 p11 p17 p10 p23 p25
   k470 p3 p26 p27 p13
  have k550:c 37 = 1 → c 20 = 2 → c 27 ≠ 2 → c 6 ≠ 0 → c 47 ≠ 2 → c 10 ≠ 2 → c 55 = 1 → c 50 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k113 a6 hu
   let p3:=nn (fun hu=>k525 p1 p2 hu a3 a1 a5)
   let p4:=fun hu=>k16 hu p3
   let p5:=fun hu=>k310 p3 hu
   let p6:=fun hu=>k97 a7 hu
   let p7:=fun hu=>k325 hu a7
   let p8:=fun hu=>k323 a0 hu
   let p9:=fun hu=>k446 hu p7 p8 p6
   let p10:=fun hu=>k356 p1 hu
   let p11:=nn (fun hu=>k52 p10 hu p9)
   let p12:=fun hu=>k266 p11 hu
   let p13:=nn (fun hu=>k526 p6 hu a6 p9 p12 a3)
   let p14:=fun hu=>k157 p13 hu
   let p15:=fun hu=>k367 hu
   let p16:=nn (fun hu=>k114 p14 p15 hu)
   let p17:=fun hu=>k292 hu p16
   let p18:=fun hu=>k400 hu p4 p5 p17
   let p19:=fun hu=>k379 hu p17
   k88 p18 p19 a4
  have k551:c 2 = 0 → c 12 ≠ 1 → c 54 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=nn (fun hu=>k106 p0 hu a2)
   let p2:=fun hu=>k214 hu p1
   let p3:=fun hu=>k140 a0 hu
   let p4:=nn (fun hu=>k22 p3 a1 hu)
   let p5:=fun hu=>k351 p4 hu
   k39 a3 p2 p5
  have k552:c 28 = 1 → c 9 ≠ 0 → c 28 ≠ 0 → c 6 ≠ 2 → c 27 ≠ 1 → c 46 ≠ 2 → c 47 ≠ 2 → c 42 ≠ 0 → c 2 ≠ 0 → c 54 ≠ 2 → c 50 = 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k325 hu a10
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k367 hu
   let p3:=nn (fun hu=>k419 a0 a7 a3 hu)
   let p4:=fun hu=>k292 p3 hu
   let p5:=nn (fun hu=>k114 hu p2 p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=fun hu=>k245 hu p3
   let p8:=nn (fun hu=>k15 a1 hu p7)
   let p9:=fun hu=>k305 p8 hu
   let p10:=nn (fun hu=>k63 p6 p9 hu)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k9 hu p1 p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k190 hu a10
   let p15:=fun hu=>k261 hu p10
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k177 hu p16
   let p18:=nn (fun hu=>k2 p13 p17 hu)
   let p19:=fun hu=>k298 p18 hu
   let p20:=nn (fun hu=>k71 p0 hu p19)
   let p21:=fun hu=>k135 hu p20
   let p22:=fun hu=>k354 a0 hu
   let p23:=fun hu=>k546 hu a11 a9 p21 p22 a6 a2 a10
   let p24:=nn (fun hu=>k86 hu p23 a5)
   let p25:=fun hu=>k232 hu p24
   let p26:=nn (fun hu=>k45 p25 a4 hu)
   let p27:=fun hu=>k358 p26 hu
   let p28:=nn (fun hu=>k52 hu p21 p27)
   let p29:=fun hu=>k265 p28 hu
   let p30:=fun hu=>k237 hu p26
   let p31:=nn (fun hu=>k5 a8 hu p30)
   let p32:=fun hu=>k289 p31 hu
   k106 p29 p32 a9
  have k553:c 41 = 1 → c 46 ≠ 2 → c 52 = 2 → c 6 = 0 → c 28 ≠ 0 → c 50 = 0 → c 2 ≠ 0 → c 21 ≠ 0 → c 27 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k325 hu a5
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k367 hu
   let p3:=fun hu=>k103 hu a2
   let p4:=fun hu=>k12 a3 hu
   let p5:=nn (fun hu=>k410 a0 p3 a4 p4 hu)
   let p6:=fun hu=>k292 p5 hu
   let p7:=nn (fun hu=>k114 hu p2 p6)
   let p8:=fun hu=>k157 hu p7
   let p9:=fun hu=>k187 a3 hu
   let p10:=fun hu=>k245 hu p5
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k305 p11 hu
   let p13:=nn (fun hu=>k63 p8 p12 hu)
   let p14:=fun hu=>k180 hu p13
   let p15:=nn (fun hu=>k9 hu p1 p14)
   let p16:=fun hu=>k143 hu p15
   let p17:=fun hu=>k190 hu a5
   let p18:=fun hu=>k261 hu p13
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k177 hu p19
   let p21:=nn (fun hu=>k2 p16 p20 hu)
   let p22:=fun hu=>k298 p21 hu
   let p23:=nn (fun hu=>k71 p0 hu p22)
   let p24:=fun hu=>k135 hu p23
   let p25:=fun hu=>k360 a0 hu
   let p26:=fun hu=>k151 hu a2
   let p27:=fun hu=>k546 hu a7 a9 p24 p25 p26 a4 a5
   let p28:=nn (fun hu=>k86 hu p27 a1)
   let p29:=fun hu=>k232 hu p28
   let p30:=nn (fun hu=>k45 p29 a8 hu)
   let p31:=fun hu=>k358 p30 hu
   let p32:=nn (fun hu=>k52 hu p24 p31)
   let p33:=fun hu=>k265 p32 hu
   let p34:=fun hu=>k237 hu p30
   let p35:=nn (fun hu=>k5 a6 hu p34)
   let p36:=fun hu=>k289 p35 hu
   k106 p33 p36 a9
  have k554:c 27 = 2 → c 14 ≠ 2 → c 39 ≠ 2 → c 51 ≠ 2 → c 49 ≠ 2 → c 41 = 0 → c 33 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 2 → c 44 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=fun hu=>k378 hu p0 a1
   let p2:=fun hu=>k405 hu p1 a3
   let p3:=nn (fun hu=>k420 a4 hu a5 p2)
   let p4:=fun hu=>k160 hu p3
   let p5:=nn (fun hu=>k30 hu p4 a7)
   let p6:=fun hu=>k194 a5 hu
   let p7:=nn (fun hu=>k93 p6 hu a4)
   let p8:=fun hu=>k119 hu p7
   let p9:=nn (fun hu=>k14 p2 p8 hu)
   let p10:=fun hu=>k237 hu a0
   let p11:=nn (fun hu=>k413 a9 p9 hu p10 a8 a2)
   let p12:=fun hu=>k315 hu p11
   k470 p5 a10 a6 p12
  have k555:c 33 ≠ 1 → c 52 = 2 → c 6 = 0 → c 28 ≠ 0 → c 44 ≠ 2 → c 50 = 0 → c 2 ≠ 0 → c 21 ≠ 0 → c 27 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k187 a2 hu
   let p1:=fun hu=>k12 a2 hu
   let p2:=fun hu=>k377 hu a4 a0
   let p3:=fun hu=>k151 hu a1
   let p4:=fun hu=>k553 hu p2 a1 a2 a3 a5 a6 a7 a8 a9
   let p5:=fun hu=>k223 hu a1
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k359 p6 hu
   let p8:=fun hu=>k552 hu p0 a3 p1 a8 p2 p3 p7 a6 a9 a5 a7
   let p9:=nn (fun hu=>k49 a3 p8 hu)
   let p10:=fun hu=>k202 p9 hu
   let p11:=fun hu=>k374 hu
   let p12:=fun hu=>k97 a5 hu
   let p13:=fun hu=>k355 p9 hu
   let p14:=nn (fun hu=>k77 p7 hu p13)
   let p15:=fun hu=>k310 hu p14
   let p16:=nn (fun hu=>k15 p0 p15 hu)
   let p17:=fun hu=>k306 p16 hu
   let p18:=fun hu=>k437 hu a7 a9 p12 p17
   let p19:=fun hu=>k438 hu a7 a9
   let p20:=nn (fun hu=>k481 a5 p12 hu p18 p19 p17)
   let p21:=fun hu=>k166 hu p20
   let p22:=fun hu=>k245 p16 hu
   let p23:=fun hu=>k318 p9 hu
   let p24:=fun hu=>k139 hu a1
   let p25:=fun hu=>k554 hu p21 p22 p23 p10 p6 a0 p24 p1 a4 a6
   let p26:=nn (fun hu=>k45 hu a8 p25)
   let p27:=fun hu=>k232 p26 hu
   let p28:=nn (fun hu=>k86 p27 hu p2)
   let p29:=nn (fun hu=>k501 p28 hu)
   let p30:=fun hu=>k336 p29 hu
   let p31:=nn (fun hu=>k69 hu p11 p30)
   let p32:=fun hu=>k129 p31 hu
   let p33:=fun hu=>k378 hu p32 p21
   let p34:=fun hu=>k405 hu p33 p23
   let p35:=nn (fun hu=>k420 p10 hu p6 p34)
   let p36:=fun hu=>k160 hu p35
   let p37:=nn (fun hu=>k30 hu p36 p24)
   let p38:=nn (fun hu=>k470 p37 a6 a0 hu)
   let p39:=fun hu=>k372 hu
   let p40:=fun hu=>k194 p6 hu
   let p41:=nn (fun hu=>k93 p40 hu p10)
   let p42:=fun hu=>k119 hu p41
   let p43:=nn (fun hu=>k14 p34 p42 hu)
   let p44:=fun hu=>k279 p43 hu
   let p45:=nn (fun hu=>k62 hu p39 p44)
   let p46:=fun hu=>k145 hu p45
   let p47:=nn (fun hu=>k398 p35 p46 hu)
   k315 p38 p47
  have k556:c 52 = 2 → c 6 = 0 → c 28 ≠ 0 → c 44 ≠ 2 → c 50 = 0 → c 2 ≠ 0 → c 21 ≠ 0 → c 27 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k555 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k230 hu p0
   let p2:=nn (fun hu=>k5 a5 p1 hu)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k276 hu p0
   let p5:=fun hu=>k139 hu a0
   let p6:=nn (fun hu=>k30 hu p4 p5)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k456 p3 hu p7 a6)
   let p9:=fun hu=>k159 p6 hu
   let p10:=fun hu=>k454 p8 p9 hu
   let p11:=fun hu=>k103 hu a0
   let p12:=fun hu=>k243 hu p8
   let p13:=fun hu=>k504 hu p11 p4 p12
   let p14:=fun hu=>k223 hu a0
   let p15:=nn (fun hu=>k73 hu p13 p14)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k382 hu p13 p8
   let p18:=nn (fun hu=>k93 p16 hu p17)
   let p19:=fun hu=>k201 hu p18
   let p20:=nn (fun hu=>k49 a2 p19 hu)
   let p21:=fun hu=>k318 p20 hu
   let p22:=fun hu=>k442 hu p10 p21
   let p23:=fun hu=>k97 a4 hu
   let p24:=fun hu=>k237 p2 hu
   let p25:=nn (fun hu=>k45 hu a7 p24)
   let p26:=fun hu=>k356 p25 hu
   let p27:=fun hu=>k438 hu a6 a8
   let p28:=fun hu=>k187 a1 hu
   let p29:=fun hu=>k359 p15 hu
   let p30:=fun hu=>k355 p20 hu
   let p31:=nn (fun hu=>k77 p29 hu p30)
   let p32:=fun hu=>k310 hu p31
   let p33:=nn (fun hu=>k15 p28 p32 hu)
   let p34:=fun hu=>k306 p33 hu
   let p35:=nn (fun hu=>k481 a4 p23 hu p26 p27 p34)
   let p36:=fun hu=>k166 hu p35
   let p37:=fun hu=>k383 hu p22 p36
   let p38:=fun hu=>k92 hu p35
   let p39:=fun hu=>k168 p25 hu
   let p40:=fun hu=>k232 p25 hu
   let p41:=fun hu=>k239 p0 hu
   let p42:=nn (fun hu=>k86 p40 p41 hu)
   let p43:=fun hu=>k252 hu p42
   k385 p37 p38 p39 p43 p36
  have k557:c 43 = 0 → c 14 ≠ 2 → c 39 ≠ 2 → c 52 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a1)
   let p2:=fun hu=>k459 a0 a3 hu a2
   let p3:=nn (fun hu=>k110 a4 hu p2)
   k204 p1 p3
  have k558:c 14 ≠ 2 → c 9 = 2 → c 41 = 0 → c 52 ≠ 0 → c 54 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 1 → c 6 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k299 a7 hu
   let p1:=fun hu=>k367 hu
   let p2:=fun hu=>k152 a7 hu
   let p3:=fun hu=>k359 a2 hu
   let p4:=fun hu=>k12 a7 hu
   let p5:=fun hu=>k245 a1 hu
   let p6:=fun hu=>k419 hu p3 p4 p5
   let p7:=nn (fun hu=>k49 p2 p6 hu)
   let p8:=fun hu=>k202 p7 hu
   let p9:=fun hu=>k216 a7 hu
   let p10:=fun hu=>k557 hu a0 p5 a3 p9
   let p11:=fun hu=>k378 hu p10 a0
   let p12:=fun hu=>k318 p7 hu
   let p13:=fun hu=>k405 hu p11 p12
   let p14:=nn (fun hu=>k420 p8 hu a2 p13)
   let p15:=fun hu=>k372 hu
   let p16:=nn (fun hu=>k462 a2 hu p13 p4 p12 p5)
   let p17:=fun hu=>k119 hu p16
   let p18:=nn (fun hu=>k14 p13 p17 hu)
   let p19:=fun hu=>k279 p18 hu
   let p20:=nn (fun hu=>k62 hu p15 p19)
   let p21:=fun hu=>k145 hu p20
   let p22:=nn (fun hu=>k398 p14 p21 hu)
   let p23:=fun hu=>k511 p22 p10 a4 hu
   let p24:=nn (fun hu=>k114 hu p1 p23)
   let p25:=fun hu=>k157 hu p24
   let p26:=fun hu=>k306 a1 hu
   let p27:=nn (fun hu=>k63 p25 hu p26)
   let p28:=fun hu=>k260 hu p27
   let p29:=nn (fun hu=>k35 p0 p28 hu)
   let p30:=fun hu=>k362 hu
   let p31:=fun hu=>k125 hu p22
   let p32:=nn (fun hu=>k85 hu p30 p31)
   let p33:=fun hu=>k273 hu p32
   let p34:=nn (fun hu=>k439 a5 p33 p10 a6 a4 a0 hu p26)
   k192 p29 p34
  have k559:c 50 ≠ 2 → c 21 ≠ 0 → c 50 ≠ 1 → c 48 ≠ 2 → c 35 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k95 hu a2 a0)
   let p1:=fun hu=>k437 hu a1 a5 a0 a4
   let p2:=fun hu=>k438 hu a1 a5
   k481 p0 a0 a3 p1 p2 a4
  have k560:c 9 = 2 → c 41 = 0 → c 52 ≠ 0 → c 54 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 1 → c 6 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k299 a6 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k152 a6 hu
   let p3:=fun hu=>k359 a1 hu
   let p4:=fun hu=>k12 a6 hu
   let p5:=fun hu=>k245 a0 hu
   let p6:=fun hu=>k419 hu p3 p4 p5
   let p7:=nn (fun hu=>k49 p2 p6 hu)
   let p8:=fun hu=>k202 p7 hu
   let p9:=fun hu=>k216 a6 hu
   let p10:=nn (fun hu=>k558 hu a0 a1 a2 a3 a4 a5 a6)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k110 p9 hu p11)
   let p13:=fun hu=>k207 hu p12
   let p14:=fun hu=>k318 p7 hu
   let p15:=nn (fun hu=>k98 hu p13 p14)
   let p16:=fun hu=>k337 hu p15
   let p17:=nn (fun hu=>k420 p8 hu a1 p16)
   let p18:=fun hu=>k372 hu
   let p19:=fun hu=>k194 a1 hu
   let p20:=nn (fun hu=>k93 p19 hu p8)
   let p21:=fun hu=>k119 hu p20
   let p22:=nn (fun hu=>k14 p16 p21 hu)
   let p23:=fun hu=>k279 p22 hu
   let p24:=nn (fun hu=>k62 hu p18 p23)
   let p25:=fun hu=>k145 hu p24
   let p26:=nn (fun hu=>k398 p17 p25 hu)
   let p27:=fun hu=>k125 hu p26
   let p28:=nn (fun hu=>k85 hu p1 p27)
   let p29:=fun hu=>k273 hu p28
   let p30:=fun hu=>k132 hu p12
   let p31:=fun hu=>k166 p10 hu
   let p32:=fun hu=>k306 a0 hu
   let p33:=nn (fun hu=>k559 hu p29 p30 p31 p32 a3)
   let p34:=fun hu=>k192 hu p33
   let p35:=nn (fun hu=>k35 p0 hu p34)
   let p36:=fun hu=>k327 hu p33
   let p37:=fun hu=>k438 hu p29 a3
   let p38:=fun hu=>k486 hu p36 p37
   let p39:=fun hu=>k488 hu p38 p34
   let p40:=nn (fun hu=>k63 p39 hu p32)
   k260 p35 p40
  have k561:c 41 = 0 → c 47 ≠ 1 → c 52 ≠ 0 → c 54 ≠ 2 → c 27 ≠ 2 → c 12 ≠ 2 → c 15 ≠ 1 → c 46 ≠ 1 → c 6 = 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k187 a8 hu
   let p1:=fun hu=>k560 hu a0 a2 a3 a4 a7 a8
   let p2:=nn (fun hu=>k15 p0 hu p1)
   let p3:=fun hu=>k310 p2 hu
   let p4:=fun hu=>k359 a0 hu
   let p5:=nn (fun hu=>k77 p4 p3 hu)
   let p6:=fun hu=>k343 p5 hu
   let p7:=fun hu=>k152 a8 hu
   let p8:=fun hu=>k545 a1 a6 hu a9 p3 p6 p7
   let p9:=fun hu=>k370 hu
   let p10:=fun hu=>k369 hu
   let p11:=fun hu=>k367 hu
   let p12:=nn (fun hu=>k88 hu a1 p6)
   let p13:=nn (fun hu=>k400 p12 p0 p3 hu)
   let p14:=fun hu=>k292 p13 hu
   let p15:=nn (fun hu=>k114 hu p11 p14)
   let p16:=fun hu=>k157 hu p15
   let p17:=fun hu=>k305 p2 hu
   let p18:=nn (fun hu=>k63 p16 p17 hu)
   let p19:=fun hu=>k180 hu p18
   let p20:=nn (fun hu=>k9 hu p10 p19)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k299 a8 hu
   let p23:=fun hu=>k261 hu p18
   let p24:=nn (fun hu=>k35 p22 hu p23)
   let p25:=fun hu=>k177 hu p24
   let p26:=nn (fun hu=>k2 p21 p25 hu)
   let p27:=fun hu=>k264 p26 hu
   let p28:=nn (fun hu=>k4 hu p9 p27)
   let p29:=fun hu=>k155 p28 hu
   let p30:=fun hu=>k453 hu p29 a3
   let p31:=nn (fun hu=>k456 a5 p8 hu p30)
   let p32:=fun hu=>k126 p31 hu
   let p33:=nn (fun hu=>k30 p32 a6 hu)
   let p34:=fun hu=>k268 hu a0
   let p35:=fun hu=>k23 p31 hu
   let p36:=fun hu=>k389 hu p32 p35 p8
   let p37:=nn (fun hu=>k54 p34 p36 hu)
   k161 p33 p37
  have k562:c 15 = 2 → c 41 ≠ 0 → c 15 ≠ 1 → c 52 ≠ 0 → c 47 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=fun hu=>k504 hu a3 a2 p0
   let p2:=nn (fun hu=>k73 a1 p1 hu)
   let p3:=fun hu=>k361 p2 hu
   let p4:=nn (fun hu=>k77 hu a5 p3)
   let p5:=fun hu=>k139 a0 hu
   let p6:=nn (fun hu=>k102 a3 hu p5)
   let p7:=fun hu=>k150 hu p6
   let p8:=nn (fun hu=>k88 hu p7 a4)
   k341 p4 p8
  have k563:c 41 ≠ 0 → c 15 ≠ 1 → c 44 ≠ 2 → c 52 ≠ 0 → c 47 ≠ 2 → c 42 ≠ 1 → c 28 ≠ 0 → c 12 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k562 hu a0 a1 a3 a4 a5
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k126 hu p1
   let p3:=nn (fun hu=>k456 a7 hu p2 a8)
   let p4:=fun hu=>k243 hu p3
   let p5:=fun hu=>k504 hu a3 a1 p4
   let p6:=nn (fun hu=>k73 a0 p5 hu)
   let p7:=nn (fun hu=>k545 hu a1 p3 a2 a5 a4 a6)
   let p8:=fun hu=>k150 p7 hu
   let p9:=nn (fun hu=>k102 a3 p8 hu)
   k223 p6 p9
  have k564:c 44 = 0 → c 52 ≠ 0 → c 47 ≠ 2 → c 42 ≠ 1 → c 6 = 0 → c 2 = 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k142 a5 hu
   let p1:=fun hu=>k256 hu a0
   let p2:=fun hu=>k231 a5 hu
   let p3:=nn (fun hu=>k58 p1 hu p2)
   let p4:=fun hu=>k276 hu p3
   let p5:=fun hu=>k83 a0 hu
   let p6:=fun hu=>k152 a4 hu
   let p7:=nn (fun hu=>k563 hu p4 p5 a1 a2 a3 p6 p0 a6)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k359 p7 hu
   let p10:=nn (fun hu=>k77 p9 a3 hu)
   let p11:=fun hu=>k355 hu p10
   let p12:=nn (fun hu=>k49 p6 hu p11)
   let p13:=fun hu=>k201 p12 hu
   let p14:=nn (fun hu=>k93 p8 p13 hu)
   let p15:=fun hu=>k74 p7 hu
   let p16:=fun hu=>k382 p14 p15 hu
   let p17:=fun hu=>k237 a5 hu
   let p18:=fun hu=>k82 a0 hu
   let p19:=fun hu=>k509 hu p18 p2
   let p20:=nn (fun hu=>k561 p7 hu a1 a7 p17 p0 p4 p19 a4 p5)
   let p21:=fun hu=>k150 p20 hu
   let p22:=nn (fun hu=>k102 a1 p21 hu)
   let p23:=fun hu=>k139 hu p22
   let p24:=nn (fun hu=>k30 hu p4 p23)
   let p25:=fun hu=>k126 hu p24
   k456 p0 p16 p25 a6
  have k565:c 53 = 2 → c 6 ≠ 0 → c 28 ≠ 2 → c 15 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k194 a4 hu
   let p1:=fun hu=>k74 a4 hu
   let p2:=fun hu=>k382 hu p1 a0
   let p3:=nn (fun hu=>k93 p0 hu p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k49 hu p4 a2)
   let p6:=fun hu=>k268 hu a4
   let p7:=nn (fun hu=>k549 a0 hu a1 p4 a3 p6 p1)
   k316 p5 p7
  have k566:c 50 ≠ 2 → c 10 ≠ 2 → c 29 = 0 → c 29 ≠ 2 → c 54 ≠ 1 → c 55 ≠ 2 → c 6 ≠ 0 → c 17 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k526 a0 a8 hu a3 a4 a6
   let p1:=nn (fun hu=>k110 hu p0 a5)
   let p2:=fun hu=>k203 hu p1
   let p3:=nn (fun hu=>k520 a2 hu p2 a1)
   let p4:=fun hu=>k131 hu p1
   let p5:=nn (fun hu=>k95 p4 hu a0)
   k172 p3 p5
  have k567:c 40 = 1 → c 26 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a1)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k370 hu
   let p4:=fun hu=>k297 hu a0
   let p5:=nn (fun hu=>k2 a2 p4 hu)
   let p6:=fun hu=>k264 p5 hu
   k4 p2 p3 p6
  have k568:c 8 ≠ 0 → c 49 ≠ 2 → c 53 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k420 a1 hu a3 a0)
   let p1:=nn (fun hu=>k398 p0 hu a2)
   let p2:=fun hu=>k145 p1 hu
   let p3:=fun hu=>k372 hu
   let p4:=fun hu=>k194 a3 hu
   let p5:=nn (fun hu=>k93 p4 hu a1)
   let p6:=fun hu=>k119 hu p5
   let p7:=nn (fun hu=>k14 a0 p6 hu)
   let p8:=fun hu=>k279 p7 hu
   k62 p2 p3 p8
  have k569:c 27 = 2 → c 48 ≠ 1 → c 10 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=fun hu=>k293 a2 hu
   let p2:=fun hu=>k365 hu
   let p3:=nn (fun hu=>k26 p1 p2 hu)
   let p4:=fun hu=>k249 p3 hu
   let p5:=nn (fun hu=>k80 p0 hu p4)
   let p6:=fun hu=>k333 hu p5
   let p7:=fun hu=>k170 a0 hu
   let p8:=nn (fun hu=>k67 hu p6 p7)
   let p9:=nn (fun hu=>k378 a2 p0 hu)
   let p10:=fun hu=>k166 p9 hu
   let p11:=nn (fun hu=>k90 hu a1 p10)
   k322 p8 p11
  have k570:c 27 = 0 → c 2 ≠ 2 → c 14 ≠ 0 → c 33 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a1)
   let p2:=fun hu=>k230 p1 hu
   let p3:=nn (fun hu=>k58 a3 p2 hu)
   let p4:=fun hu=>k232 a0 hu
   let p5:=fun hu=>k168 a0 hu
   let p6:=fun hu=>k524 hu a2 p5 a4
   let p7:=fun hu=>k501 hu p6
   let p8:=nn (fun hu=>k86 p4 p7 hu)
   k240 p3 p8
  have k571:c 51 ≠ 2 → c 47 ≠ 1 → c 52 ≠ 2 → c 2 = 1 → c 46 = 2 → c 10 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k442 a5 hu a0)
   let p1:=fun hu=>k118 p0 hu
   let p2:=fun hu=>k183 a5 hu
   let p3:=nn (fun hu=>k98 p2 hu a0)
   let p4:=fun hu=>k317 hu p3
   let p5:=fun hu=>k388 hu a2 p1 p4 a1
   let p6:=fun hu=>k20 a5 hu
   let p7:=nn (fun hu=>k391 a3 a4 p0 p4 hu a1)
   k494 p5 p6 p4 p2 p7
  have k572:c 53 = 2 → c 8 = 0 → c 54 = 2 → c 27 = 0 → c 10 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k20 a4 hu
   let p1:=nn (fun hu=>k381 a1 hu a0)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k232 a3 hu
   let p4:=fun hu=>k209 a4 hu
   let p5:=fun hu=>k168 a3 hu
   let p6:=fun hu=>k524 hu p4 p5 p0
   let p7:=fun hu=>k501 hu p6
   let p8:=nn (fun hu=>k86 p3 p7 hu)
   let p9:=fun hu=>k290 hu a2
   let p10:=nn (fun hu=>k570 a3 p9 p4 hu p0)
   let p11:=fun hu=>k59 p10 hu
   let p12:=nn (fun hu=>k377 p8 hu p11)
   let p13:=fun hu=>k226 p12 hu
   let p14:=nn (fun hu=>k102 hu p2 p13)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k371 hu
   let p17:=fun hu=>k220 hu p12
   let p18:=nn (fun hu=>k21 p16 hu p17)
   let p19:=fun hu=>k307 p18 hu
   let p20:=nn (fun hu=>k88 p15 p19 hu)
   let p21:=fun hu=>k343 hu p20
   let p22:=fun hu=>k235 hu a3
   let p23:=nn (fun hu=>k5 p22 hu p9)
   let p24:=nn (fun hu=>k571 hu p19 p13 p23 p8 a4)
   let p25:=fun hu=>k517 p24 a0 hu p19 p14
   let p26:=fun hu=>k199 hu p20
   let p27:=fun hu=>k74 hu p1
   let p28:=fun hu=>k118 a1 hu
   let p29:=nn (fun hu=>k388 p1 p13 p28 hu p19)
   let p30:=nn (fun hu=>k539 a2 a3 hu p25 p26 p21 p27 p13 p29)
   let p31:=fun hu=>k216 hu p30
   let p32:=fun hu=>k183 a4 hu
   let p33:=nn (fun hu=>k495 p0 p21 hu p31 p32 a0 p26)
   let p34:=fun hu=>k301 p33 hu
   let p35:=nn (fun hu=>k534 p34 hu p25 p21 p29)
   let p36:=fun hu=>k131 hu p30
   let p37:=fun hu=>k356 a3 hu
   let p38:=fun hu=>k267 hu a2
   let p39:=nn (fun hu=>k52 p37 hu p38)
   let p40:=fun hu=>k135 p39 hu
   let p41:=fun hu=>k538 hu p40 p25 p21 p29
   let p42:=nn (fun hu=>k95 p36 hu p41)
   let p43:=fun hu=>k191 hu p42
   let p44:=nn (fun hu=>k35 hu p43 p34)
   k176 p35 p44
  have k573:c 41 = 1 → c 28 = 1 → c 54 = 2 → c 27 = 0 → c 10 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=fun hu=>k232 a3 hu
   let p2:=fun hu=>k209 a4 hu
   let p3:=fun hu=>k168 a3 hu
   let p4:=fun hu=>k20 a4 hu
   let p5:=fun hu=>k524 hu p2 p3 p4
   let p6:=fun hu=>k501 hu p5
   let p7:=nn (fun hu=>k86 p1 p6 hu)
   let p8:=fun hu=>k290 hu a2
   let p9:=nn (fun hu=>k570 a3 p8 p2 hu p4)
   let p10:=fun hu=>k59 p9 hu
   let p11:=nn (fun hu=>k377 p7 hu p10)
   let p12:=fun hu=>k226 p11 hu
   let p13:=nn (fun hu=>k102 hu p0 p12)
   let p14:=fun hu=>k149 hu p13
   let p15:=fun hu=>k371 hu
   let p16:=fun hu=>k220 hu p11
   let p17:=nn (fun hu=>k21 p15 hu p16)
   let p18:=fun hu=>k307 p17 hu
   let p19:=nn (fun hu=>k88 p14 p18 hu)
   let p20:=fun hu=>k199 hu p19
   let p21:=fun hu=>k354 a1 hu
   let p22:=fun hu=>k343 hu p19
   let p23:=nn (fun hu=>k77 hu p21 p22)
   let p24:=fun hu=>k309 hu p23
   let p25:=fun hu=>k533 hu p20 p24
   let p26:=fun hu=>k74 hu a0
   let p27:=nn (fun hu=>k539 a2 a3 hu p25 p20 p22 p26 p12 a1)
   let p28:=fun hu=>k216 hu p27
   let p29:=fun hu=>k153 hu a1
   let p30:=nn (fun hu=>k10 p28 p29 hu)
   let p31:=fun hu=>k301 p30 hu
   let p32:=nn (fun hu=>k534 p31 hu p25 p22 a1)
   let p33:=fun hu=>k131 hu p27
   let p34:=fun hu=>k356 a3 hu
   let p35:=fun hu=>k267 hu a2
   let p36:=nn (fun hu=>k52 p34 hu p35)
   let p37:=fun hu=>k135 p36 hu
   let p38:=fun hu=>k538 hu p37 p25 p22 a1
   let p39:=nn (fun hu=>k95 p33 hu p38)
   let p40:=fun hu=>k191 hu p39
   let p41:=nn (fun hu=>k35 hu p40 p31)
   k176 p32 p41
  have k574:c 8 = 0 → c 54 = 2 → c 27 = 0 → c 10 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a1
   let p1:=fun hu=>k209 a3 hu
   let p2:=fun hu=>k20 a3 hu
   let p3:=nn (fun hu=>k570 a2 p0 p1 hu p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k235 hu a2
   let p6:=nn (fun hu=>k5 p5 hu p0)
   let p7:=fun hu=>k232 a2 hu
   let p8:=fun hu=>k168 a2 hu
   let p9:=fun hu=>k524 hu p1 p8 p2
   let p10:=fun hu=>k501 hu p9
   let p11:=nn (fun hu=>k86 p7 p10 hu)
   let p12:=fun hu=>k572 hu a0 a1 a2 a3
   let p13:=fun hu=>k371 hu
   let p14:=fun hu=>k59 p3 hu
   let p15:=nn (fun hu=>k377 p11 hu p14)
   let p16:=fun hu=>k220 hu p15
   let p17:=nn (fun hu=>k21 p13 hu p16)
   let p18:=fun hu=>k307 p17 hu
   let p19:=nn (fun hu=>k391 p6 p11 a0 hu p12 p18)
   let p20:=fun hu=>k573 hu p19 a1 a2 a3
   let p21:=fun hu=>k141 p6 hu
   let p22:=fun hu=>k389 hu p4 p21 p12
   let p23:=fun hu=>k390 hu p22 a0
   let p24:=nn (fun hu=>k73 hu p20 p23)
   let p25:=fun hu=>k221 p24 hu
   let p26:=fun hu=>k226 p15 hu
   let p27:=nn (fun hu=>k102 p25 hu p26)
   let p28:=fun hu=>k138 hu p27
   let p29:=fun hu=>k268 hu p24
   let p30:=nn (fun hu=>k54 p29 p22 hu)
   let p31:=fun hu=>k161 hu p30
   k30 p4 p28 p31
  have k575:c 41 = 0 → c 31 ≠ 1 → c 15 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k102 p0 hu a3)
   let p2:=fun hu=>k138 hu p1
   let p3:=fun hu=>k268 hu a0
   let p4:=nn (fun hu=>k54 p3 a1 hu)
   let p5:=fun hu=>k161 hu p4
   k30 a2 p2 p5
  have k576:c 6 ≠ 0 → c 50 ≠ 1 → c 39 ≠ 2 → c 42 ≠ 2 → c 27 = 0 → c 27 ≠ 2 → c 46 ≠ 1 → c 28 = 1 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k356 a4 hu
   let p1:=fun hu=>k153 hu a7
   let p2:=nn (fun hu=>k10 a0 p1 hu)
   let p3:=fun hu=>k301 p2 hu
   let p4:=nn (fun hu=>k521 a7 a3 hu a0)
   let p5:=fun hu=>k16 hu p4
   let p6:=fun hu=>k533 hu a2 p5
   let p7:=nn (fun hu=>k534 p3 hu p6 a3 a7)
   let p8:=fun hu=>k296 p7 hu
   let p9:=fun hu=>k18 p4 hu
   let p10:=fun hu=>k51 a7 hu
   let p11:=fun hu=>k305 p4 hu
   let p12:=fun hu=>k532 p7 p9 p10 p11 hu
   let p13:=nn (fun hu=>k71 p8 p12 hu)
   let p14:=fun hu=>k136 hu p13
   let p15:=nn (fun hu=>k52 p0 hu p14)
   let p16:=fun hu=>k320 p15 hu
   let p17:=fun hu=>k168 a4 hu
   let p18:=fun hu=>k232 a4 hu
   let p19:=nn (fun hu=>k86 p18 a6 hu)
   let p20:=fun hu=>k252 hu p19
   let p21:=fun hu=>k538 hu p12 p6 a3 a7
   let p22:=nn (fun hu=>k95 hu a1 p21)
   let p23:=fun hu=>k171 hu p22
   let p24:=nn (fun hu=>k90 p23 p16 hu)
   let p25:=fun hu=>k166 hu p24
   let p26:=nn (fun hu=>k385 hu p16 p17 p20 p25)
   let p27:=fun hu=>k131 p22 hu
   let p28:=fun hu=>k317 a7 hu
   k540 p26 p25 p27 p28
  have k577:c 29 = 1 → c 50 = 0 → c 54 ≠ 2 → c 55 ≠ 0 → c 35 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 1 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k357 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a5)
   let p2:=fun hu=>k320 a0 hu
   let p3:=fun hu=>k171 hu a1
   let p4:=nn (fun hu=>k90 p3 p2 hu)
   let p5:=fun hu=>k166 hu p4
   let p6:=nn (fun hu=>k432 p1 p2 hu a6 p5)
   k540 p6 p5 a3 a7
  have k578:c 26 = 0 → c 54 ≠ 2 → c 28 = 1 → c 2 ≠ 0 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 a2 hu
   let p1:=fun hu=>k50 hu a2
   let p2:=fun hu=>k531 hu p0 a4 p1 a5 a0
   let p3:=nn (fun hu=>k5 a3 hu p2)
   let p4:=fun hu=>k280 a0 hu
   let p5:=nn (fun hu=>k106 p4 hu a1)
   k289 p3 p5
  have k579:c 17 ≠ 2 → c 26 ≠ 0 → c 54 ≠ 2 → c 17 ≠ 0 → c 55 ≠ 0 → c 35 ≠ 2 → c 42 ≠ 2 → c 29 ≠ 0 → c 27 ≠ 2 → c 46 ≠ 1 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k35 a3 hu a0)
   let p1:=fun hu=>k260 p0 hu
   let p2:=nn (fun hu=>k63 hu p1 a5)
   let p3:=nn (fun hu=>k493 a0 hu p2 a1)
   let p4:=fun hu=>k317 a10 hu
   let p5:=fun hu=>k577 hu p3 a2 a4 a5 a8 a9 p4
   let p6:=nn (fun hu=>k52 a7 p5 hu)
   let p7:=nn (fun hu=>k534 a0 hu a5 a6 a10)
   let p8:=nn (fun hu=>k486 p7 hu a1)
   k136 p6 p8
  have k580:c 50 ≠ 1 → c 39 ≠ 2 → c 42 ≠ 2 → c 27 = 0 → c 27 ≠ 2 → c 46 ≠ 1 → c 28 = 1 → c 2 ≠ 0 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k576 hu a0 a1 a2 a3 a4 a5 a6 a8 a9)
   let p1:=fun hu=>k216 p0 hu
   let p2:=fun hu=>k187 p0 hu
   let p3:=fun hu=>k533 hu a1 p2
   let p4:=fun hu=>k539 hu a3 p1 p3 a1 a2 a8 a9 a6
   let p5:=fun hu=>k578 hu p4 a6 a7 a8 a9
   let p6:=fun hu=>k299 p0 hu
   let p7:=fun hu=>k356 a3 hu
   let p8:=nn (fun hu=>k579 hu p5 p4 p6 p1 p3 a2 p7 a4 a5 a6)
   let p9:=fun hu=>k192 p8 hu
   let p10:=fun hu=>k453 hu p5 p4
   let p11:=nn (fun hu=>k559 p9 p10 a0 hu p3 p4)
   let p12:=fun hu=>k92 hu p11
   let p13:=fun hu=>k168 a3 hu
   let p14:=fun hu=>k232 a3 hu
   let p15:=nn (fun hu=>k86 p14 a5 hu)
   let p16:=fun hu=>k252 hu p15
   let p17:=fun hu=>k166 hu p11
   let p18:=nn (fun hu=>k385 hu p12 p13 p16 p17)
   let p19:=fun hu=>k317 a6 hu
   k540 p18 p17 p1 p19
  have k581:c 42 ≠ 2 → c 27 = 0 → c 47 ≠ 1 → c 28 = 1 → c 33 = 0 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 a3 hu
   let p1:=nn (fun hu=>k77 hu p0 a0)
   let p2:=fun hu=>k341 p1 hu
   let p3:=nn (fun hu=>k88 p2 a2 hu)
   let p4:=fun hu=>k199 hu p3
   let p5:=fun hu=>k47 a1 hu
   let p6:=fun hu=>k512 hu a6 a2
   let p7:=fun hu=>k60 a4 hu
   let p8:=fun hu=>k509 hu p6 p7
   let p9:=fun hu=>k229 hu a4
   let p10:=nn (fun hu=>k580 hu p4 a0 a1 p5 p8 a3 p9 a5 a6)
   let p11:=fun hu=>k59 a4 hu
   let p12:=fun hu=>k317 a3 hu
   let p13:=nn (fun hu=>k535 p10 hu p4 p6 p11 a1 a0 a5 p12)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k153 hu a3
   let p16:=nn (fun hu=>k10 p14 p15 hu)
   let p17:=fun hu=>k301 p16 hu
   let p18:=fun hu=>k309 hu p1
   let p19:=fun hu=>k533 hu p4 p18
   let p20:=nn (fun hu=>k534 p17 hu p19 a0 a3)
   let p21:=fun hu=>k191 hu p10
   let p22:=nn (fun hu=>k35 hu p21 p17)
   k176 p20 p22
  have k582:c 42 = 2 → c 47 ≠ 1 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a0 hu
   let p1:=nn (fun hu=>k88 hu a1 p0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k361 hu a0
   let p4:=nn (fun hu=>k73 a2 hu p3)
   let p5:=fun hu=>k222 p4 hu
   k102 p2 p5 a3
  have k583:c 55 = 0 → c 26 ≠ 0 → c 35 ≠ 2 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k153 hu a4
   let p2:=nn (fun hu=>k10 p0 p1 hu)
   let p3:=fun hu=>k301 p2 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=fun hu=>k493 p3 p4 hu a1
   let p6:=nn (fun hu=>k521 a4 a3 hu p0)
   let p7:=fun hu=>k305 p6 hu
   k63 p5 p7 a2
  have k584:c 6 ≠ 0 → c 26 ≠ 0 → c 54 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 1 → c 35 ≠ 2 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k153 hu a7
   let p1:=nn (fun hu=>k10 a0 p0 hu)
   let p2:=fun hu=>k301 p1 hu
   let p3:=nn (fun hu=>k534 p2 hu a5 a6 a7)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k583 hu a1 a5 a6 a7
   let p6:=fun hu=>k453 hu a1 a2
   let p7:=nn (fun hu=>k521 a7 a6 hu a0)
   let p8:=fun hu=>k305 p7 hu
   let p9:=nn (fun hu=>k63 hu p8 a5)
   let p10:=fun hu=>k514 p6 p9 a5 hu a2
   k579 p2 a1 a2 p4 p5 a5 a6 p10 a3 a4 a7
  have k585:c 17 ≠ 2 → c 26 ≠ 0 → c 54 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 1 → c 35 ≠ 2 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k534 a0 hu a5 a6 a7)
   let p1:=fun hu=>k176 p0 hu
   let p2:=fun hu=>k583 hu a1 a5 a6 a7
   let p3:=nn (fun hu=>k579 a0 a1 a2 p1 p2 a5 a6 hu a3 a4 a7)
   let p4:=fun hu=>k453 hu a1 a2
   let p5:=nn (fun hu=>k486 p0 hu a1)
   let p6:=fun hu=>k327 p5 hu
   k437 p3 p4 a2 p6 a5
  have k586:c 47 = 2 → c 33 = 0 → c 15 ≠ 0 → c 42 ≠ 2 → c 27 ≠ 0 → c 28 = 1 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k229 hu a1
   let p1:=fun hu=>k201 a5 hu
   let p2:=fun hu=>k89 hu a0
   let p3:=fun hu=>k528 hu a4 p1 a6 a7 p2
   let p4:=nn (fun hu=>k5 p0 p3 hu)
   let p5:=fun hu=>k317 a5 hu
   let p6:=fun hu=>k50 hu a5
   let p7:=fun hu=>k531 p4 p5 a6 p6 a7 hu
   let p8:=fun hu=>k290 p4 hu
   let p9:=fun hu=>k237 p4 hu
   let p10:=fun hu=>k512 hu a7 p2
   let p11:=fun hu=>k60 a1 hu
   let p12:=fun hu=>k509 hu p10 p11
   let p13:=fun hu=>k199 hu a0
   let p14:=fun hu=>k354 a5 hu
   let p15:=nn (fun hu=>k77 hu p14 a3)
   let p16:=fun hu=>k309 hu p15
   let p17:=fun hu=>k533 hu p13 p16
   let p18:=nn (fun hu=>k585 hu p7 p8 p9 p12 p17 a3 a5)
   let p19:=fun hu=>k192 p18 hu
   let p20:=fun hu=>k453 hu p7 p8
   let p21:=fun hu=>k437 hu p20 p8 p19 p17
   let p22:=nn (fun hu=>k45 a4 hu p9)
   let p23:=fun hu=>k357 p22 hu
   let p24:=nn (fun hu=>k52 p21 p23 hu)
   let p25:=fun hu=>k321 p24 hu
   let p26:=nn (fun hu=>k559 p19 p20 hu p25 p17 p8)
   let p27:=fun hu=>k172 hu p26
   let p28:=nn (fun hu=>k90 hu p27 p25)
   let p29:=fun hu=>k322 hu p28
   let p30:=fun hu=>k238 a1 hu
   let p31:=nn (fun hu=>k86 p30 p12 hu)
   let p32:=fun hu=>k252 hu p31
   let p33:=fun hu=>k583 hu p7 p17 a3 a5
   let p34:=fun hu=>k132 p26 hu
   let p35:=nn (fun hu=>k110 p33 p34 hu)
   let p36:=fun hu=>k205 hu p35
   let p37:=nn (fun hu=>k385 hu p27 p29 p32 p36)
   k540 p37 p36 p33 p5
  have k587:c 50 = 1 → c 55 ≠ 0 → c 17 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k132 a0 hu
   let p4:=nn (fun hu=>k110 a1 p3 hu)
   let p5:=fun hu=>k218 hu p4
   k10 p2 a3 p5
  have k588:c 50 = 0 → c 40 ≠ 1 → c 35 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k180 hu a2
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k143 hu p2
   let p4:=fun hu=>k190 hu a0
   let p5:=fun hu=>k261 hu a2
   let p6:=nn (fun hu=>k35 p4 hu p5)
   let p7:=fun hu=>k177 hu p6
   let p8:=fun hu=>k325 hu a0
   let p9:=nn (fun hu=>k71 p8 a1 hu)
   let p10:=fun hu=>k298 hu p9
   k2 p3 p7 p10
  have k589:c 29 = 1 → c 20 = 2 → c 50 ≠ 1 → c 55 ≠ 0 → c 35 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k135 a0 hu
   let p2:=fun hu=>k588 hu p1 a4
   let p3:=nn (fun hu=>k95 p2 a2 hu)
   let p4:=fun hu=>k173 hu p3
   let p5:=nn (fun hu=>k90 hu p0 p4)
   let p6:=fun hu=>k164 hu p5
   let p7:=fun hu=>k322 hu p5
   let p8:=nn (fun hu=>k524 a1 p6 p7 hu)
   let p9:=fun hu=>k133 p3 hu
   let p10:=nn (fun hu=>k110 a3 hu p9)
   let p11:=fun hu=>k204 hu p10
   let p12:=nn (fun hu=>k27 p6 p11 hu)
   k211 p8 p12
  have k590:c 54 ≠ 2 → c 54 ≠ 0 → c 27 ≠ 0 → c 2 ≠ 2 → c 26 ≠ 0 → c 44 ≠ 2 → c 44 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k106 a1 hu a0)
   let p1:=fun hu=>k289 hu p0
   let p2:=nn (fun hu=>k5 hu p1 a3)
   let p3:=fun hu=>k453 hu a4 a0
   let p4:=nn (fun hu=>k551 p2 hu a0 p3)
   let p5:=nn (fun hu=>k516 a5 a6 p1 a2 hu)
   let p6:=fun hu=>k277 hu p5
   let p7:=nn (fun hu=>k30 a7 hu p6)
   k127 p4 p7
  have k591:c 29 = 0 → c 27 ≠ 0 → c 2 ≠ 2 → c 26 ≠ 0 → c 50 ≠ 1 → c 44 ≠ 2 → c 44 ≠ 0 → c 15 ≠ 0 → c 35 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k265 a0 hu
   let p2:=nn (fun hu=>k590 hu p1 a1 a2 a3 a5 a6 a7)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k369 hu
   let p5:=fun hu=>k180 hu a8
   let p6:=nn (fun hu=>k9 hu p4 p5)
   let p7:=fun hu=>k143 hu p6
   let p8:=fun hu=>k567 hu p3 p7
   let p9:=nn (fun hu=>k71 p0 p8 hu)
   let p10:=fun hu=>k588 hu p8 a8
   let p11:=nn (fun hu=>k95 p10 a4 hu)
   k327 p9 p11
  have k592:c 27 = 2 → c 2 ≠ 2 → c 26 ≠ 0 → c 50 ≠ 1 → c 55 ≠ 0 → c 44 ≠ 2 → c 44 ≠ 0 → c 15 ≠ 0 → c 35 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k81 a6 hu a5)
   let p1:=fun hu=>k257 hu p0
   let p2:=fun hu=>k376 hu a5 p1
   let p3:=fun hu=>k47 hu a0
   let p4:=fun hu=>k591 hu p3 a1 a2 a3 a5 a6 a7 a8
   let p5:=fun hu=>k358 a0 hu
   let p6:=nn (fun hu=>k52 p4 hu p5)
   let p7:=fun hu=>k589 p6 hu a3 a4 a8
   let p8:=nn (fun hu=>k37 p2 hu p7)
   let p9:=fun hu=>k347 p8 hu
   let p10:=fun hu=>k170 a0 hu
   let p11:=nn (fun hu=>k67 hu p9 p10)
   let p12:=fun hu=>k320 p6 hu
   let p13:=fun hu=>k135 p6 hu
   let p14:=fun hu=>k588 hu p13 a8
   let p15:=nn (fun hu=>k95 p14 a3 hu)
   let p16:=fun hu=>k173 hu p15
   let p17:=nn (fun hu=>k90 hu p12 p16)
   k322 p11 p17
  have k593:c 31 ≠ 1 → c 15 ≠ 0 → c 52 ≠ 2 → c 41 ≠ 1 → c 8 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k575 hu a0 a1 a2
   let p1:=fun hu=>k390 hu a0 a4
   k73 p0 a3 p1
  have k594:c 47 ≠ 1 → c 41 ≠ 1 → c 28 ≠ 1 → c 8 = 0 → c 26 ≠ 0 → c 54 ≠ 2 → c 20 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k381 a3 a1 hu
   let p1:=fun hu=>k453 hu a4 a5
   let p2:=fun hu=>k458 hu p0 p1 a2 a6 a3 a7 a5 a0
   let p3:=fun hu=>k457 hu a4 a2 a6 a3 a7 a5 a0
   let p4:=nn (fun hu=>k593 hu p2 p3 a1 a3)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k105 hu p5 p0)
   let p7:=nn (fun hu=>k389 p4 p2 hu p0)
   let p8:=fun hu=>k25 p7 hu
   k448 p6 p8 p1
  have k595:c 47 = 1 → c 9 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a2)
   let p2:=fun hu=>k309 hu p1
   let p3:=nn (fun hu=>k379 a0 hu)
   let p4:=fun hu=>k245 hu p3
   k15 p2 a1 p4
  have k596:c 47 ≠ 1 → c 28 ≠ 1 → c 8 = 0 → c 26 ≠ 0 → c 54 ≠ 2 → c 20 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k594 a0 hu a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k457 hu a3 a1 a5 a2 a6 a4 a0
   let p2:=fun hu=>k118 a2 hu
   k388 p0 p1 p2 a1 a0
  have k597:c 42 ≠ 2 → c 47 = 1 → c 28 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k595 a1 hu a0)
   let p1:=fun hu=>k188 hu p0
   let p2:=nn (fun hu=>k10 a3 p1 hu)
   let p3:=fun hu=>k342 hu a1
   let p4:=nn (fun hu=>k77 hu p3 a0)
   let p5:=fun hu=>k353 hu p4
   let p6:=nn (fun hu=>k49 p5 a2 hu)
   k154 p2 p6
  have k598:c 52 = 0 → c 15 ≠ 1 → c 46 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k81 p0 hu a3)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k137 hu a0
   let p4:=nn (fun hu=>k30 p3 a1 hu)
   let p5:=fun hu=>k277 p4 hu
   let p6:=nn (fun hu=>k58 hu p2 p5)
   let p7:=fun hu=>k377 hu a3 p2
   let p8:=nn (fun hu=>k86 hu a2 p7)
   k238 p6 p8
  have k599:c 12 = 2 → c 2 ≠ 1 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k25 hu a0
   let p1:=fun hu=>k551 hu p0 a3 a2
   let p2:=fun hu=>k142 hu a0
   k5 p1 a1 p2
  have k600:c 47 = 1 → c 15 ≠ 1 → c 52 ≠ 0 → c 12 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k102 a2 p0 hu)
   let p2:=fun hu=>k139 hu p1
   let p3:=nn (fun hu=>k30 hu a1 p2)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k456 a3 hu p4 a4)
   let p6:=fun hu=>k243 hu p5
   let p7:=fun hu=>k504 hu a2 a1 p6
   let p8:=fun hu=>k223 hu p1
   let p9:=nn (fun hu=>k73 hu p7 p8)
   let p10:=fun hu=>k359 p9 hu
   let p11:=fun hu=>k342 hu a0
   let p12:=nn (fun hu=>k77 p10 p11 hu)
   let p13:=fun hu=>k355 hu p12
   let p14:=nn (fun hu=>k565 p5 hu p13 p2 p9)
   let p15:=fun hu=>k194 p9 hu
   let p16:=fun hu=>k382 hu p7 p5
   let p17:=nn (fun hu=>k93 p15 hu p16)
   let p18:=fun hu=>k201 hu p17
   let p19:=nn (fun hu=>k49 hu p18 p13)
   k152 p14 p19
  have k601:c 6 ≠ 0 → c 28 ≠ 1 → c 52 = 1 → c 15 = 0 → c 41 ≠ 1 → c 53 = 2 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k32 a3 hu
   let p1:=fun hu=>k159 a3 hu
   let p2:=nn (fun hu=>k549 a5 hu a0 a1 p0 p1 a4)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k49 p3 a1 hu)
   let p5:=fun hu=>k154 hu p4
   let p6:=nn (fun hu=>k10 a0 hu p5)
   let p7:=fun hu=>k217 p6 hu
   let p8:=fun hu=>k183 hu p2
   let p9:=fun hu=>k206 p2 hu
   let p10:=nn (fun hu=>k110 p9 p7 hu)
   let p11:=fun hu=>k205 hu p10
   let p12:=fun hu=>k383 hu p8 p11
   let p13:=fun hu=>k315 hu a5
   let p14:=nn (fun hu=>k548 hu a7 a6 p7 a3 p12 p11 p13)
   let p15:=nn (fun hu=>k471 a2 a5 p12 a6 p10 hu)
   let p16:=fun hu=>k261 hu p15
   k519 p14 p7 a0 p16
  have k602:c 35 = 2 → c 9 ≠ 0 → c 42 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k15 a1 hu p0)
   let p2:=fun hu=>k310 p1 hu
   let p3:=nn (fun hu=>k77 hu p2 a2)
   let p4:=nn (fun hu=>k533 a0 hu a1)
   let p5:=fun hu=>k199 p4 hu
   let p6:=nn (fun hu=>k88 hu a3 p5)
   k341 p3 p6
  have k603:c 14 ≠ 2 → c 50 ≠ 2 → c 51 ≠ 1 → c 35 ≠ 2 → c 55 ≠ 0 → c 15 = 0 → c 12 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k540 hu a0 a4 a2
   let p1:=fun hu=>k467 hu a7 p0 a8 a0 a1 a3
   let p2:=fun hu=>k466 hu a7 p0 a8 a0 a1 a3
   k470 a5 p1 p2 a6
  have k604:c 50 = 0 → c 51 ≠ 1 → c 35 ≠ 2 → c 55 ≠ 0 → c 15 = 0 → c 12 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k603 hu p0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k437 hu a6 a7 p0 a2
   let p3:=fun hu=>k438 hu a6 a7
   let p4:=nn (fun hu=>k481 a0 p0 hu p2 p3 a2)
   k166 p1 p4
  have k605:c 50 = 2 → c 35 ≠ 2 → c 17 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k35 a2 hu p0)
   let p2:=fun hu=>k327 hu a0
   let p3:=fun hu=>k486 hu p2 a3
   let p4:=fun hu=>k488 hu p3 p0
   let p5:=nn (fun hu=>k63 p4 hu a1)
   k260 p1 p5
  have k606:c 51 ≠ 1 → c 15 = 0 → c 50 ≠ 2 → c 35 ≠ 2 → c 55 ≠ 0 → c 12 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k604 hu a0 a3 a4 a1 a5 a6 a7
   let p1:=nn (fun hu=>k95 p0 hu a2)
   let p2:=fun hu=>k132 p1 hu
   let p3:=nn (fun hu=>k603 hu a2 a0 a3 a4 a1 a5 a6 a7)
   let p4:=fun hu=>k205 p3 hu
   k110 a4 p2 p4
  have k607:c 15 = 0 → c 50 ≠ 2 → c 35 ≠ 2 → c 55 ≠ 0 → c 53 = 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k159 a0 hu
   let p1:=fun hu=>k454 a4 p0 hu
   let p2:=fun hu=>k315 hu a4
   let p3:=nn (fun hu=>k606 hu a0 a1 a2 a3 p2 a5 a6)
   let p4:=fun hu=>k101 p3 hu
   let p5:=fun hu=>k442 hu p1 p4
   let p6:=fun hu=>k207 p3 hu
   let p7:=nn (fun hu=>k110 a3 p6 hu)
   let p8:=fun hu=>k205 hu p7
   let p9:=fun hu=>k383 hu p5 p8
   let p10:=fun hu=>k467 hu a5 p9 a6 p8 a1 a2
   let p11:=fun hu=>k466 hu a5 p9 a6 p8 a1 a2
   k470 a0 p10 p11 p2
  have k608:c 15 = 2 → c 43 ≠ 0 → c 47 ≠ 1 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k466 hu a6 a1 a7 a3 a4 a5
   let p1:=fun hu=>k277 a0 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=nn (fun hu=>k496 hu p3 a3 a4 a6 a1 a7 a5)
   let p5:=fun hu=>k139 a0 hu
   let p6:=fun hu=>k512 hu p5 a2
   k509 p4 p6 p1
  have k609:c 43 ≠ 0 → c 39 ≠ 2 → c 42 ≠ 2 → c 49 ≠ 2 → c 55 = 2 → c 51 ≠ 2 → c 14 ≠ 2 → c 15 ≠ 0 → c 50 ≠ 2 → c 35 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k379 hu a1
   let p1:=fun hu=>k608 hu a0 p0 a6 a8 a9 a10 a11
   let p2:=nn (fun hu=>k30 a7 hu p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=fun hu=>k378 hu a0 a6
   let p5:=fun hu=>k405 hu p4 a5
   let p6:=fun hu=>k420 a3 p3 hu p5
   let p7:=fun hu=>k443 p2 a0 hu a11 a6 a8 a9
   let p8:=fun hu=>k466 hu a10 a0 a11 a6 a8 a9
   let p9:=nn (fun hu=>k397 a7 p6 a2 p7 p8 hu a4 a1)
   let p10:=fun hu=>k377 hu p7 p8
   let p11:=fun hu=>k467 hu a10 a0 a11 a6 a8 a9
   k479 p9 p10 p11 p8
  have k610:c 51 = 1 → c 14 ≠ 2 → c 15 ≠ 0 → c 35 ≠ 2 → c 6 = 0 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k216 a4 hu
   let p2:=fun hu=>k207 a0 hu
   let p3:=nn (fun hu=>k110 p1 p2 hu)
   let p4:=fun hu=>k472 p3 hu
   let p5:=nn (fun hu=>k114 hu p0 p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k63 p6 hu a3)
   let p8:=fun hu=>k305 hu p7
   let p9:=fun hu=>k152 a4 hu
   let p10:=fun hu=>k317 hu a0
   let p11:=nn (fun hu=>k49 p9 p10 hu)
   let p12:=fun hu=>k355 p11 hu
   let p13:=fun hu=>k595 hu p8 p12
   let p14:=fun hu=>k187 a4 hu
   let p15:=nn (fun hu=>k15 p14 p8 hu)
   let p16:=fun hu=>k245 p15 hu
   let p17:=fun hu=>k202 p11 hu
   let p18:=fun hu=>k101 a0 hu
   let p19:=fun hu=>k299 a4 hu
   let p20:=fun hu=>k605 hu a3 p19 a6
   let p21:=fun hu=>k453 hu a6 a5
   let p22:=nn (fun hu=>k609 hu p16 p12 p17 p3 p18 a1 a2 p20 a3 p21 a5)
   let p23:=nn (fun hu=>k383 p22 hu a1)
   let p24:=nn (fun hu=>k442 p23 hu p18)
   let p25:=fun hu=>k393 hu p22
   let p26:=nn (fun hu=>k596 p13 p10 p24 a6 a5 hu p25)
   let p27:=fun hu=>k129 hu p22
   let p28:=fun hu=>k374 hu
   let p29:=nn (fun hu=>k69 p27 p28 hu)
   k336 p26 p29
  have k611:c 14 ≠ 2 → c 51 ≠ 0 → c 35 ≠ 2 → c 6 = 0 → c 53 = 2 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k299 a3 hu
   let p1:=fun hu=>k605 hu a2 p0 a6
   let p2:=fun hu=>k216 a3 hu
   let p3:=fun hu=>k453 hu a6 a5
   let p4:=fun hu=>k607 hu p1 a2 p2 a4 p3 a5
   let p5:=fun hu=>k610 hu a0 p4 a2 a3 a5 a6
   let p6:=fun hu=>k540 hu a0 p2 p5
   let p7:=fun hu=>k187 a3 hu
   let p8:=fun hu=>k367 hu
   let p9:=fun hu=>k511 a4 p6 a5 hu
   let p10:=nn (fun hu=>k114 hu p8 p9)
   let p11:=fun hu=>k157 hu p10
   let p12:=nn (fun hu=>k63 p11 hu a2)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k15 p7 p13 hu)
   let p15:=fun hu=>k245 p14 hu
   let p16:=fun hu=>k379 hu p15
   let p17:=fun hu=>k608 hu p6 p16 a0 p1 a2 p3 a5
   let p18:=nn (fun hu=>k30 p4 hu p17)
   let p19:=fun hu=>k443 p18 p6 hu a5 a0 p1 a2
   let p20:=fun hu=>k466 hu p3 p6 a5 a0 p1 a2
   let p21:=fun hu=>k152 a3 hu
   let p22:=nn (fun hu=>k98 a1 p5 hu)
   let p23:=fun hu=>k318 hu p22
   let p24:=nn (fun hu=>k49 p21 hu p23)
   let p25:=fun hu=>k354 p24 hu
   let p26:=fun hu=>k400 hu p7 p25 p15
   let p27:=nn (fun hu=>k88 p26 p16 hu)
   let p28:=fun hu=>k151 p27 hu
   let p29:=nn (fun hu=>k536 p19 p4 p20 hu p16 p28)
   let p30:=fun hu=>k12 a3 hu
   let p31:=nn (fun hu=>k419 p24 hu p30 p15)
   let p32:=fun hu=>k359 hu p31
   let p33:=fun hu=>k208 p22 hu
   let p34:=nn (fun hu=>k110 p2 hu p33)
   let p35:=fun hu=>k132 hu p34
   let p36:=nn (fun hu=>k559 p1 p3 p35 hu a2 a5)
   let p37:=fun hu=>k92 hu p36
   let p38:=nn (fun hu=>k542 hu p28 p32 a5 p16 a2 p37 p6 a0 p1 p24)
   k87 p29 p38
  have k612:c 14 = 2 → c 50 ≠ 2 → c 35 ≠ 2 → c 55 ≠ 0 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k559 a1 a4 hu p0 a2 a5)
   let p2:=fun hu=>k205 a0 hu
   let p3:=nn (fun hu=>k110 a3 hu p2)
   k132 p1 p3
  have k613:c 35 ≠ 2 → c 6 = 0 → c 53 = 2 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k299 a1 hu
   let p1:=fun hu=>k605 hu a0 p0 a4
   let p2:=fun hu=>k216 a1 hu
   let p3:=fun hu=>k453 hu a4 a3
   let p4:=fun hu=>k607 hu p1 a0 p2 a2 p3 a3
   let p5:=fun hu=>k612 hu p1 a0 p2 p3 a3
   let p6:=nn (fun hu=>k611 p5 hu a0 a1 a2 a3 a4)
   let p7:=fun hu=>k183 hu p6
   let p8:=fun hu=>k383 hu p7 p5
   let p9:=fun hu=>k187 a1 hu
   let p10:=fun hu=>k367 hu
   let p11:=fun hu=>k511 a2 p8 a3 hu
   let p12:=nn (fun hu=>k114 hu p10 p11)
   let p13:=fun hu=>k157 hu p12
   let p14:=nn (fun hu=>k63 p13 hu a0)
   let p15:=fun hu=>k305 hu p14
   let p16:=nn (fun hu=>k15 p9 p15 hu)
   let p17:=fun hu=>k245 p16 hu
   let p18:=fun hu=>k379 hu p17
   let p19:=fun hu=>k608 hu p8 p18 p5 p1 a0 p3 a3
   let p20:=nn (fun hu=>k30 p4 hu p19)
   let p21:=fun hu=>k160 p20 hu
   let p22:=fun hu=>k243 hu a2
   let p23:=nn (fun hu=>k54 hu p21 p22)
   let p24:=fun hu=>k268 p23 hu
   let p25:=fun hu=>k443 p20 p8 hu a3 p5 p1 a0
   let p26:=fun hu=>k396 hu p25 p18
   let p27:=fun hu=>k152 a1 hu
   let p28:=fun hu=>k12 a1 hu
   let p29:=fun hu=>k410 hu p26 p27 p28 p17
   let p30:=nn (fun hu=>k73 p24 p29 hu)
   let p31:=fun hu=>k138 p20 hu
   let p32:=nn (fun hu=>k102 p26 p31 hu)
   k223 p30 p32
  have k614:c 15 = 1 → c 52 ≠ 0 → c 50 = 0 → c 6 = 0 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k102 a1 p0 hu)
   let p2:=fun hu=>k152 a3 hu
   let p3:=fun hu=>k226 hu p1
   let p4:=fun hu=>k127 hu a0
   let p5:=fun hu=>k551 hu p4 a5 a4
   let p6:=fun hu=>k276 a0 hu
   let p7:=fun hu=>k377 hu p3 p6
   let p8:=fun hu=>k479 hu p7 p5 p6
   k556 p1 a3 p2 p3 a2 p5 a4 p8 a5
  have k615:c 15 ≠ 1 → c 47 = 1 → c 46 ≠ 1 → c 12 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k600 a1 a0 hu a3 a4)
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k307 hu a1
   let p3:=nn (fun hu=>k21 p1 p2 hu)
   let p4:=fun hu=>k220 p3 hu
   k598 p0 a0 a2 p4
  have k616:c 47 = 1 → c 42 ≠ 1 → c 35 = 2 → c 50 = 0 → c 44 ≠ 0 → c 15 = 1 → c 28 ≠ 0 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k453 hu a8 a7
   let p1:=nn (fun hu=>k588 a3 hu a2)
   let p2:=fun hu=>k135 hu p1
   let p3:=fun hu=>k89 a0 hu
   let p4:=fun hu=>k546 hu p0 a7 p2 a1 p3 a6 a3
   let p5:=fun hu=>k371 hu
   let p6:=fun hu=>k307 hu a0
   let p7:=nn (fun hu=>k21 p5 p6 hu)
   let p8:=fun hu=>k220 p7 hu
   let p9:=fun hu=>k276 a5 hu
   let p10:=fun hu=>k377 hu p8 p9
   let p11:=nn (fun hu=>k86 hu p4 p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=fun hu=>k127 hu a5
   let p14:=fun hu=>k551 hu p13 a7 p0
   let p15:=fun hu=>k479 hu p10 p14 p9
   let p16:=nn (fun hu=>k45 p12 p15 hu)
   let p17:=fun hu=>k238 hu p11
   let p18:=nn (fun hu=>k58 p17 p9 hu)
   let p19:=fun hu=>k231 hu p18
   let p20:=fun hu=>k96 a3 hu
   let p21:=fun hu=>k131 a3 hu
   let p22:=fun hu=>k31 hu a5
   k592 p16 p19 a8 p20 p21 p8 a4 p22 a2
  have k617:c 29 = 0 → c 27 ≠ 1 → c 44 ≠ 2 → c 44 ≠ 0 → c 15 ≠ 0 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=fun hu=>k356 hu a0
   let p2:=nn (fun hu=>k590 a5 p0 p1 hu a6 a2 a3 a4)
   let p3:=nn (fun hu=>k45 p1 a1 hu)
   k237 p2 p3
  have k618:c 48 = 0 → c 14 ≠ 1 → c 20 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 hu a0
   let p1:=nn (fun hu=>k67 p0 hu a3)
   let p2:=fun hu=>k347 hu p1
   let p3:=fun hu=>k164 hu a0
   let p4:=nn (fun hu=>k27 p3 a1 hu)
   let p5:=fun hu=>k211 hu p4
   let p6:=fun hu=>k524 hu p3 p0 p5
   k37 a2 p2 p6
  have k619:c 48 = 1 → c 29 ≠ 0 → c 27 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k320 hu a0
   let p4:=nn (fun hu=>k52 a1 p3 hu)
   let p5:=fun hu=>k358 hu p4
   k45 p2 a2 p5
  have k620:c 28 = 1 → c 6 ≠ 0 → c 51 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k98 hu p0 a2)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k10 a1 p3 hu)
   let p5:=fun hu=>k218 p4 hu
   k110 p2 a3 p5
  have k621:c 42 ≠ 2 → c 41 ≠ 0 → c 28 ≠ 1 → c 6 ≠ 0 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k597 a0 hu a2 a3
   let p1:=nn (fun hu=>k512 a4 hu p0)
   let p2:=fun hu=>k223 hu p1
   let p3:=nn (fun hu=>k73 a1 hu p2)
   let p4:=fun hu=>k371 hu
   let p5:=fun hu=>k219 hu a4
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k308 p6 hu
   let p8:=nn (fun hu=>k88 hu p0 p7)
   let p9:=fun hu=>k341 hu p8
   let p10:=nn (fun hu=>k77 p9 hu a0)
   k360 p3 p10
  have k622:c 6 ≠ 0 → c 44 = 1 → c 8 ≠ 0 → c 51 ≠ 2 → c 55 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k620 hu a0 a3 a4
   let p1:=fun hu=>k421 hu p0 a2 a3
   let p2:=fun hu=>k420 p1 a5 hu a2
   let p3:=nn (fun hu=>k621 hu p2 p0 a0 a1)
   let p4:=fun hu=>k355 hu p3
   let p5:=nn (fun hu=>k49 hu p0 p4)
   let p6:=fun hu=>k361 hu p3
   let p7:=nn (fun hu=>k73 p2 hu p6)
   let p8:=fun hu=>k195 p7 hu
   k427 p5 p8 a2 a3
  have k623:c 6 = 0 → c 8 ≠ 0 → c 55 ≠ 1 → c 46 = 1 → c 50 ≠ 0 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k367 hu
   let p2:=fun hu=>k216 a0 hu
   let p3:=nn (fun hu=>k110 p2 a2 hu)
   let p4:=fun hu=>k472 p3 hu
   let p5:=nn (fun hu=>k114 hu p1 p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=fun hu=>k133 hu p3
   let p8:=nn (fun hu=>k95 a4 hu p7)
   let p9:=fun hu=>k11 a0 hu
   let p10:=nn (fun hu=>k587 p8 p2 hu p9)
   let p11:=fun hu=>k261 p10 hu
   let p12:=nn (fun hu=>k63 p6 hu p11)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k15 p0 p13 hu)
   let p15:=fun hu=>k613 p11 a0 hu a5 a6
   let p16:=nn (fun hu=>k460 a3 p15 a1 p3 hu)
   k245 p14 p16
  have k624:c 44 ≠ 2 → c 29 = 2 → c 15 = 1 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 hu a1
   let p1:=nn (fun hu=>k452 a2 a0 a4 hu p0 a3)
   let p2:=fun hu=>k53 hu a1
   let p3:=fun hu=>k276 a2 hu
   let p4:=fun hu=>k377 hu a0 p3
   let p5:=fun hu=>k127 hu a2
   let p6:=fun hu=>k453 hu a4 a3
   let p7:=fun hu=>k551 hu p5 a3 p6
   let p8:=fun hu=>k479 hu p4 p7 p3
   let p9:=fun hu=>k476 hu a0 a2 a4 a3
   let p10:=fun hu=>k619 hu p2 p8 p9
   let p11:=fun hu=>k321 a1 hu
   let p12:=nn (fun hu=>k90 hu p10 p11)
   let p13:=fun hu=>k164 hu p12
   let p14:=nn (fun hu=>k45 hu p8 p0)
   let p15:=fun hu=>k168 p14 hu
   let p16:=nn (fun hu=>k524 p1 p13 p15 hu)
   let p17:=fun hu=>k20 hu p16
   let p18:=fun hu=>k185 p16 hu
   let p19:=fun hu=>k405 hu p17 p18
   let p20:=fun hu=>k376 hu a0 p3
   let p21:=nn (fun hu=>k618 p12 hu p20 p9)
   let p22:=fun hu=>k204 p21 hu
   let p23:=fun hu=>k232 p14 hu
   let p24:=nn (fun hu=>k86 p23 hu p4)
   let p25:=fun hu=>k171 p12 hu
   let p26:=fun hu=>k623 hu p19 p22 p24 p25 a3 a4
   let p27:=fun hu=>k620 hu p26 p18 p22
   let p28:=fun hu=>k421 hu p27 p19 p18
   let p29:=fun hu=>k160 a2 hu
   let p30:=fun hu=>k420 p28 p29 hu p19
   let p31:=fun hu=>k622 p26 hu p19 p18 p22 p29
   let p32:=nn (fun hu=>k81 hu p31 a0)
   let p33:=fun hu=>k224 p32 hu
   let p34:=fun hu=>k138 a2 hu
   let p35:=nn (fun hu=>k102 p33 p34 hu)
   let p36:=fun hu=>k223 hu p35
   let p37:=nn (fun hu=>k73 p30 hu p36)
   let p38:=fun hu=>k360 p37 hu
   let p39:=fun hu=>k195 p37 hu
   let p40:=fun hu=>k427 hu p39 p19 p18
   let p41:=nn (fun hu=>k49 p40 p27 hu)
   let p42:=fun hu=>k355 p41 hu
   let p43:=nn (fun hu=>k77 hu p38 p42)
   let p44:=fun hu=>k597 p42 hu p27 p26
   let p45:=fun hu=>k151 hu p35
   let p46:=nn (fun hu=>k88 hu p44 p45)
   k341 p43 p46
  have k625:c 41 = 1 → c 47 ≠ 1 → c 42 ≠ 2 → c 6 ≠ 2 → c 52 ≠ 0 → c 8 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k360 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a2)
   let p2:=fun hu=>k341 p1 hu
   let p3:=fun hu=>k222 a0 hu
   let p4:=nn (fun hu=>k102 a4 p3 hu)
   let p5:=fun hu=>k151 hu p4
   k88 p2 a1 p5
  have k626:c 41 = 2 → c 52 ≠ 0 → c 44 ≠ 2 → c 33 ≠ 1 → c 31 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k102 a1 hu p0)
   let p2:=fun hu=>k270 hu a0
   let p3:=nn (fun hu=>k54 hu a4 p2)
   let p4:=fun hu=>k344 hu p3
   k402 p1 a4 p4 a5 a2 a3
  have k627:c 33 = 2 → c 31 ≠ 1 → c 44 ≠ 1 → c 8 ≠ 0 → c 28 ≠ 1 → c 51 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 hu a4 a3 a5
   let p1:=fun hu=>k420 p0 a1 hu a3
   let p2:=fun hu=>k258 a0 hu
   let p3:=nn (fun hu=>k81 hu a2 p2)
   let p4:=fun hu=>k224 p3 hu
   let p5:=fun hu=>k61 hu a0
   let p6:=fun hu=>k626 hu p4 p2 p5 a1 p0
   let p7:=nn (fun hu=>k73 p1 hu p6)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k427 hu p8 a3 a5
   let p10:=nn (fun hu=>k49 p9 a4 hu)
   let p11:=fun hu=>k355 p10 hu
   let p12:=fun hu=>k597 p11 hu a4 a6
   let p13:=fun hu=>k154 hu p10
   k625 p7 p12 p11 p13 p4 a3 a5
  have k628:c 54 ≠ 2 → c 26 ≠ 0 → c 43 ≠ 0 → c 48 ≠ 1 → c 14 ≠ 2 → c 46 ≠ 1 → c 33 ≠ 2 → c 55 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k513 hu a3 a5 a6 a4 a2 a0)
   let p1:=nn (fun hu=>k547 p0 hu a1 a0 a7 a4)
   let p2:=nn (fun hu=>k519 p1 a7 a8 hu)
   let p3:=fun hu=>k453 hu a1 a0
   let p4:=fun hu=>k97 p1 hu
   let p5:=nn (fun hu=>k437 p0 p3 a0 p4 hu)
   k261 p2 p5
  have k629:c 41 = 1 → c 42 ≠ 0 → c 8 ≠ 0 → c 28 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k427 hu p0 a2 a4
   let p2:=nn (fun hu=>k49 p1 a3 hu)
   let p3:=fun hu=>k360 a0 hu
   let p4:=nn (fun hu=>k77 a1 p3 hu)
   k355 p2 p4
  have k630:c 41 = 2 → c 12 ≠ 0 → c 15 ≠ 1 → c 21 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k444 hu a2 a0 a4
   let p1:=nn (fun hu=>k39 p0 hu a3)
   let p2:=fun hu=>k350 hu p1
   let p3:=nn (fun hu=>k417 a0 a1 a2 a4 hu)
   let p4:=fun hu=>k315 hu p3
   k22 a1 p2 p4
  have k631:c 33 = 1 → c 54 = 2 → c 41 ≠ 0 → c 8 ≠ 0 → c 28 ≠ 1 → c 51 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a0
   let p1:=fun hu=>k290 hu a1
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k276 hu a0
   let p5:=fun hu=>k215 hu a1
   let p6:=fun hu=>k630 hu p3 p4 p5 a3
   let p7:=nn (fun hu=>k73 a2 hu p6)
   let p8:=nn (fun hu=>k629 p7 hu a3 a4 a5)
   let p9:=fun hu=>k78 p8 hu
   let p10:=fun hu=>k597 p9 hu a4 a6
   let p11:=fun hu=>k195 p7 hu
   let p12:=fun hu=>k427 hu p11 a3 a5
   let p13:=nn (fun hu=>k49 p12 a4 hu)
   let p14:=fun hu=>k154 hu p13
   let p15:=nn (fun hu=>k625 p7 p10 p9 p14 hu a3 a5)
   let p16:=fun hu=>k103 p15 hu
   let p17:=fun hu=>k433 hu p4 p7 p16
   let p18:=nn (fun hu=>k39 p17 hu p5)
   let p19:=fun hu=>k350 hu p18
   let p20:=fun hu=>k137 hu p15
   let p21:=nn (fun hu=>k30 p20 p4 hu)
   let p22:=fun hu=>k128 hu p21
   k22 p3 p19 p22
  have k632:c 1 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k4 a0 hu a1)
   k370 p0
  have k633:c 4 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k9 a0 hu a1)
   k369 p0
  have k634:c 7 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k13 hu a0 a1)
   k373 p0
  have k635:c 11 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k21 hu a0 a1)
   k371 p0
  have k636:c 32 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k57 a0 hu a1)
   k375 p0
  have k637:c 34 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k62 a0 hu a1)
   k372 p0
  have k638:c 36 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k66 a0 hu a1)
   k366 p0
  have k639:c 38 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k69 a0 hu a1)
   k374 p0
  have k640:c 45 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k85 a0 hu a1)
   k362 p0
  have k641:c 56 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k114 a0 hu a1)
   k367 p0
  have k642:c 55 = 2 → c 55 ≠ 0 → c 6 ≠ 1 → c 9 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k472 a0 hu
   let p1:=nn (fun hu=>k641 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k428 a4 a0 hu)
   let p4:=fun hu=>k245 hu p3
   let p5:=nn (fun hu=>k15 a3 hu p4)
   let p6:=fun hu=>k305 p5 hu
   let p7:=nn (fun hu=>k63 p2 p6 hu)
   let p8:=fun hu=>k261 hu p7
   let p9:=fun hu=>k587 hu a1 p8 a2
   let p10:=fun hu=>k133 hu a0
   let p11:=nn (fun hu=>k95 hu p9 p10)
   let p12:=fun hu=>k282 hu a4
   let p13:=fun hu=>k180 hu p7
   let p14:=nn (fun hu=>k633 hu p13)
   let p15:=fun hu=>k143 hu p14
   let p16:=fun hu=>k567 hu p12 p15
   k588 p11 p16 p7
  have k643:c 50 = 2 → c 40 ≠ 1 → c 35 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k605 a0 a2 a3 hu)
   let p1:=fun hu=>k327 hu a0
   let p2:=nn (fun hu=>k71 hu a1 p1)
   k121 p0 p2
  have k644:c 44 = 2 → c 14 ≠ 2 → c 48 ≠ 1 → c 52 ≠ 2 → c 47 ≠ 1 → c 41 ≠ 0 → c 6 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k216 a6 hu
   let p1:=fun hu=>k11 a6 hu
   let p2:=fun hu=>k187 a6 hu
   let p3:=fun hu=>k642 hu p0 p1 p2 a7
   let p4:=nn (fun hu=>k110 p0 hu p3)
   let p5:=fun hu=>k207 hu p4
   let p6:=fun hu=>k540 hu a1 p0 p5
   let p7:=fun hu=>k84 hu a0
   let p8:=fun hu=>k258 hu a0
   let p9:=fun hu=>k509 hu p7 p8
   let p10:=fun hu=>k432 hu a2 p6 p9 a1
   let p11:=fun hu=>k290 hu a7
   let p12:=nn (fun hu=>k426 a0 hu p10 p11)
   let p13:=fun hu=>k230 hu p12
   let p14:=nn (fun hu=>k5 hu p13 p11)
   let p15:=fun hu=>k152 a6 hu
   let p16:=fun hu=>k215 hu a7
   let p17:=nn (fun hu=>k530 p11 p10 p5 hu a5 p15 a3 a4 p16)
   let p18:=fun hu=>k195 hu p17
   let p19:=nn (fun hu=>k73 a5 p18 hu)
   let p20:=fun hu=>k276 hu p12
   let p21:=fun hu=>k204 hu p4
   let p22:=nn (fun hu=>k27 hu p21 a1)
   let p23:=fun hu=>k209 hu p22
   let p24:=fun hu=>k201 hu p17
   let p25:=nn (fun hu=>k49 p15 p24 hu)
   let p26:=fun hu=>k318 p25 hu
   let p27:=fun hu=>k405 hu p23 p26
   let p28:=nn (fun hu=>k630 p19 hu p20 p16 p27)
   k140 p14 p28
  have k645:c 8 = 0 → c 10 ≠ 0 → c 49 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k93 p0 hu a2)
   let p2:=fun hu=>k201 hu p1
   let p3:=nn (fun hu=>k405 a0 a1 hu)
   let p4:=fun hu=>k318 hu p3
   k49 a3 p2 p4
  have k646:c 29 = 1 → c 41 = 2 → c 15 ≠ 1 → c 52 ≠ 2 → c 35 ≠ 2 → c 47 ≠ 1 → c 41 ≠ 0 → c 6 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k512 hu a3 a5
   let p1:=fun hu=>k216 a7 hu
   let p2:=fun hu=>k11 a7 hu
   let p3:=fun hu=>k187 a7 hu
   let p4:=fun hu=>k642 hu p1 p2 p3 a8
   let p5:=nn (fun hu=>k110 p1 hu p4)
   let p6:=fun hu=>k132 hu p5
   let p7:=fun hu=>k135 a0 hu
   let p8:=fun hu=>k299 a7 hu
   let p9:=fun hu=>k643 hu p7 a4 p8
   let p10:=nn (fun hu=>k95 hu p6 p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k320 a0 hu
   let p13:=nn (fun hu=>k90 p11 p12 hu)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k644 hu p14 p12 a3 a5 a6 a7 a8
   let p16:=nn (fun hu=>k81 hu p0 p15)
   let p17:=fun hu=>k256 hu p16
   let p18:=fun hu=>k215 hu a8
   let p19:=fun hu=>k204 hu p5
   let p20:=nn (fun hu=>k27 hu p19 p14)
   let p21:=fun hu=>k209 hu p20
   let p22:=fun hu=>k196 a1 hu
   let p23:=fun hu=>k152 a7 hu
   let p24:=fun hu=>k645 hu p21 p22 p23
   let p25:=nn (fun hu=>k630 a1 hu a2 p18 p24)
   let p26:=fun hu=>k140 hu p25
   let p27:=fun hu=>k290 hu a8
   let p28:=nn (fun hu=>k5 p26 hu p27)
   let p29:=fun hu=>k230 p28 hu
   let p30:=fun hu=>k126 p25 hu
   let p31:=nn (fun hu=>k30 p30 a2 hu)
   let p32:=fun hu=>k277 p31 hu
   k58 p17 p29 p32
  have k647:c 52 ≠ 0 → c 52 ≠ 2 → c 39 ≠ 2 → c 41 ≠ 0 → c 6 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k102 a0 hu a1)
   let p1:=fun hu=>k222 hu p0
   let p2:=nn (fun hu=>k73 a3 p1 hu)
   let p3:=fun hu=>k138 hu p0
   let p4:=fun hu=>k215 hu a5
   let p5:=fun hu=>k216 a4 hu
   let p6:=fun hu=>k428 a5 hu a2
   let p7:=nn (fun hu=>k110 p5 hu p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=fun hu=>k152 a4 hu
   let p10:=fun hu=>k290 hu a5
   let p11:=fun hu=>k187 a4 hu
   let p12:=fun hu=>k533 hu a2 p11
   let p13:=fun hu=>k150 hu p0
   let p14:=fun hu=>k646 hu p2 p3 a1 p12 p13 a3 a4 a5
   let p15:=fun hu=>k267 hu a5
   let p16:=nn (fun hu=>k52 hu p14 p15)
   let p17:=fun hu=>k356 hu p16
   let p18:=nn (fun hu=>k530 p10 p17 p8 hu a3 p9 a1 p13 p4)
   let p19:=fun hu=>k201 hu p18
   let p20:=nn (fun hu=>k49 p9 p19 hu)
   let p21:=fun hu=>k318 p20 hu
   let p22:=nn (fun hu=>k98 hu p8 p21)
   let p23:=fun hu=>k337 hu p22
   let p24:=nn (fun hu=>k630 p2 hu p3 p4 p23)
   let p25:=fun hu=>k140 hu p24
   let p26:=nn (fun hu=>k5 p25 hu p10)
   let p27:=fun hu=>k230 p26 hu
   let p28:=fun hu=>k126 p24 hu
   let p29:=nn (fun hu=>k30 p28 p3 hu)
   let p30:=fun hu=>k277 p29 hu
   let p31:=nn (fun hu=>k58 hu p27 p30)
   let p32:=fun hu=>k426 hu p27 p17 p10
   let p33:=nn (fun hu=>k536 p32 p28 p27 hu p13 a1)
   k238 p31 p33
  have k648:c 33 = 1 → c 54 = 2 → c 41 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=fun hu=>k290 hu a1
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k276 hu a0
   let p4:=fun hu=>k215 hu a1
   let p5:=nn (fun hu=>k630 a2 hu p3 p4 a3)
   k140 p2 p5
  have k649:c 54 = 2 → c 39 ≠ 2 → c 41 = 2 → c 8 ≠ 0 → c 6 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 a4 hu
   let p1:=fun hu=>k428 a0 hu a1
   let p2:=nn (fun hu=>k110 p0 hu p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k223 a2 hu
   let p5:=fun hu=>k75 hu a2
   let p6:=nn (fun hu=>k647 hu p4 a1 p5 a4 a0)
   let p7:=fun hu=>k379 hu a1
   let p8:=nn (fun hu=>k396 p6 hu p7)
   let p9:=fun hu=>k648 hu a0 a2 a3
   let p10:=fun hu=>k290 hu a0
   let p11:=nn (fun hu=>k426 p8 p9 hu p10)
   let p12:=fun hu=>k356 p11 hu
   let p13:=fun hu=>k267 hu a0
   let p14:=nn (fun hu=>k52 p12 hu p13)
   let p15:=fun hu=>k135 p14 hu
   let p16:=fun hu=>k187 a4 hu
   let p17:=fun hu=>k533 hu a1 p16
   let p18:=fun hu=>k299 a4 hu
   let p19:=fun hu=>k643 hu p15 p17 p18
   let p20:=nn (fun hu=>k95 hu p3 p19)
   let p21:=fun hu=>k171 hu p20
   let p22:=fun hu=>k320 p14 hu
   let p23:=fun hu=>k204 hu p2
   let p24:=fun hu=>k235 hu p11
   let p25:=nn (fun hu=>k5 p24 hu p10)
   let p26:=fun hu=>k168 p11 hu
   let p27:=nn (fun hu=>k537 hu p8 p23 p25 p13 p26)
   let p28:=fun hu=>k166 p27 hu
   k90 p21 p22 p28
  have k650:c 54 = 0 → c 39 ≠ 2 → c 41 = 2 → c 8 ≠ 0 → c 6 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 a2 hu
   let p1:=fun hu=>k379 hu a1
   let p2:=fun hu=>k512 hu p0 p1
   let p3:=fun hu=>k75 hu a2
   let p4:=fun hu=>k187 a4 hu
   let p5:=fun hu=>k533 hu a1 p4
   let p6:=fun hu=>k108 a0 hu
   let p7:=fun hu=>k280 hu a0
   let p8:=fun hu=>k613 p5 a4 hu p6 p7
   let p9:=fun hu=>k423 hu p3 a3 p8
   let p10:=fun hu=>k270 hu a2
   let p11:=nn (fun hu=>k54 hu p9 p10)
   let p12:=fun hu=>k159 hu p11
   let p13:=fun hu=>k299 a4 hu
   let p14:=fun hu=>k605 hu p5 p13 p7
   let p15:=fun hu=>k216 a4 hu
   let p16:=fun hu=>k213 hu a0
   let p17:=fun hu=>k612 hu p14 p5 p15 p16 p6
   let p18:=fun hu=>k610 hu p17 p12 p5 a4 p6 p7
   let p19:=fun hu=>k540 hu p17 p15 p18
   let p20:=fun hu=>k608 hu p19 p1 p17 p14 p5 p16 p6
   let p21:=nn (fun hu=>k30 p12 hu p20)
   let p22:=fun hu=>k443 p21 p19 hu p6 p17 p14 p5
   let p23:=nn (fun hu=>k81 hu p2 p22)
   let p24:=fun hu=>k276 p21 hu
   let p25:=fun hu=>k196 a2 hu
   let p26:=nn (fun hu=>k626 a2 hu p22 p24 p9 p25)
   k224 p23 p26
  have k651:c 39 ≠ 2 → c 6 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → c 41 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k379 hu a0
   let p1:=fun hu=>k396 hu a2 p0
   let p2:=fun hu=>k223 a4 hu
   let p3:=nn (fun hu=>k102 p1 hu p2)
   let p4:=fun hu=>k138 hu p3
   let p5:=fun hu=>k187 a1 hu
   let p6:=fun hu=>k533 hu a0 p5
   let p7:=fun hu=>k463 a4 hu a5 p1
   let p8:=fun hu=>k438 hu p7 a3
   let p9:=fun hu=>k613 p6 a1 hu a3 p8
   let p10:=nn (fun hu=>k417 a4 hu p4 a5 p9)
   let p11:=fun hu=>k299 a1 hu
   let p12:=fun hu=>k605 hu p6 p11 p8
   let p13:=fun hu=>k216 a1 hu
   let p14:=fun hu=>k612 hu p12 p6 p13 p7 a3
   let p15:=fun hu=>k557 hu p14 a0 p1 p13
   let p16:=fun hu=>k608 hu p15 p0 p14 p12 p6 p7 a3
   let p17:=nn (fun hu=>k30 hu p4 p16)
   k126 p10 p17
  have k652:c 50 = 0 → c 26 ≠ 0 → c 52 = 0 → c 47 = 1 → c 35 = 2 → c 42 ≠ 1 → c 47 ≠ 2 → c 28 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k224 hu a2
   let p1:=fun hu=>k616 a3 a5 a4 a0 p0 hu a7 a9 a1
   let p2:=fun hu=>k453 hu a1 a9
   let p3:=nn (fun hu=>k588 a0 hu a4)
   let p4:=fun hu=>k135 hu p3
   let p5:=fun hu=>k546 hu p2 a9 p4 a5 a6 a7 a0
   k598 a2 p1 p5 a8
  have k653:c 46 = 1 → c 48 = 1 → c 26 ≠ 0 → c 44 ≠ 0 → c 15 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k501 a0 hu)
   let p1:=fun hu=>k233 hu a0
   let p2:=fun hu=>k617 hu p1 a5 a3 a4 a6 a2
   let p3:=nn (fun hu=>k619 a1 p2 p1 hu)
   k348 p0 p3
  have k654:c 48 = 1 → c 26 ≠ 0 → c 52 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a0
   let p1:=fun hu=>k224 hu a2
   let p2:=fun hu=>k137 hu a2
   let p3:=fun hu=>k653 hu a0 a1 p1 p2 a3 a4
   let p4:=nn (fun hu=>k598 a2 hu p3 a3)
   let p5:=fun hu=>k624 a3 hu p4 a4 a1
   let p6:=nn (fun hu=>k52 hu p0 p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=nn (fun hu=>k81 p1 hu a3)
   let p9:=fun hu=>k257 hu p8
   let p10:=fun hu=>k377 hu a3 p9
   let p11:=nn (fun hu=>k86 hu p3 p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=nn (fun hu=>k590 a4 p7 p12 hu a1 a3 p1 p2)
   let p14:=fun hu=>k238 hu p11
   let p15:=nn (fun hu=>k58 p14 p9 hu)
   k231 p13 p15
  have k655:c 6 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → c 41 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k651 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k292 p0 hu
   let p2:=nn (fun hu=>k641 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k187 a0 hu
   let p5:=fun hu=>k245 hu p0
   let p6:=nn (fun hu=>k15 p4 hu p5)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k63 p3 p7 hu)
   let p9:=fun hu=>k361 a3 hu
   let p10:=nn (fun hu=>k602 p8 p4 p9 hu)
   let p11:=fun hu=>k150 p10 hu
   let p12:=fun hu=>k223 a3 hu
   let p13:=nn (fun hu=>k102 hu p11 p12)
   let p14:=fun hu=>k180 hu p8
   let p15:=nn (fun hu=>k633 hu p14)
   let p16:=fun hu=>k143 hu p15
   let p17:=fun hu=>k299 a0 hu
   let p18:=fun hu=>k261 hu p8
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k177 hu p19
   let p21:=nn (fun hu=>k2 p16 p20 hu)
   let p22:=fun hu=>k264 p21 hu
   let p23:=nn (fun hu=>k632 hu p22)
   let p24:=fun hu=>k155 p23 hu
   let p25:=fun hu=>k654 hu p24 p13 a1 a2
   let p26:=fun hu=>k310 p6 hu
   let p27:=fun hu=>k199 p0 hu
   let p28:=fun hu=>k152 a0 hu
   let p29:=fun hu=>k652 hu p24 p13 p10 p8 p26 p27 p28 a1 a2
   let p30:=fun hu=>k216 a0 hu
   let p31:=fun hu=>k11 a0 hu
   let p32:=fun hu=>k587 hu p30 p18 p31
   let p33:=nn (fun hu=>k95 p29 p32 hu)
   let p34:=fun hu=>k173 hu p33
   let p35:=nn (fun hu=>k90 hu p25 p34)
   let p36:=fun hu=>k133 p33 hu
   let p37:=nn (fun hu=>k110 p30 hu p36)
   let p38:=fun hu=>k204 hu p37
   let p39:=fun hu=>k224 hu p13
   let p40:=nn (fun hu=>k81 p39 hu a1)
   let p41:=fun hu=>k257 hu p40
   let p42:=fun hu=>k376 hu a1 p41
   let p43:=nn (fun hu=>k618 p35 p38 p42 hu)
   let p44:=fun hu=>k348 hu p43
   let p45:=fun hu=>k170 hu p43
   let p46:=fun hu=>k452 hu a1 p24 p44 p45 a2
   let p47:=fun hu=>k501 hu p44
   k598 p13 p46 p47 a1
  have k656:c 48 = 0 → c 46 = 1 → c 26 ≠ 0 → c 20 ≠ 0 → c 44 = 1 → c 47 = 1 → c 41 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k501 a1 hu)
   let p1:=fun hu=>k164 hu a0
   let p2:=fun hu=>k322 hu a0
   let p3:=nn (fun hu=>k524 p0 p1 p2 hu)
   let p4:=fun hu=>k20 hu p3
   let p5:=fun hu=>k185 p3 hu
   let p6:=fun hu=>k405 hu p4 p5
   let p7:=fun hu=>k348 p0 hu
   let p8:=nn (fun hu=>k618 a0 hu a3 p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=fun hu=>k171 a0 hu
   let p11:=fun hu=>k623 hu p6 p9 a1 p10 a7 a2
   let p12:=nn (fun hu=>k622 p11 a4 p6 p5 p9 hu)
   let p13:=fun hu=>k269 p12 hu
   let p14:=fun hu=>k620 hu p11 p5 p9
   let p15:=nn (fun hu=>k621 hu a6 p14 p11 a4)
   let p16:=fun hu=>k361 hu p15
   k73 a6 p13 p16
  have k657:c 51 = 2 → c 55 ≠ 1 → c 10 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k110 hu a1 p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k19 a2 hu p3)
   let p5:=fun hu=>k210 p4 hu
   k27 p2 p5 a3
  have k658:c 42 = 2 → c 28 ≠ 1 → c 8 ≠ 0 → c 51 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k78 hu a0
   let p1:=fun hu=>k629 hu p0 a2 a1 a3
   let p2:=fun hu=>k361 hu a0
   k73 a4 p1 p2
  have k659:c 6 ≠ 0 → c 54 ≠ 1 → c 10 ≠ 0 → c 29 ≠ 2 → c 50 ≠ 2 → c 14 ≠ 2 → c 47 = 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k379 a6 hu)
   let p1:=fun hu=>k292 p0 hu
   let p2:=nn (fun hu=>k641 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k526 a4 p3 hu a3 a1 a0
   let p5:=fun hu=>k657 hu p4 a2 a5
   let p6:=fun hu=>k620 hu a0 p5 p4
   let p7:=fun hu=>k405 hu a2 p5
   let p8:=fun hu=>k658 hu p6 p7 p5 a7
   k597 p8 a6 p6 a0
  have k660:c 46 = 1 → c 26 ≠ 0 → c 52 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k233 hu a0
   let p1:=fun hu=>k224 hu a2
   let p2:=fun hu=>k137 hu a2
   let p3:=fun hu=>k617 hu p0 a3 p1 p2 a4 a1
   let p4:=fun hu=>k239 hu a0
   let p5:=fun hu=>k376 hu a3 p4
   let p6:=nn (fun hu=>k81 p1 hu a3)
   let p7:=nn (fun hu=>k396 a2 a3 hu)
   let p8:=fun hu=>k221 hu a2
   let p9:=fun hu=>k656 hu a0 a1 p5 p6 p7 p8 a4
   let p10:=fun hu=>k653 a0 hu a1 p1 p2 a3 a4
   let p11:=nn (fun hu=>k90 p9 p10 hu)
   let p12:=fun hu=>k321 hu p11
   let p13:=nn (fun hu=>k52 p3 hu p12)
   let p14:=nn (fun hu=>k501 a0 hu)
   let p15:=fun hu=>k266 p13 hu
   let p16:=fun hu=>k336 p14 hu
   let p17:=nn (fun hu=>k639 hu p16)
   let p18:=fun hu=>k129 p17 hu
   let p19:=fun hu=>k166 hu p11
   let p20:=fun hu=>k378 hu p18 p19
   let p21:=fun hu=>k173 p11 hu
   let p22:=nn (fun hu=>k659 hu p15 p20 p12 p21 p19 p7 p8)
   let p23:=fun hu=>k216 p22 hu
   let p24:=nn (fun hu=>k379 p7 hu)
   let p25:=fun hu=>k292 p24 hu
   let p26:=nn (fun hu=>k641 hu p25)
   let p27:=fun hu=>k157 hu p26
   let p28:=fun hu=>k187 p22 hu
   let p29:=fun hu=>k245 hu p24
   let p30:=nn (fun hu=>k15 p28 hu p29)
   let p31:=fun hu=>k305 p30 hu
   let p32:=nn (fun hu=>k63 p27 p31 hu)
   let p33:=fun hu=>k261 hu p32
   let p34:=fun hu=>k11 p22 hu
   let p35:=fun hu=>k587 hu p23 p33 p34
   k589 p13 p14 p35 p23 p32
  have k661:c 6 = 0 → c 27 = 2 → c 2 ≠ 2 → c 26 ≠ 0 → c 52 = 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=nn (fun hu=>k396 a4 a5 hu)
   let p2:=nn (fun hu=>k379 p1 hu)
   let p3:=fun hu=>k292 p2 hu
   let p4:=nn (fun hu=>k641 hu p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k187 a0 hu
   let p7:=fun hu=>k245 hu p2
   let p8:=nn (fun hu=>k15 p6 hu p7)
   let p9:=fun hu=>k305 p8 hu
   let p10:=nn (fun hu=>k63 p5 p9 hu)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k11 a0 hu
   let p13:=fun hu=>k587 hu p0 p11 p12
   let p14:=fun hu=>k224 hu a4
   let p15:=fun hu=>k137 hu a4
   k592 a1 a2 a3 p13 p0 a5 p14 p15 p10
  have k662:c 14 = 2 → c 37 ≠ 2 → c 48 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k29 hu a0
   let p1:=fun hu=>k618 hu p0 a3 a1
   let p2:=fun hu=>k166 a0 hu
   k90 p1 a2 p2
  have k663:c 26 ≠ 0 → c 52 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k660 hu a0 a1 a2 a3
   let p1:=fun hu=>k224 hu a1
   let p2:=nn (fun hu=>k81 p1 hu a2)
   let p3:=fun hu=>k257 hu p2
   let p4:=fun hu=>k377 hu a2 p3
   let p5:=nn (fun hu=>k86 hu p0 p4)
   let p6:=fun hu=>k232 hu p5
   let p7:=nn (fun hu=>k598 a1 hu p0 a2)
   let p8:=fun hu=>k127 hu p7
   let p9:=fun hu=>k453 hu a0 a3
   let p10:=fun hu=>k551 hu p8 a3 p9
   let p11:=fun hu=>k479 hu p4 p10 p3
   let p12:=nn (fun hu=>k45 p6 p11 hu)
   let p13:=fun hu=>k238 hu p5
   let p14:=nn (fun hu=>k58 p13 p3 hu)
   let p15:=fun hu=>k231 hu p14
   let p16:=fun hu=>k661 hu p12 p15 a0 a1 a2
   let p17:=fun hu=>k654 hu a0 a1 a2 a3
   let p18:=fun hu=>k569 p12 p17 hu
   let p19:=fun hu=>k393 p12 hu
   let p20:=fun hu=>k137 hu a1
   let p21:=nn (fun hu=>k590 a3 hu p6 p15 a0 a2 p1 p20)
   let p22:=fun hu=>k107 p21 hu
   let p23:=fun hu=>k624 a2 hu p7 a3 a0
   let p24:=fun hu=>k476 hu a2 p7 a0 a3
   let p25:=fun hu=>k376 hu a2 p3
   let p26:=fun hu=>k662 hu p24 p17 p25
   let p27:=nn (fun hu=>k396 a1 a2 hu)
   let p28:=fun hu=>k221 hu a1
   let p29:=nn (fun hu=>k659 p16 p22 p18 p23 hu p26 p27 p28)
   let p30:=fun hu=>k173 hu p29
   let p31:=nn (fun hu=>k90 hu p17 p30)
   let p32:=fun hu=>k322 hu p31
   let p33:=nn (fun hu=>k385 p19 p17 p32 hu p26)
   let p34:=fun hu=>k164 hu p31
   let p35:=nn (fun hu=>k524 p33 p34 p32 hu)
   let p36:=fun hu=>k185 p35 hu
   let p37:=fun hu=>k405 hu p18 p36
   let p38:=nn (fun hu=>k618 p31 hu p25 p24)
   let p39:=fun hu=>k204 p38 hu
   let p40:=fun hu=>k160 p7 hu
   k622 p16 p2 p37 p36 p39 p40
  have k664:c 29 = 2 → c 48 ≠ 1 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=nn (fun hu=>k71 a2 hu p0)
   let p2:=nn (fun hu=>k567 p1 a3 hu)
   let p3:=fun hu=>k176 p2 hu
   let p4:=nn (fun hu=>k446 a0 a2 a1 hu)
   let p5:=fun hu=>k192 hu p4
   let p6:=nn (fun hu=>k35 p3 hu p5)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k143 p2 hu
   let p9:=nn (fun hu=>k633 p8 hu)
   let p10:=fun hu=>k180 p9 hu
   k63 a4 p7 p10
  have k665:c 10 = 2 → c 55 ≠ 1 → c 6 ≠ 0 → c 31 ≠ 1 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k20 hu a0
   let p1:=fun hu=>k185 a0 hu
   let p2:=fun hu=>k405 hu p0 p1
   k622 a2 a4 p2 p1 a1 a3
  have k666:c 35 = 1 → c 29 = 0 → c 48 ≠ 1 → c 31 ≠ 1 → c 14 ≠ 2 → c 9 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a5)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k319 a1 hu
   let p4:=nn (fun hu=>k90 p3 a2 hu)
   let p5:=fun hu=>k173 p4 hu
   let p6:=fun hu=>k260 hu a0
   let p7:=fun hu=>k474 hu p5 p6 p2
   let p8:=fun hu=>k665 hu p7 p2 a3 a6
   let p9:=nn (fun hu=>k520 a1 a2 hu p8)
   let p10:=fun hu=>k209 hu p9
   let p11:=fun hu=>k657 hu p7 p10 a4
   let p12:=fun hu=>k405 hu p10 p11
   k622 p2 a6 p12 p11 p7 a3
  have k667:c 48 ≠ 1 → c 31 ≠ 1 → c 14 ≠ 2 → c 29 ≠ 1 → c 0 ≠ 2 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → c 9 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k664 hu a0 a5 a6 a7
   let p1:=nn (fun hu=>k52 hu a3 p0)
   let p2:=fun hu=>k666 hu p1 a0 a1 a2 a8 a9
   let p3:=nn (fun hu=>k63 a7 p2 hu)
   let p4:=fun hu=>k180 hu p3
   let p5:=nn (fun hu=>k633 hu p4)
   let p6:=fun hu=>k143 hu p5
   let p7:=nn (fun hu=>k2 p6 hu a4)
   let p8:=fun hu=>k177 p7 hu
   let p9:=fun hu=>k261 hu p3
   let p10:=nn (fun hu=>k35 hu p8 p9)
   let p11:=fun hu=>k299 hu p10
   let p12:=fun hu=>k567 hu a6 p6
   let p13:=fun hu=>k588 hu p12 p3
   let p14:=fun hu=>k319 p1 hu
   let p15:=nn (fun hu=>k90 p14 a0 hu)
   let p16:=fun hu=>k173 p15 hu
   let p17:=nn (fun hu=>k95 p13 hu p16)
   let p18:=fun hu=>k132 p17 hu
   let p19:=fun hu=>k665 hu p18 p11 a1 a9
   let p20:=nn (fun hu=>k520 p1 a0 hu p19)
   let p21:=fun hu=>k209 hu p20
   let p22:=fun hu=>k657 hu p18 p21 a2
   let p23:=fun hu=>k405 hu p21 p22
   k622 p11 a9 p23 p22 p18 a1
  have k668:c 17 ≠ 1 → c 17 ≠ 0 → c 50 ≠ 2 → c 10 ≠ 0 → c 31 ≠ 1 → c 14 ≠ 2 → c 35 ≠ 0 → c 9 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k35 a1 a0 hu)
   let p1:=fun hu=>k261 p0 hu
   let p2:=nn (fun hu=>k63 a6 hu p1)
   let p3:=fun hu=>k305 hu p2
   let p4:=nn (fun hu=>k15 hu p3 a7)
   let p5:=fun hu=>k187 hu p4
   let p6:=fun hu=>k474 hu a2 a0 p5
   let p7:=fun hu=>k657 hu p6 a3 a5
   let p8:=fun hu=>k405 hu a3 p7
   k622 p5 a8 p8 p7 p6 a4
  have k669:c 17 = 1 → c 0 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k260 a0 hu
   let p4:=nn (fun hu=>k63 a2 p3 hu)
   let p5:=fun hu=>k180 hu p4
   k633 p2 p5
  have k670:c 50 ≠ 2 → c 10 ≠ 0 → c 50 ≠ 1 → c 31 ≠ 1 → c 14 ≠ 2 → c 17 ≠ 1 → c 35 ≠ 0 → c 9 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k95 hu a2 a0)
   let p1:=fun hu=>k190 hu p0
   k668 a5 p1 a0 a1 a3 a4 a6 a7 a8
  have k671:c 50 = 2 → c 17 ≠ 1 → c 40 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k71 a2 hu p0)
   let p2:=fun hu=>k192 hu a0
   let p3:=nn (fun hu=>k35 hu a1 p2)
   let p4:=fun hu=>k176 hu p3
   k567 p1 a3 p4
  have k672:c 31 ≠ 1 → c 10 ≠ 0 → c 14 ≠ 2 → c 29 ≠ 1 → c 0 ≠ 2 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → c 9 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k669 hu a4 a7
   let p1:=fun hu=>k671 hu p0 a5 a6
   let p2:=nn (fun hu=>k667 hu a0 a2 a3 a4 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k172 p2 hu
   k670 p1 a1 p3 a0 a2 p0 a7 a8 a9
  have k673:c 10 ≠ 0 → c 14 ≠ 2 → c 53 ≠ 2 → c 29 ≠ 1 → c 0 ≠ 2 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → c 9 ≠ 2 → c 42 ≠ 1 → c 44 = 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k672 hu a0 a1 a3 a4 a5 a6 a7 a8 a10)
   let p1:=nn (fun hu=>k423 p0 a11 hu a2)
   let p2:=fun hu=>k269 p0 hu
   let p3:=nn (fun hu=>k73 a11 p2 hu)
   let p4:=fun hu=>k196 p3 hu
   let p5:=nn (fun hu=>k645 p1 a0 p4 hu)
   let p6:=fun hu=>k361 p3 hu
   let p7:=nn (fun hu=>k77 hu a9 p6)
   k353 p5 p7
  have k674:c 14 ≠ 2 → c 41 ≠ 0 → c 53 ≠ 2 → c 29 ≠ 1 → c 0 ≠ 2 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → c 9 ≠ 2 → c 42 ≠ 1 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k673 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a1)
   let p1:=fun hu=>k209 p0 hu
   let p2:=nn (fun hu=>k27 p1 hu a0)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k20 p0 hu
   let p5:=fun hu=>k520 hu p3 p1 p4
   let p6:=fun hu=>k669 hu a4 a7
   let p7:=fun hu=>k671 hu p6 a5 a6
   let p8:=fun hu=>k446 hu a5 p3 p7
   k52 p5 a3 p8
  have k675:c 48 ≠ 1 → c 10 ≠ 2 → c 14 ≠ 0 → c 29 ≠ 1 → c 40 ≠ 0 → c 26 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k520 hu a0 a2 a1
   let p1:=fun hu=>k664 hu a0 a4 a5 a6
   k52 p0 a3 p1
  have k676:c 52 = 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k663 hu a0 a1 a2)
   let p2:=nn (fun hu=>k438 p1 hu a2)
   let p3:=fun hu=>k273 p2 hu
   let p4:=nn (fun hu=>k640 p3 hu)
   let p5:=fun hu=>k125 p4 hu
   let p6:=fun hu=>k280 p1 hu
   let p7:=nn (fun hu=>k106 p6 hu a2)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k155 hu p1
   let p10:=nn (fun hu=>k632 p9 hu)
   let p11:=fun hu=>k264 hu p10
   let p12:=fun hu=>k121 p1 hu
   let p13:=fun hu=>k44 p1 hu
   let p14:=nn (fun hu=>k396 a0 a1 hu)
   let p15:=nn (fun hu=>k379 p14 hu)
   let p16:=fun hu=>k292 p15 hu
   let p17:=nn (fun hu=>k641 hu p16)
   let p18:=fun hu=>k157 hu p17
   let p19:=fun hu=>k245 hu p15
   let p20:=fun hu=>k342 hu p14
   let p21:=fun hu=>k224 hu a0
   let p22:=nn (fun hu=>k81 p21 hu a1)
   let p23:=nn (fun hu=>k674 hu p0 p5 p8 p11 p12 p13 p18 p19 p20 p22)
   let p24:=fun hu=>k211 hu p23
   let p25:=fun hu=>k28 hu p23
   let p26:=nn (fun hu=>k675 hu p24 p25 p8 p12 p13 p18)
   let p27:=fun hu=>k172 p26 hu
   let p28:=fun hu=>k669 hu p11 p18
   let p29:=fun hu=>k671 hu p28 p12 p13
   let p30:=nn (fun hu=>k95 hu p27 p29)
   let p31:=fun hu=>k131 p30 hu
   let p32:=fun hu=>k205 p23 hu
   let p33:=nn (fun hu=>k110 p31 hu p32)
   let p34:=nn (fun hu=>k474 p33 p29 p28 hu)
   let p35:=fun hu=>k187 p34 hu
   let p36:=fun hu=>k190 hu p30
   let p37:=nn (fun hu=>k35 p36 p28 hu)
   let p38:=fun hu=>k261 p37 hu
   let p39:=nn (fun hu=>k63 p18 hu p38)
   let p40:=fun hu=>k305 hu p39
   k15 p35 p40 p19
  have k677:c 52 = 2 → c 41 ≠ 1 → c 39 ≠ 2 → c 28 ≠ 0 → c 6 ≠ 2 → c 51 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k379 hu a2
   let p1:=fun hu=>k151 hu a0
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=fun hu=>k419 hu p3 a4 a2
   let p5:=nn (fun hu=>k49 a3 p4 hu)
   let p6:=fun hu=>k202 p5 hu
   let p7:=fun hu=>k223 hu a0
   let p8:=nn (fun hu=>k73 hu a1 p7)
   let p9:=nn (fun hu=>k568 hu p6 a6 p8)
   let p10:=nn (fun hu=>k645 p9 hu p6 a3)
   let p11:=fun hu=>k318 p5 hu
   let p12:=nn (fun hu=>k98 hu a5 p11)
   k183 p10 p12
  have k678:c 26 = 0 → c 14 = 2 → c 35 ≠ 0 → c 52 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k211 hu a1
   let p1:=fun hu=>k28 hu a1
   let p2:=fun hu=>k280 a0 hu
   let p3:=nn (fun hu=>k106 p2 hu a4)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k121 a0 hu
   let p6:=fun hu=>k44 a0 hu
   let p7:=nn (fun hu=>k675 hu p0 p1 p4 p5 p6 a2)
   let p8:=fun hu=>k172 p7 hu
   let p9:=fun hu=>k155 hu a0
   let p10:=nn (fun hu=>k632 p9 hu)
   let p11:=fun hu=>k264 hu p10
   let p12:=fun hu=>k669 hu p11 a2
   let p13:=fun hu=>k671 hu p12 p5 p6
   let p14:=nn (fun hu=>k95 hu p8 p13)
   let p15:=fun hu=>k131 p14 hu
   let p16:=fun hu=>k205 a1 hu
   let p17:=nn (fun hu=>k110 p15 hu p16)
   let p18:=nn (fun hu=>k474 p17 p13 p12 hu)
   let p19:=fun hu=>k152 p18 hu
   let p20:=fun hu=>k190 hu p14
   let p21:=nn (fun hu=>k35 p20 p12 hu)
   let p22:=fun hu=>k301 hu p21
   let p23:=fun hu=>k187 p18 hu
   let p24:=fun hu=>k261 p21 hu
   let p25:=nn (fun hu=>k63 a2 hu p24)
   let p26:=fun hu=>k305 hu p25
   let p27:=nn (fun hu=>k15 p23 p26 hu)
   let p28:=fun hu=>k245 p27 hu
   let p29:=fun hu=>k410 hu a3 p19 p22 p28
   let p30:=nn (fun hu=>k438 a0 hu a4)
   let p31:=fun hu=>k207 hu p17
   let p32:=fun hu=>k273 p30 hu
   let p33:=nn (fun hu=>k640 p32 hu)
   let p34:=fun hu=>k125 p33 hu
   let p35:=fun hu=>k677 hu p29 p28 p19 p22 p31 p34
   let p36:=nn (fun hu=>k102 a3 hu p35)
   let p37:=fun hu=>k138 hu p36
   let p38:=fun hu=>k515 hu p30 p31 p19 p37
   let p39:=nn (fun hu=>k73 hu p29 p38)
   let p40:=fun hu=>k359 p39 hu
   let p41:=fun hu=>k419 hu p40 p22 p28
   let p42:=nn (fun hu=>k49 p19 p41 hu)
   let p43:=fun hu=>k202 p42 hu
   let p44:=nn (fun hu=>k568 hu p43 p34 p39)
   let p45:=nn (fun hu=>k645 p44 hu p43 p19)
   let p46:=fun hu=>k318 p42 hu
   let p47:=nn (fun hu=>k98 hu p31 p46)
   k183 p45 p47
  have k679:c 27 = 2 → c 20 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=nn (fun hu=>k67 a2 hu p0)
   let p2:=fun hu=>k393 a0 hu
   k384 p1 p2 a1
  have k680:c 12 ≠ 2 → c 15 ≠ 1 → c 12 ≠ 1 → c 53 ≠ 2 → c 31 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k22 hu a2 a0)
   let p1:=fun hu=>k126 p0 hu
   let p2:=nn (fun hu=>k30 p1 a1 hu)
   let p3:=fun hu=>k389 hu p1 a2 a3
   let p4:=nn (fun hu=>k54 a4 p3 hu)
   k161 p2 p4
  have k681:c 37 ≠ 0 → c 12 ≠ 1 → c 53 ≠ 2 → c 31 ≠ 0 → c 26 ≠ 0 → c 10 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k524 hu a6 a0 a5
   let p1:=fun hu=>k679 hu p0 a0
   let p2:=fun hu=>k452 hu a7 a4 p0 p1 a8
   let p3:=fun hu=>k453 hu a4 a8
   let p4:=nn (fun hu=>k680 hu p2 a1 a2 a3 p3)
   let p5:=fun hu=>k142 hu p4
   let p6:=fun hu=>k128 p4 hu
   let p7:=nn (fun hu=>k30 hu p2 p6)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k570 hu p5 a6 p8 a5
   let p10:=nn (fun hu=>k599 p4 hu p3 a8)
   let p11:=fun hu=>k236 p10 hu
   k45 p9 p11 p1
  have k682:c 21 = 1 → c 53 ≠ 2 → c 31 ≠ 0 → c 26 ≠ 0 → c 10 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k681 hu p0 a1 a2 a3 a4 a6 a7 a8)
   let p2:=fun hu=>k322 p1 hu
   let p3:=nn (fun hu=>k90 p2 hu a5)
   let p4:=fun hu=>k214 a0 hu
   let p5:=nn (fun hu=>k106 hu p4 a8)
   let p6:=fun hu=>k265 hu p5
   let p7:=fun hu=>k68 p1 hu
   let p8:=nn (fun hu=>k619 p3 p6 hu p7)
   let p9:=fun hu=>k236 hu p8
   let p10:=fun hu=>k40 hu a0
   let p11:=fun hu=>k599 hu p9 p10 a8
   let p12:=fun hu=>k320 hu p3
   let p13:=nn (fun hu=>k52 p6 p12 hu)
   let p14:=fun hu=>k624 a7 p13 hu a8 a3
   k680 p11 p14 p0 a1 a2 p10
  have k683:c 53 ≠ 2 → c 31 ≠ 0 → c 26 ≠ 0 → c 10 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k453 hu a2 a7
   let p1:=fun hu=>k682 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=fun hu=>k351 hu p2
   let p4:=nn (fun hu=>k456 p3 a0 hu p0)
   let p5:=fun hu=>k23 p4 hu
   let p6:=nn (fun hu=>k681 hu p5 a0 a1 a2 a3 a5 a6 a7)
   let p7:=fun hu=>k322 p6 hu
   let p8:=nn (fun hu=>k90 p7 hu a4)
   let p9:=nn (fun hu=>k680 p3 hu p5 a0 a1 p0)
   let p10:=fun hu=>k276 p9 hu
   let p11:=fun hu=>k377 hu a6 p10
   let p12:=fun hu=>k140 hu p4
   let p13:=fun hu=>k479 hu p11 p12 p10
   let p14:=fun hu=>k68 p6 hu
   let p15:=nn (fun hu=>k619 p8 hu p13 p14)
   let p16:=fun hu=>k265 p15 hu
   let p17:=fun hu=>k168 hu p6
   let p18:=nn (fun hu=>k45 p17 p13 hu)
   let p19:=fun hu=>k237 hu p18
   let p20:=nn (fun hu=>k5 p12 hu p19)
   let p21:=fun hu=>k289 p20 hu
   k106 p16 p21 a7
  have k684:c 41 = 0 → c 9 = 2 → c 26 ≠ 0 → c 10 ≠ 2 → c 55 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=fun hu=>k359 a0 hu
   let p2:=fun hu=>k189 hu a1
   let p3:=fun hu=>k245 a1 hu
   let p4:=fun hu=>k419 hu p1 p2 p3
   let p5:=fun hu=>k268 hu a0
   let p6:=nn (fun hu=>k683 hu p5 a2 a3 a5 a6 a7 a8)
   let p7:=nn (fun hu=>k494 p0 a3 p4 hu p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k306 a1 hu
   let p10:=fun hu=>k613 p9 hu p6 a8 a2
   let p11:=nn (fun hu=>k10 p10 hu p2)
   let p12:=fun hu=>k217 p11 hu
   k110 p8 p12 a4
  have k685:c 53 = 2 → c 9 = 2 → c 26 ≠ 0 → c 10 ≠ 2 → c 55 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k311 a1 hu
   let p1:=fun hu=>k189 hu a1
   let p2:=fun hu=>k306 a1 hu
   let p3:=fun hu=>k613 p2 hu a0 a5 a2
   let p4:=fun hu=>k245 a1 hu
   let p5:=nn (fun hu=>k495 a3 p0 p1 p3 hu a0 p4)
   let p6:=nn (fun hu=>k10 p3 hu p1)
   let p7:=fun hu=>k217 p6 hu
   let p8:=nn (fun hu=>k110 hu p7 a4)
   k206 p5 p8
  have k686:c 41 = 2 → c 51 ≠ 0 → c 28 ≠ 1 → c 31 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k390 a0 a3 hu
   let p1:=nn (fun hu=>k483 hu p0 a1 a4)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k49 hu a2 p2)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k339 hu p1
   let p6:=nn (fun hu=>k14 p0 hu p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k196 a0 hu
   k93 p4 p7 p8
  have k687:c 41 = 1 → c 9 = 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k17 hu a1
   let p1:=fun hu=>k360 a0 hu
   let p2:=fun hu=>k245 a1 hu
   let p3:=fun hu=>k400 hu p0 p1 p2
   let p4:=fun hu=>k379 hu p2
   let p5:=nn (fun hu=>k88 p3 p4 hu)
   let p6:=fun hu=>k222 a0 hu
   let p7:=nn (fun hu=>k102 a2 p6 hu)
   k151 p5 p7
  have k688:c 9 = 2 → c 26 ≠ 0 → c 10 ≠ 2 → c 55 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k684 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p1:=fun hu=>k245 a0 hu
   let p2:=fun hu=>k379 hu p1
   let p3:=fun hu=>k396 hu a6 p2
   let p4:=fun hu=>k687 hu a0 p3
   let p5:=nn (fun hu=>k73 p0 p4 hu)
   let p6:=fun hu=>k685 hu a0 a1 a2 a3 a7
   let p7:=nn (fun hu=>k683 p6 hu a1 a2 a4 a5 a6 a7)
   let p8:=fun hu=>k55 p7 hu
   let p9:=fun hu=>k390 p5 p8 hu
   let p10:=fun hu=>k655 hu a6 a7 p5 p9
   let p11:=fun hu=>k189 hu a0
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=nn (fun hu=>k686 p5 hu p13 p8 a2)
   let p15:=fun hu=>k217 p12 hu
   let p16:=nn (fun hu=>k110 hu p15 a3)
   k206 p14 p16
  have k689:c 6 = 0 → c 47 ≠ 1 → c 42 ≠ 2 → c 26 ≠ 0 → c 14 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k602 hu p0 a2 a1
   let p2:=fun hu=>k299 a0 hu
   let p3:=fun hu=>k605 hu p1 p2 a3
   let p4:=fun hu=>k216 a0 hu
   let p5:=fun hu=>k453 hu a3 a5
   k612 a4 p3 p1 p4 p5 a5
  have k690:c 9 ≠ 1 → c 55 = 1 → c 6 ≠ 0 → c 41 = 2 → c 41 ≠ 1 → c 42 ≠ 2 → c 26 ≠ 0 → c 10 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k521 hu a5 a0 a2
   let p1:=nn (fun hu=>k490 a1 a2 hu a0 a5)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k494 a4 a7 p0 p2 hu
   let p4:=nn (fun hu=>k683 p3 hu a6 a7 a8 a9 a10 a11)
   let p5:=nn (fun hu=>k686 a3 p2 p0 hu a7)
   k55 p4 p5
  have k691:c 9 = 1 → c 47 ≠ 1 → c 42 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=fun hu=>k16 hu a0
   let p2:=fun hu=>k602 hu p1 a2 a1
   k63 a3 p0 p2
  have k692:c 41 ≠ 1 → c 41 ≠ 0 → c 42 ≠ 2 → c 14 = 2 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k211 hu a3
   let p1:=fun hu=>k676 hu a5 a6
   let p2:=nn (fun hu=>k73 a1 a0 hu)
   let p3:=fun hu=>k223 p2 hu
   let p4:=nn (fun hu=>k102 p1 hu p3)
   let p5:=fun hu=>k150 hu p4
   let p6:=fun hu=>k691 hu p5 a2 a4
   let p7:=fun hu=>k678 hu a3 a4 p1 a6
   let p8:=fun hu=>k689 hu p5 a2 p7 a3 a6
   let p9:=fun hu=>k521 hu a2 p6 p8
   let p10:=fun hu=>k166 a3 hu
   let p11:=fun hu=>k28 hu a3
   let p12:=fun hu=>k690 p6 hu p8 p2 a0 a2 p7 p0 p10 p11 a5 a6
   let p13:=fun hu=>k205 a3 hu
   let p14:=nn (fun hu=>k110 hu p12 p13)
   let p15:=fun hu=>k206 hu p14
   let p16:=fun hu=>k494 a0 p0 p9 p15 hu
   let p17:=nn (fun hu=>k683 p16 hu p7 p0 p10 p11 a5 a6)
   let p18:=nn (fun hu=>k686 p2 p15 p9 hu p0)
   k55 p17 p18
  have k693:c 15 = 1 → c 26 ≠ 0 → c 14 = 2 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k127 hu a0
   let p1:=fun hu=>k453 hu a1 a4
   let p2:=fun hu=>k551 hu p0 a4 p1
   let p3:=fun hu=>k476 hu a3 a0 a1 a4
   let p4:=fun hu=>k276 a0 hu
   let p5:=fun hu=>k376 hu a3 p4
   let p6:=nn (fun hu=>k662 a2 p3 hu p5)
   let p7:=fun hu=>k377 hu a3 p4
   let p8:=fun hu=>k479 hu p7 p2 p4
   let p9:=nn (fun hu=>k619 p6 hu p8 p3)
   let p10:=fun hu=>k265 p9 hu
   let p11:=nn (fun hu=>k106 p10 hu a4)
   let p12:=fun hu=>k289 hu p11
   let p13:=fun hu=>k323 hu p6
   let p14:=nn (fun hu=>k67 hu p13 p3)
   let p15:=fun hu=>k168 hu p14
   let p16:=nn (fun hu=>k45 p15 p8 hu)
   let p17:=fun hu=>k237 hu p16
   k5 p2 p12 p17
  have k694:c 31 = 2 → c 26 ≠ 0 → c 10 ≠ 2 → c 48 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=fun hu=>k56 hu a0
   k683 p0 p1 a1 a2 a3 a4 a5 a6
  have k695:c 42 ≠ 2 → c 14 = 2 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k676 hu a3 a4
   let p1:=fun hu=>k678 hu a1 a2 p0 a4
   let p2:=fun hu=>k693 hu p1 a1 a3 a4
   let p3:=fun hu=>k211 hu a1
   let p4:=fun hu=>k166 a1 hu
   let p5:=fun hu=>k28 hu a1
   let p6:=fun hu=>k694 hu p1 p3 p4 p5 a3 a4
   let p7:=fun hu=>k504 hu p0 p2 p6
   let p8:=nn (fun hu=>k692 p7 hu a0 a1 a2 a3 a4)
   let p9:=fun hu=>k359 p8 hu
   let p10:=nn (fun hu=>k77 p9 hu a0)
   let p11:=fun hu=>k354 hu p10
   let p12:=fun hu=>k268 hu p8
   let p13:=nn (fun hu=>k683 hu p12 p1 p3 p4 p5 a3 a4)
   let p14:=nn (fun hu=>k494 p7 p3 p11 hu p13)
   let p15:=fun hu=>k206 p14 hu
   let p16:=fun hu=>k342 p10 hu
   let p17:=fun hu=>k689 hu p16 a0 p1 a1 a4
   let p18:=fun hu=>k100 p14 hu
   let p19:=fun hu=>k310 hu p10
   let p20:=fun hu=>k490 hu p17 p18 p19 a0
   let p21:=fun hu=>k205 a1 hu
   k110 p15 p20 p21
  have k696:c 14 = 2 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k676 hu a2 a3
   let p1:=fun hu=>k678 hu a0 a1 p0 a3
   let p2:=fun hu=>k693 hu p1 a0 a2 a3
   let p3:=fun hu=>k211 hu a0
   let p4:=fun hu=>k166 a0 hu
   let p5:=fun hu=>k28 hu a0
   let p6:=fun hu=>k694 hu p1 p3 p4 p5 a2 a3
   let p7:=fun hu=>k504 hu p0 p2 p6
   let p8:=nn (fun hu=>k695 hu a0 a1 a2 a3)
   let p9:=fun hu=>k361 hu p8
   let p10:=nn (fun hu=>k73 hu p7 p9)
   let p11:=fun hu=>k268 hu p10
   let p12:=nn (fun hu=>k683 hu p11 p1 p3 p4 p5 a2 a3)
   let p13:=fun hu=>k315 hu p12
   let p14:=fun hu=>k453 hu p1 a3
   let p15:=fun hu=>k600 hu p2 p0 p13 p14
   let p16:=fun hu=>k79 hu p8
   let p17:=fun hu=>k343 p8 hu
   let p18:=nn (fun hu=>k545 p15 p2 p12 a2 p16 p17 hu)
   let p19:=fun hu=>k194 p10 hu
   let p20:=fun hu=>k382 hu p7 p12
   let p21:=nn (fun hu=>k93 p19 hu p20)
   let p22:=fun hu=>k201 hu p21
   let p23:=nn (fun hu=>k494 p7 p3 p22 hu p12)
   k316 p18 p23
  have k697:c 53 = 2 → c 15 ≠ 1 → c 43 = 0 → c 51 ≠ 0 → c 10 ≠ 2 → c 41 ≠ 1 → c 21 ≠ 0 → c 14 ≠ 2 → c 35 ≠ 0 → c 52 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k383 a2 hu a7)
   let p1:=fun hu=>k381 hu a5 a0
   let p2:=nn (fun hu=>k442 p0 p1 hu)
   let p3:=fun hu=>k101 hu p2
   let p4:=nn (fun hu=>k540 a2 a7 hu p3)
   let p5:=fun hu=>k216 hu p4
   let p6:=nn (fun hu=>k502 a5 p5 a3 a4 hu a0)
   let p7:=fun hu=>k315 hu a0
   let p8:=fun hu=>k600 hu a1 a9 p7 a6
   let p9:=nn (fun hu=>k494 a5 a4 hu a3 a0)
   let p10:=fun hu=>k354 p9 hu
   let p11:=fun hu=>k50 hu p9
   let p12:=nn (fun hu=>k545 p8 a1 a0 a10 p10 hu p11)
   let p13:=fun hu=>k343 hu p12
   k691 p6 p8 p13 a8
  have k698:c 48 ≠ 2 → c 14 ≠ 0 → c 10 ≠ 2 → c 41 ≠ 1 → c 26 ≠ 0 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k696 hu a5 a6 a7
   let p1:=nn (fun hu=>k27 a1 hu p0)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k90 hu p2 a0)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k524 hu a1 p4 a2
   let p6:=fun hu=>k210 hu p1
   let p7:=nn (fun hu=>k19 hu p6 a2)
   let p8:=nn (fun hu=>k378 p7 hu p0)
   let p9:=fun hu=>k393 hu p8
   let p10:=fun hu=>k452 hu a6 a4 p5 p9 a7
   let p11:=fun hu=>k183 p7 hu
   let p12:=fun hu=>k453 hu a4 a7
   let p13:=fun hu=>k676 hu a6 a7
   let p14:=fun hu=>k697 hu p10 p8 p11 a2 a3 p12 p0 a5 p13 a6
   let p15:=nn (fun hu=>k683 p14 hu a4 a2 a0 a1 a6 a7)
   let p16:=fun hu=>k268 p15 hu
   let p17:=nn (fun hu=>k73 p16 a3 hu)
   let p18:=fun hu=>k55 p15 hu
   let p19:=nn (fun hu=>k686 p17 p11 hu p18 a2)
   let p20:=fun hu=>k361 p17 hu
   let p21:=fun hu=>k694 hu a4 a2 a0 a1 a6 a7
   let p22:=nn (fun hu=>k416 p18 p21 hu p10 p14)
   let p23:=fun hu=>k24 p22 hu
   let p24:=fun hu=>k600 hu p10 p13 p23 p12
   let p25:=fun hu=>k691 hu p24 p20 a5
   let p26:=fun hu=>k390 p17 p18 hu
   let p27:=fun hu=>k655 hu a6 a7 p17 p26
   k521 p19 p20 p25 p27
  have k699:c 14 ≠ 0 → c 10 ≠ 2 → c 41 ≠ 1 → c 26 ≠ 0 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k698 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k92 hu p0
   let p2:=fun hu=>k520 hu p1 a0 a1
   let p3:=fun hu=>k321 hu p0
   let p4:=nn (fun hu=>k52 p2 hu p3)
   let p5:=fun hu=>k357 hu p4
   let p6:=fun hu=>k696 hu a4 a5 a6
   let p7:=nn (fun hu=>k27 a0 hu p6)
   let p8:=fun hu=>k210 hu p7
   let p9:=nn (fun hu=>k19 hu p8 a1)
   let p10:=nn (fun hu=>k378 p9 hu p6)
   let p11:=fun hu=>k393 hu p10
   let p12:=nn (fun hu=>k45 hu p5 p11)
   let p13:=fun hu=>k168 p12 hu
   let p14:=fun hu=>k324 hu p0
   let p15:=nn (fun hu=>k67 p13 hu p14)
   let p16:=fun hu=>k347 hu p15
   let p17:=fun hu=>k524 hu a0 p13 a1
   let p18:=nn (fun hu=>k37 hu p16 p17)
   let p19:=nn (fun hu=>k376 p18 a5 hu)
   let p20:=fun hu=>k230 hu p19
   let p21:=fun hu=>k453 hu a3 a6
   let p22:=fun hu=>k599 hu p20 p21 a6
   let p23:=fun hu=>k452 hu a5 a3 p17 p11 a6
   let p24:=fun hu=>k183 p9 hu
   let p25:=fun hu=>k676 hu a5 a6
   let p26:=fun hu=>k697 hu p23 p10 p24 a1 a2 p21 p6 a4 p25 a5
   let p27:=nn (fun hu=>k456 p22 p26 hu p21)
   let p28:=fun hu=>k23 p27 hu
   let p29:=nn (fun hu=>k680 p22 p23 p28 p26 hu p21)
   let p30:=fun hu=>k268 p29 hu
   let p31:=nn (fun hu=>k73 p30 a2 hu)
   let p32:=fun hu=>k600 hu p23 p25 p22 p21
   let p33:=fun hu=>k126 p27 hu
   let p34:=nn (fun hu=>k30 p33 p23 hu)
   let p35:=fun hu=>k139 p34 hu
   let p36:=fun hu=>k582 hu p32 p30 p35
   let p37:=fun hu=>k691 hu p32 p36 a4
   let p38:=fun hu=>k204 p7 hu
   let p39:=fun hu=>k450 p26 p21 p3 p10 p25 hu p32
   let p40:=nn (fun hu=>k110 hu p38 p39)
   let p41:=fun hu=>k216 hu p40
   let p42:=fun hu=>k521 hu p36 p37 p41
   let p43:=fun hu=>k448 hu p22 p21
   let p44:=nn (fun hu=>k105 p43 hu p26)
   let p45:=fun hu=>k242 hu p44
   k686 p31 p24 p42 p45 a1
  have k700:c 28 = 1 → c 9 ≠ 1 → c 42 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k521 a0 a2 a1 hu)
   let p1:=fun hu=>k354 a0 hu
   let p2:=nn (fun hu=>k77 hu p1 a2)
   let p3:=fun hu=>k359 hu p2
   let p4:=nn (fun hu=>k73 p3 a4 hu)
   let p5:=fun hu=>k196 p4 hu
   let p6:=fun hu=>k50 hu a0
   let p7:=fun hu=>k645 hu a3 p5 p6
   k655 p0 a5 a6 p4 p7
  have k701:c 14 ≠ 0 → c 10 ≠ 2 → c 41 ≠ 1 → c 35 ≠ 0 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k696 hu a3 a4 a5
   let p1:=nn (fun hu=>k27 a0 hu p0)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k699 a0 a1 a2 hu a3 a4 a5)
   let p4:=fun hu=>k121 p3 hu
   let p5:=fun hu=>k44 p3 hu
   let p6:=nn (fun hu=>k675 p2 a1 a0 hu p4 p5 a3)
   let p7:=fun hu=>k280 p3 hu
   let p8:=nn (fun hu=>k106 p7 hu a5)
   k266 p6 p8
  have k702:c 26 = 0 → c 6 ≠ 0 → c 55 = 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k632 p0 hu)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k669 hu p2 a3
   let p4:=fun hu=>k217 hu a2
   let p5:=nn (fun hu=>k10 a1 p4 hu)
   let p6:=fun hu=>k301 p5 hu
   let p7:=nn (fun hu=>k35 hu p3 p6)
   let p8:=fun hu=>k132 hu a2
   let p9:=fun hu=>k121 a0 hu
   let p10:=fun hu=>k44 a0 hu
   let p11:=fun hu=>k671 hu p3 p9 p10
   let p12:=nn (fun hu=>k95 hu p8 p11)
   k190 p7 p12
  have k703:c 52 ≠ 0 → c 52 ≠ 2 → c 41 ≠ 0 → c 9 = 2 → c 6 = 0 → c 54 ≠ 1 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k245 a3 hu
   let p1:=fun hu=>k647 a0 a1 p0 a2 a4 hu
   let p2:=nn (fun hu=>k106 hu a5 p1)
   let p3:=nn (fun hu=>k102 a0 hu a1)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k73 a2 p4 hu)
   let p6:=fun hu=>k196 p5 hu
   let p7:=fun hu=>k152 a4 hu
   let p8:=fun hu=>k645 hu a6 p6 p7
   k650 p2 p0 p5 p8 a4
  have k704:c 54 ≠ 2 → c 46 ≠ 1 → c 52 ≠ 2 → c 41 ≠ 0 → c 47 ≠ 1 → c 28 = 1 → c 35 ≠ 2 → c 50 ≠ 1 → c 50 ≠ 2 → c 26 ≠ 0 → c 43 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k542 a1 a2 a3 a0 a4 a6 hu a10 a11 a8 a5)
   let p1:=fun hu=>k453 hu a9 a0
   let p2:=nn (fun hu=>k559 a8 p1 a7 hu a6 a0)
   k92 p0 p2
  have k705:c 51 = 2 → c 50 ≠ 2 → c 29 ≠ 2 → c 54 ≠ 1 → c 40 ≠ 1 → c 26 ≠ 0 → c 55 ≠ 0 → c 14 ≠ 2 → c 51 ≠ 1 → c 10 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k657 a0 hu a9 a7)
   let p1:=nn (fun hu=>k526 a1 a10 p0 a2 a3 hu)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k152 p1 hu
   let p4:=fun hu=>k318 hu a0
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k354 p5 hu
   let p7:=fun hu=>k132 hu p0
   let p8:=nn (fun hu=>k95 hu p7 a1)
   let p9:=fun hu=>k588 p8 a4 hu
   let p10:=nn (fun hu=>k63 a10 hu p9)
   let p11:=fun hu=>k305 hu p10
   let p12:=nn (fun hu=>k15 p2 p11 hu)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k400 hu p2 p6 p13
   let p15:=fun hu=>k379 hu p13
   let p16:=nn (fun hu=>k88 p14 p15 hu)
   let p17:=fun hu=>k151 p16 hu
   let p18:=fun hu=>k512 hu p17 p15
   let p19:=fun hu=>k12 p1 hu
   let p20:=nn (fun hu=>k419 p5 hu p19 p13)
   let p21:=fun hu=>k359 hu p20
   let p22:=nn (fun hu=>k703 hu p17 p21 p12 p1 a3 a9)
   let p23:=nn (fun hu=>k396 p22 hu p15)
   let p24:=fun hu=>k258 hu p23
   let p25:=fun hu=>k509 hu p18 p24
   let p26:=fun hu=>k383 hu a9 a7
   let p27:=nn (fun hu=>k704 hu p25 p17 p21 p15 p5 p9 p7 a1 a5 p26 a7)
   let p28:=fun hu=>k290 hu p27
   let p29:=fun hu=>k201 p5 hu
   let p30:=fun hu=>k215 hu p27
   let p31:=nn (fun hu=>k530 p28 hu a8 p29 p21 p3 p17 p15 p30)
   let p32:=fun hu=>k311 p12 hu
   k539 p27 p31 a6 p9 p13 p32 p21 p17 p5
  have k706:c 28 = 1 → c 42 = 0 → c 41 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 hu a5
   let p1:=fun hu=>k207 hu a6
   let p2:=fun hu=>k201 a0 hu
   let p3:=fun hu=>k341 a1 hu
   let p4:=fun hu=>k379 hu a3
   let p5:=nn (fun hu=>k88 p3 p4 hu)
   let p6:=fun hu=>k151 p5 hu
   let p7:=fun hu=>k215 hu a5
   let p8:=nn (fun hu=>k530 p0 hu p1 p2 a2 a4 p6 p4 p7)
   let p9:=fun hu=>k111 hu a6
   let p10:=fun hu=>k309 hu a1
   let p11:=fun hu=>k533 hu a3 p10
   let p12:=fun hu=>k78 a1 hu
   k539 a5 p8 p9 p11 a3 p12 a2 p6 a0
  have k707:c 42 = 0 → c 41 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 48 ≠ 0 → c 55 = 1 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=fun hu=>k379 hu a2
   let p2:=nn (fun hu=>k88 p0 p1 hu)
   let p3:=fun hu=>k151 p2 hu
   let p4:=fun hu=>k217 hu a6
   let p5:=fun hu=>k706 hu a0 a1 a2 a3 a4 a6
   let p6:=nn (fun hu=>k49 a3 p5 hu)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k10 hu p4 p7)
   let p9:=nn (fun hu=>k647 hu p3 a2 a1 p8 a4)
   let p10:=nn (fun hu=>k396 p9 hu p1)
   let p11:=fun hu=>k204 hu a6
   let p12:=fun hu=>k290 hu a4
   let p13:=fun hu=>k207 hu a6
   let p14:=fun hu=>k318 p6 hu
   let p15:=fun hu=>k405 hu a7 p14
   let p16:=fun hu=>k649 a4 a2 hu p15 p8
   let p17:=nn (fun hu=>k73 a1 hu p16)
   let p18:=fun hu=>k195 p17 hu
   let p19:=fun hu=>k215 hu a4
   let p20:=nn (fun hu=>k530 p12 hu p13 p18 a1 a3 p3 p1 p19)
   let p21:=fun hu=>k235 hu p20
   let p22:=nn (fun hu=>k5 p21 hu p12)
   let p23:=fun hu=>k267 hu a4
   let p24:=fun hu=>k168 p20 hu
   let p25:=nn (fun hu=>k537 hu p10 p11 p22 p23 p24)
   let p26:=fun hu=>k356 p20 hu
   let p27:=nn (fun hu=>k52 p26 hu p23)
   let p28:=fun hu=>k320 p27 hu
   let p29:=nn (fun hu=>k90 a5 p28 hu)
   k166 p25 p29
  have k708:c 42 = 1 → c 41 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu a0
   let p1:=nn (fun hu=>k73 a1 p0 hu)
   let p2:=fun hu=>k354 hu a0
   let p3:=nn (fun hu=>k49 a3 p2 hu)
   let p4:=fun hu=>k318 p3 hu
   let p5:=fun hu=>k310 hu a0
   let p6:=fun hu=>k79 a0 hu
   let p7:=nn (fun hu=>k490 a5 hu p4 p5 p6)
   let p8:=nn (fun hu=>k649 a4 a2 p1 hu p7)
   let p9:=fun hu=>k207 hu a5
   let p10:=nn (fun hu=>k98 hu p9 p4)
   k337 p8 p10
  have k709:c 42 = 2 → c 42 ≠ 1 → c 41 ≠ 0 → c 39 ≠ 2 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k267 hu a4
   let p1:=fun hu=>k109 hu a4
   let p2:=fun hu=>k379 hu a3
   let p3:=fun hu=>k343 a0 hu
   let p4:=nn (fun hu=>k88 hu p2 p3)
   let p5:=nn (fun hu=>k400 p4 hu a1 a3)
   let p6:=fun hu=>k16 p5 hu
   let p7:=fun hu=>k187 hu p5
   let p8:=nn (fun hu=>k527 a5 hu p0 p1 p6 p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=fun hu=>k322 hu p8
   let p11:=fun hu=>k392 hu p9 p10 p0
   let p12:=fun hu=>k164 hu p8
   let p13:=fun hu=>k204 hu a5
   let p14:=nn (fun hu=>k27 p12 p13 hu)
   let p15:=fun hu=>k211 hu p14
   let p16:=fun hu=>k524 hu p12 p10 p15
   let p17:=fun hu=>k679 hu p16 p10
   let p18:=nn (fun hu=>k45 hu p11 p17)
   let p19:=fun hu=>k232 p18 hu
   let p20:=fun hu=>k501 hu p16
   let p21:=nn (fun hu=>k86 p19 p20 hu)
   let p22:=nn (fun hu=>k582 a0 p2 a2 hu)
   let p23:=fun hu=>k226 hu p22
   let p24:=fun hu=>k290 hu a4
   let p25:=nn (fun hu=>k570 p18 p24 p12 hu p15)
   let p26:=fun hu=>k59 p25 hu
   k377 p21 p23 p26
  have k710:c 41 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k708 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k709 hu p0 a0 a1 a3 a4
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k207 hu a4
   let p4:=fun hu=>k706 hu p2 a0 a1 a2 a3 a4
   let p5:=nn (fun hu=>k49 a2 p4 hu)
   let p6:=fun hu=>k318 p5 hu
   let p7:=nn (fun hu=>k98 hu p3 p6)
   let p8:=fun hu=>k183 hu p7
   let p9:=nn (fun hu=>k707 p2 a0 a1 a2 a3 hu a4 p8)
   let p10:=fun hu=>k171 p9 hu
   let p11:=fun hu=>k132 hu a4
   let p12:=nn (fun hu=>k95 p10 p11 hu)
   let p13:=fun hu=>k319 hu p9
   let p14:=fun hu=>k267 hu a3
   let p15:=nn (fun hu=>k52 p13 hu p14)
   let p16:=fun hu=>k135 p15 hu
   let p17:=fun hu=>k309 hu p2
   let p18:=fun hu=>k533 hu a1 p17
   let p19:=fun hu=>k217 hu a4
   let p20:=fun hu=>k154 hu p5
   let p21:=nn (fun hu=>k10 hu p19 p20)
   let p22:=fun hu=>k299 p21 hu
   k643 p12 p16 p18 p22
  have k711:c 6 = 0 → c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k207 hu a4
   let p1:=nn (fun hu=>k710 hu a1 a2 a3 a4)
   let p2:=fun hu=>k359 p1 hu
   let p3:=fun hu=>k12 a0 hu
   let p4:=fun hu=>k419 hu p2 p3 a1
   let p5:=nn (fun hu=>k49 a2 p4 hu)
   let p6:=fun hu=>k318 p5 hu
   let p7:=nn (fun hu=>k98 hu p0 p6)
   let p8:=fun hu=>k337 hu p7
   let p9:=fun hu=>k202 p5 hu
   let p10:=nn (fun hu=>k568 p8 p9 hu p1)
   let p11:=fun hu=>k125 hu p10
   let p12:=nn (fun hu=>k640 hu p11)
   let p13:=fun hu=>k273 hu p12
   let p14:=fun hu=>k215 hu a3
   let p15:=nn (fun hu=>k39 p13 hu p14)
   let p16:=fun hu=>k350 hu p15
   let p17:=fun hu=>k315 hu p10
   let p18:=nn (fun hu=>k22 hu p16 p17)
   let p19:=fun hu=>k140 hu p18
   let p20:=fun hu=>k290 hu a3
   let p21:=nn (fun hu=>k5 p19 hu p20)
   let p22:=fun hu=>k230 p21 hu
   let p23:=fun hu=>k126 p18 hu
   let p24:=nn (fun hu=>k420 p9 hu p1 p8)
   let p25:=fun hu=>k160 hu p24
   let p26:=nn (fun hu=>k30 p23 p25 hu)
   let p27:=fun hu=>k277 p26 hu
   let p28:=nn (fun hu=>k58 hu p22 p27)
   let p29:=fun hu=>k139 p26 hu
   let p30:=fun hu=>k379 hu a1
   let p31:=fun hu=>k512 hu p29 p30
   let p32:=fun hu=>k509 hu p31 p27
   let p33:=nn (fun hu=>k415 p28 p32 hu p20)
   let p34:=fun hu=>k356 p33 hu
   let p35:=fun hu=>k267 hu a3
   let p36:=nn (fun hu=>k52 p34 hu p35)
   let p37:=fun hu=>k320 p36 hu
   let p38:=fun hu=>k238 p28 hu
   let p39:=nn (fun hu=>k536 hu p23 p22 p38 p30 p29)
   let p40:=fun hu=>k204 hu a4
   let p41:=fun hu=>k168 p33 hu
   let p42:=nn (fun hu=>k537 hu p39 p40 p21 p35 p41)
   let p43:=fun hu=>k166 p42 hu
   let p44:=nn (fun hu=>k90 hu p37 p43)
   let p45:=fun hu=>k132 hu a4
   let p46:=fun hu=>k135 p36 hu
   let p47:=fun hu=>k187 a0 hu
   let p48:=fun hu=>k533 hu a1 p47
   let p49:=fun hu=>k299 a0 hu
   let p50:=fun hu=>k643 hu p46 p48 p49
   let p51:=nn (fun hu=>k95 hu p45 p50)
   k171 p44 p51
  have k712:c 39 ≠ 2 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 hu a2
   let p1:=fun hu=>k109 hu a2
   let p2:=fun hu=>k379 hu a0
   let p3:=nn (fun hu=>k710 hu a0 a1 a2 a3)
   let p4:=fun hu=>k359 p3 hu
   let p5:=fun hu=>k711 hu a0 a1 a2 a3
   let p6:=fun hu=>k217 hu a3
   let p7:=nn (fun hu=>k10 p5 p6 hu)
   let p8:=fun hu=>k154 p7 hu
   let p9:=nn (fun hu=>k49 a1 hu p8)
   let p10:=fun hu=>k354 p9 hu
   let p11:=nn (fun hu=>k77 p4 p10 hu)
   let p12:=fun hu=>k343 p11 hu
   let p13:=nn (fun hu=>k88 hu p2 p12)
   let p14:=nn (fun hu=>k400 p13 hu p10 a0)
   let p15:=fun hu=>k16 p14 hu
   let p16:=nn (fun hu=>k527 a3 hu p0 p1 p15 p5)
   let p17:=fun hu=>k91 p16 hu
   let p18:=fun hu=>k322 hu p16
   let p19:=fun hu=>k392 hu p17 p18 p0
   let p20:=fun hu=>k164 hu p16
   let p21:=fun hu=>k204 hu a3
   let p22:=nn (fun hu=>k27 p20 p21 hu)
   let p23:=fun hu=>k211 hu p22
   let p24:=fun hu=>k524 hu p20 p18 p23
   let p25:=fun hu=>k679 hu p24 p18
   let p26:=nn (fun hu=>k45 hu p19 p25)
   let p27:=fun hu=>k232 p26 hu
   let p28:=fun hu=>k501 hu p24
   let p29:=nn (fun hu=>k86 p27 p28 hu)
   let p30:=fun hu=>k290 hu a2
   let p31:=nn (fun hu=>k570 p26 p30 p20 hu p23)
   let p32:=fun hu=>k59 p31 hu
   let p33:=nn (fun hu=>k377 p29 hu p32)
   let p34:=fun hu=>k275 hu p31
   let p35:=fun hu=>k235 hu p26
   let p36:=nn (fun hu=>k5 p35 hu p30)
   let p37:=fun hu=>k141 p36 hu
   let p38:=fun hu=>k194 p3 hu
   let p39:=fun hu=>k201 p9 hu
   let p40:=nn (fun hu=>k93 p38 p39 hu)
   let p41:=fun hu=>k74 p3 hu
   let p42:=fun hu=>k382 p40 p41 hu
   let p43:=fun hu=>k389 hu p34 p37 p42
   let p44:=nn (fun hu=>k575 p3 p43 p34 hu)
   k226 p33 p44
  have k713:c 6 ≠ 0 → c 41 = 0 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k712 hu a2 a3 a4)
   let p1:=fun hu=>k292 p0 hu
   let p2:=nn (fun hu=>k641 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k702 hu a0 a4 p3
   let p5:=fun hu=>k282 hu a3
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k122 p6 hu
   let p8:=fun hu=>k267 hu a3
   let p9:=fun hu=>k109 hu a3
   let p10:=nn (fun hu=>k526 hu p3 a4 p8 p9 a0)
   let p11:=fun hu=>k327 hu p10
   let p12:=nn (fun hu=>k71 hu p7 p11)
   let p13:=fun hu=>k134 hu p12
   let p14:=nn (fun hu=>k52 p13 hu p8)
   let p15:=fun hu=>k357 hu p14
   let p16:=fun hu=>k320 p14 hu
   let p17:=fun hu=>k173 hu p10
   let p18:=nn (fun hu=>k90 hu p16 p17)
   let p19:=fun hu=>k164 hu p18
   let p20:=fun hu=>k322 hu p18
   let p21:=fun hu=>k204 hu a4
   let p22:=nn (fun hu=>k27 p19 p21 hu)
   let p23:=fun hu=>k211 hu p22
   let p24:=fun hu=>k524 hu p19 p20 p23
   let p25:=fun hu=>k679 hu p24 p20
   let p26:=nn (fun hu=>k45 hu p15 p25)
   let p27:=fun hu=>k232 p26 hu
   let p28:=fun hu=>k501 hu p24
   let p29:=nn (fun hu=>k86 p27 p28 hu)
   let p30:=fun hu=>k290 hu a3
   let p31:=nn (fun hu=>k570 p26 p30 p19 hu p23)
   let p32:=fun hu=>k59 p31 hu
   let p33:=nn (fun hu=>k377 p29 hu p32)
   let p34:=fun hu=>k275 hu p31
   let p35:=fun hu=>k235 hu p26
   let p36:=nn (fun hu=>k5 p35 hu p30)
   let p37:=fun hu=>k141 p36 hu
   let p38:=fun hu=>k194 a1 hu
   let p39:=fun hu=>k217 hu a4
   let p40:=nn (fun hu=>k10 a0 p39 hu)
   let p41:=fun hu=>k154 p40 hu
   let p42:=nn (fun hu=>k49 a2 hu p41)
   let p43:=fun hu=>k201 p42 hu
   let p44:=nn (fun hu=>k93 p38 p43 hu)
   let p45:=fun hu=>k74 a1 hu
   let p46:=fun hu=>k382 p44 p45 hu
   let p47:=fun hu=>k389 hu p34 p37 p46
   let p48:=nn (fun hu=>k575 a1 p47 p34 hu)
   k226 p33 p48
  have k714:c 41 = 0 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 hu a2
   let p1:=nn (fun hu=>k712 hu a1 a2 a3)
   let p2:=fun hu=>k292 p1 hu
   let p3:=nn (fun hu=>k641 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k713 hu a0 a1 a2 a3)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k245 hu p1
   let p8:=nn (fun hu=>k15 p6 hu p7)
   let p9:=fun hu=>k305 p8 hu
   let p10:=nn (fun hu=>k63 p4 p9 hu)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k633 hu p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k567 hu p0 p13
   let p15:=fun hu=>k299 p5 hu
   let p16:=fun hu=>k261 hu p10
   let p17:=nn (fun hu=>k35 p15 hu p16)
   let p18:=nn (fun hu=>k669 p17 hu p4)
   let p19:=fun hu=>k298 p18 hu
   let p20:=nn (fun hu=>k71 hu p14 p19)
   let p21:=fun hu=>k134 hu p20
   let p22:=fun hu=>k267 hu a2
   let p23:=nn (fun hu=>k52 p21 hu p22)
   let p24:=fun hu=>k357 hu p23
   let p25:=fun hu=>k132 hu a3
   let p26:=fun hu=>k111 hu a3
   let p27:=fun hu=>k589 p23 hu p25 p26 p10
   let p28:=fun hu=>k320 p23 hu
   let p29:=fun hu=>k588 hu p14 p10
   let p30:=nn (fun hu=>k95 p29 p25 hu)
   let p31:=fun hu=>k173 hu p30
   let p32:=nn (fun hu=>k90 hu p28 p31)
   let p33:=fun hu=>k322 hu p32
   let p34:=fun hu=>k679 hu p27 p33
   let p35:=nn (fun hu=>k45 hu p24 p34)
   let p36:=fun hu=>k232 p35 hu
   let p37:=fun hu=>k501 hu p27
   let p38:=nn (fun hu=>k86 p36 p37 hu)
   let p39:=fun hu=>k290 hu a2
   let p40:=fun hu=>k164 hu p32
   let p41:=fun hu=>k204 hu a3
   let p42:=nn (fun hu=>k27 p40 p41 hu)
   let p43:=fun hu=>k211 hu p42
   let p44:=nn (fun hu=>k570 p35 p39 p40 hu p43)
   let p45:=fun hu=>k59 p44 hu
   let p46:=nn (fun hu=>k377 p38 hu p45)
   let p47:=fun hu=>k275 hu p44
   let p48:=fun hu=>k235 hu p35
   let p49:=nn (fun hu=>k5 p48 hu p39)
   let p50:=fun hu=>k141 p49 hu
   let p51:=fun hu=>k194 a0 hu
   let p52:=fun hu=>k359 a0 hu
   let p53:=fun hu=>k310 p8 hu
   let p54:=nn (fun hu=>k77 p52 p53 hu)
   let p55:=fun hu=>k355 hu p54
   let p56:=nn (fun hu=>k49 a1 hu p55)
   let p57:=fun hu=>k201 p56 hu
   let p58:=nn (fun hu=>k93 p51 p57 hu)
   let p59:=fun hu=>k74 a0 hu
   let p60:=fun hu=>k382 p58 p59 hu
   let p61:=fun hu=>k389 hu p47 p50 p60
   let p62:=nn (fun hu=>k575 a0 p61 p47 hu)
   k226 p46 p62
  have k715:c 6 = 0 → c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k712 hu a1 a2 a3)
   let p1:=fun hu=>k292 p0 hu
   let p2:=nn (fun hu=>k641 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k187 a0 hu
   let p5:=fun hu=>k245 hu p0
   let p6:=nn (fun hu=>k15 p4 hu p5)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k63 p3 p7 hu)
   let p9:=fun hu=>k282 hu a2
   let p10:=fun hu=>k180 hu p8
   let p11:=nn (fun hu=>k633 hu p10)
   let p12:=fun hu=>k143 hu p11
   let p13:=fun hu=>k567 hu p9 p12
   let p14:=fun hu=>k299 a0 hu
   let p15:=fun hu=>k261 hu p8
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=nn (fun hu=>k669 p16 hu p3)
   let p18:=fun hu=>k298 p17 hu
   let p19:=nn (fun hu=>k71 hu p13 p18)
   let p20:=fun hu=>k134 hu p19
   let p21:=fun hu=>k267 hu a2
   let p22:=nn (fun hu=>k52 p20 hu p21)
   let p23:=fun hu=>k357 hu p22
   let p24:=fun hu=>k132 hu a3
   let p25:=fun hu=>k111 hu a3
   let p26:=fun hu=>k589 p22 hu p24 p25 p8
   let p27:=fun hu=>k320 p22 hu
   let p28:=fun hu=>k588 hu p13 p8
   let p29:=nn (fun hu=>k95 p28 p24 hu)
   let p30:=fun hu=>k173 hu p29
   let p31:=nn (fun hu=>k90 hu p27 p30)
   let p32:=fun hu=>k322 hu p31
   let p33:=fun hu=>k679 hu p26 p32
   let p34:=nn (fun hu=>k45 hu p23 p33)
   let p35:=fun hu=>k232 p34 hu
   let p36:=fun hu=>k501 hu p26
   let p37:=nn (fun hu=>k86 p35 p36 hu)
   let p38:=fun hu=>k290 hu a2
   let p39:=fun hu=>k164 hu p31
   let p40:=fun hu=>k204 hu a3
   let p41:=nn (fun hu=>k27 p39 p40 hu)
   let p42:=fun hu=>k211 hu p41
   let p43:=nn (fun hu=>k570 p34 p38 p39 hu p42)
   let p44:=fun hu=>k59 p43 hu
   let p45:=nn (fun hu=>k377 p37 hu p44)
   let p46:=fun hu=>k220 hu p45
   let p47:=nn (fun hu=>k635 hu p46)
   let p48:=fun hu=>k307 p47 hu
   let p49:=fun hu=>k714 hu a1 a2 a3
   let p50:=fun hu=>k226 p45 hu
   let p51:=fun hu=>k582 hu p48 p49 p50
   k602 p8 p4 p51 p48
  have k716:c 47 ≠ 1 → c 27 = 0 → c 33 = 0 → c 52 ≠ 2 → c 28 = 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k581 hu a1 a0 a4 a2 a5 a3)
   k582 p0 a0 a5 a3
  have k717:c 28 ≠ 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k715 hu a0 a1 a2
   let p1:=nn (fun hu=>k712 hu a0 a1 a2)
   let p2:=fun hu=>k292 p1 hu
   let p3:=nn (fun hu=>k641 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k702 hu p0 a2 p4
   let p6:=fun hu=>k282 hu a1
   let p7:=nn (fun hu=>k43 p5 hu p6)
   let p8:=fun hu=>k122 p7 hu
   let p9:=fun hu=>k267 hu a1
   let p10:=fun hu=>k109 hu a1
   let p11:=nn (fun hu=>k526 hu p4 a2 p9 p10 p0)
   let p12:=fun hu=>k327 hu p11
   let p13:=nn (fun hu=>k71 hu p8 p12)
   let p14:=fun hu=>k134 hu p13
   let p15:=nn (fun hu=>k52 p14 hu p9)
   let p16:=fun hu=>k357 hu p15
   let p17:=fun hu=>k320 p15 hu
   let p18:=fun hu=>k173 hu p11
   let p19:=nn (fun hu=>k90 hu p17 p18)
   let p20:=fun hu=>k164 hu p19
   let p21:=fun hu=>k322 hu p19
   let p22:=fun hu=>k204 hu a2
   let p23:=nn (fun hu=>k27 p20 p22 hu)
   let p24:=fun hu=>k211 hu p23
   let p25:=fun hu=>k524 hu p20 p21 p24
   let p26:=fun hu=>k679 hu p25 p21
   let p27:=nn (fun hu=>k45 hu p16 p26)
   let p28:=fun hu=>k232 p27 hu
   let p29:=fun hu=>k501 hu p25
   let p30:=nn (fun hu=>k86 p28 p29 hu)
   let p31:=fun hu=>k290 hu a1
   let p32:=nn (fun hu=>k570 p27 p31 p20 hu p24)
   let p33:=fun hu=>k59 p32 hu
   let p34:=nn (fun hu=>k377 p30 hu p33)
   let p35:=fun hu=>k220 hu p34
   let p36:=nn (fun hu=>k635 hu p35)
   let p37:=fun hu=>k226 p34 hu
   let p38:=fun hu=>k217 hu a2
   let p39:=nn (fun hu=>k10 p0 p38 hu)
   let p40:=fun hu=>k154 p39 hu
   let p41:=nn (fun hu=>k49 a0 hu p40)
   let p42:=fun hu=>k714 hu a0 a1 a2
   let p43:=nn (fun hu=>k716 hu p27 p32 p37 p41 p42)
   k307 p36 p43
  have k718:c 41 ≠ 1 → c 15 ≠ 0 → c 12 ≠ 1 → c 41 ≠ 0 → c 10 ≠ 2 → c 51 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k73 a3 a0 hu)
   let p1:=nn (fun hu=>k686 p0 a5 a6 hu a4)
   let p2:=fun hu=>k494 a0 a4 a6 a5 hu
   k389 p1 a1 a2 p2
  have k719:c 47 = 1 → c 27 = 0 → c 54 = 2 → c 55 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 a3 hu
   let p1:=nn (fun hu=>k717 hu a2 a3)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k232 a1 hu
   let p4:=fun hu=>k307 hu a0
   let p5:=nn (fun hu=>k635 p4 hu)
   let p6:=fun hu=>k220 p5 hu
   let p7:=fun hu=>k235 hu a1
   let p8:=fun hu=>k290 hu a2
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=fun hu=>k377 hu p6 p10
   let p12:=nn (fun hu=>k86 p3 hu p11)
   let p13:=nn (fun hu=>k501 p12 hu)
   let p14:=fun hu=>k316 p1 hu
   let p15:=fun hu=>k207 hu a3
   let p16:=nn (fun hu=>k98 p14 p15 hu)
   let p17:=fun hu=>k185 hu p16
   let p18:=nn (fun hu=>k525 a1 p0 hu p2 p13 p17)
   let p19:=nn (fun hu=>k379 a0 hu)
   let p20:=fun hu=>k292 p19 hu
   let p21:=nn (fun hu=>k641 hu p20)
   let p22:=fun hu=>k157 hu p21
   let p23:=fun hu=>k356 a1 hu
   let p24:=fun hu=>k267 hu a2
   let p25:=nn (fun hu=>k52 p23 hu p24)
   let p26:=fun hu=>k132 hu a3
   let p27:=fun hu=>k111 hu a3
   let p28:=fun hu=>k589 p25 p13 p26 p27 hu
   let p29:=nn (fun hu=>k63 p22 hu p28)
   k305 p18 p29
  have k720:c 48 = 0 → c 10 ≠ 2 → c 29 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k91 a0 hu
   let p1:=fun hu=>k322 hu a0
   let p2:=fun hu=>k392 hu p0 p1 a2
   let p3:=fun hu=>k164 hu a0
   let p4:=fun hu=>k524 hu p3 p1 a1
   let p5:=fun hu=>k679 hu p4 p1
   k45 a3 p2 p5
  have k721:c 54 = 2 → c 55 = 1 → c 27 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k717 hu a0 a1)
   let p1:=fun hu=>k152 hu p0
   let p2:=fun hu=>k353 p0 hu
   let p3:=fun hu=>k316 p0 hu
   let p4:=fun hu=>k207 hu a1
   let p5:=nn (fun hu=>k98 p3 p4 hu)
   let p6:=fun hu=>k185 hu p5
   let p7:=fun hu=>k267 hu a0
   let p8:=fun hu=>k720 hu p6 p7 a2
   let p9:=fun hu=>k109 hu a0
   let p10:=nn (fun hu=>k527 a1 p8 p7 p9 hu p1)
   let p11:=fun hu=>k310 p10 hu
   let p12:=nn (fun hu=>k77 p2 p11 hu)
   let p13:=fun hu=>k343 p12 hu
   let p14:=nn (fun hu=>k88 hu a3 p13)
   let p15:=fun hu=>k16 hu p10
   let p16:=nn (fun hu=>k400 p14 p15 p11 hu)
   let p17:=fun hu=>k292 p16 hu
   let p18:=nn (fun hu=>k641 hu p17)
   let p19:=fun hu=>k157 hu p18
   let p20:=fun hu=>k702 hu p1 a1 p19
   let p21:=fun hu=>k282 hu a0
   let p22:=nn (fun hu=>k43 p20 hu p21)
   let p23:=fun hu=>k122 p22 hu
   let p24:=nn (fun hu=>k526 hu p19 a1 p7 p9 p1)
   let p25:=fun hu=>k327 hu p24
   let p26:=nn (fun hu=>k71 hu p23 p25)
   let p27:=fun hu=>k134 hu p26
   let p28:=fun hu=>k173 hu p24
   let p29:=nn (fun hu=>k90 p8 hu p28)
   let p30:=fun hu=>k320 hu p29
   k52 p27 p30 p7
  have k722:c 21 ≠ 0 → c 15 ≠ 1 → c 31 ≠ 0 → c 53 ≠ 2 → c 2 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k599 hu a4 a0 a5
   let p1:=nn (fun hu=>k680 p0 a1 hu a3 a2 a0)
   let p2:=fun hu=>k23 hu p1
   k456 p0 a3 p2 a0
  have k723:c 42 = 2 → c 6 ≠ 0 → c 53 ≠ 2 → c 2 ≠ 1 → c 54 ≠ 2 → c 55 = 1 → c 47 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k343 a0 hu
   let p1:=nn (fun hu=>k88 hu a6 p0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=nn (fun hu=>k102 p2 hu a7)
   let p4:=fun hu=>k138 hu p3
   let p5:=nn (fun hu=>k582 a0 a6 hu a7)
   let p6:=fun hu=>k268 hu p5
   let p7:=nn (fun hu=>k722 hu p4 p6 a2 a3 a4)
   let p8:=nn (fun hu=>k453 p7 hu a4)
   let p9:=nn (fun hu=>k702 p8 a1 a5 hu)
   let p10:=fun hu=>k304 hu p9
   let p11:=fun hu=>k79 hu a0
   let p12:=nn (fun hu=>k400 p1 p10 p11 hu)
   let p13:=fun hu=>k157 p9 hu
   let p14:=nn (fun hu=>k641 p13 hu)
   k292 p12 p14
  have k724:c 51 = 2 → c 2 ≠ 1 → c 10 ≠ 2 → c 54 ≠ 2 → c 55 = 1 → c 41 ≠ 1 → c 28 ≠ 1 → c 47 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k49 hu a6 p0)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k353 p1 hu
   let p4:=fun hu=>k100 hu a0
   let p5:=fun hu=>k494 a5 a2 a6 p4 hu
   let p6:=fun hu=>k723 hu p2 p5 a1 a3 a4 a7 a8
   let p7:=nn (fun hu=>k77 p3 hu p6)
   let p8:=fun hu=>k310 hu p7
   let p9:=fun hu=>k217 hu a4
   let p10:=nn (fun hu=>k10 p2 p9 hu)
   let p11:=fun hu=>k189 p10 hu
   let p12:=nn (fun hu=>k15 hu p8 p11)
   let p13:=fun hu=>k304 p12 hu
   let p14:=fun hu=>k702 hu p2 a4 p13
   let p15:=fun hu=>k453 hu p14 a3
   let p16:=fun hu=>k599 hu a1 p15 a3
   let p17:=nn (fun hu=>k456 p16 p5 hu p15)
   let p18:=fun hu=>k126 p17 hu
   let p19:=fun hu=>k23 p17 hu
   let p20:=fun hu=>k448 hu p16 p15
   let p21:=nn (fun hu=>k105 p20 hu p5)
   let p22:=fun hu=>k242 hu p21
   let p23:=fun hu=>k575 hu p22 p18 a8
   k718 a5 p18 p19 p23 a2 p4 a6
  have k725:c 35 ≠ 2 → c 17 ≠ 0 → c 26 = 2 → c 26 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k605 hu a0 a1 a3
   let p1:=nn (fun hu=>k95 hu a4 p0)
   let p2:=fun hu=>k325 hu p1
   k435 a2 p2 p0 a0
  have k726:c 41 ≠ 1 → c 52 ≠ 0 → c 41 ≠ 2 → c 47 ≠ 2 → c 6 = 0 → c 42 ≠ 1 → c 49 ≠ 1 → c 21 ≠ 0 → c 2 ≠ 1 → c 54 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k73 hu a0 a2)
   let p1:=fun hu=>k268 hu p0
   let p2:=fun hu=>k194 p0 hu
   let p3:=nn (fun hu=>k93 p2 a6 hu)
   let p4:=fun hu=>k382 p3 a0 hu
   let p5:=nn (fun hu=>k722 a7 hu p1 p4 a8 a9)
   let p6:=fun hu=>k160 p5 hu
   let p7:=fun hu=>k31 hu p5
   let p8:=nn (fun hu=>k575 p0 p6 p7 hu)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k599 hu a8 a7 a9
   let p11:=nn (fun hu=>k456 p10 p4 hu a7)
   let p12:=fun hu=>k140 hu p11
   let p13:=nn (fun hu=>k5 p12 a8 hu)
   let p14:=fun hu=>k231 p13 hu
   let p15:=nn (fun hu=>k516 p9 hu a8 a10 p14)
   k564 p15 a1 a3 a5 a4 p13 a7 a9
  have k727:c 6 = 0 → c 42 ≠ 1 → c 49 ≠ 1 → c 26 = 2 → c 26 ≠ 0 → c 28 ≠ 0 → c 2 ≠ 1 → c 50 ≠ 1 → c 47 ≠ 1 → c 54 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k299 a0 hu
   let p1:=nn (fun hu=>k725 hu p0 a3 a4 a7)
   let p2:=fun hu=>k187 a0 hu
   let p3:=nn (fun hu=>k602 p1 p2 hu a8)
   let p4:=nn (fun hu=>k533 p1 hu p2)
   let p5:=fun hu=>k199 p4 hu
   let p6:=nn (fun hu=>k88 hu a8 p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k361 hu p3
   let p9:=fun hu=>k453 hu a4 a9
   let p10:=nn (fun hu=>k726 hu p7 p8 p5 a0 a1 a2 p9 a6 a9 a10)
   let p11:=fun hu=>k74 hu p10
   let p12:=nn (fun hu=>k582 p3 a8 p11 hu)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k599 hu a6 p9 a9
   let p15:=nn (fun hu=>k563 p11 hu p13 p7 p5 a1 a5 p14 p9)
   let p16:=fun hu=>k127 hu p15
   let p17:=fun hu=>k551 hu p16 a9 p9
   let p18:=nn (fun hu=>k5 p17 a6 hu)
   let p19:=fun hu=>k231 p18 hu
   let p20:=nn (fun hu=>k516 p13 hu a6 a10 p19)
   k564 p20 p7 p5 a1 a0 p18 p9 a9
  have k728:c 15 = 1 → c 44 ≠ 2 → c 54 = 1 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k266 hu a2
   let p1:=fun hu=>k624 a1 hu a0 a3 a4
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k356 hu p2
   let p4:=fun hu=>k276 a0 hu
   let p5:=fun hu=>k377 hu a1 p4
   let p6:=fun hu=>k127 hu a0
   let p7:=fun hu=>k453 hu a4 a3
   let p8:=fun hu=>k551 hu p6 a3 p7
   let p9:=fun hu=>k479 hu p5 p8 p4
   let p10:=fun hu=>k289 hu a2
   let p11:=nn (fun hu=>k5 p8 p10 hu)
   let p12:=fun hu=>k237 p11 hu
   k45 p3 p9 p12
  have k729:c 47 = 1 → c 54 = 1 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k635 p0 hu)
   let p2:=fun hu=>k220 p1 hu
   let p3:=fun hu=>k728 hu p2 a1 a2 a3
   let p4:=fun hu=>k676 hu p2 a2
   let p5:=fun hu=>k289 hu a1
   let p6:=fun hu=>k453 hu a3 a2
   let p7:=fun hu=>k599 hu p5 p6 a2
   k600 a0 p3 p4 p7 p6
  have k730:c 6 ≠ 0 → c 55 ≠ 1 → c 15 = 0 → c 15 ≠ 2 → c 10 ≠ 0 → c 28 ≠ 1 → c 53 = 2 → c 31 ≠ 0 → c 41 ≠ 1 → c 12 ≠ 2 → c 54 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k549 a6 hu a0 a5 a3 a7 a8)
   let p1:=fun hu=>k206 p0 hu
   let p2:=nn (fun hu=>k110 p1 a1 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=fun hu=>k383 hu a4 p3
   let p5:=nn (fun hu=>k548 hu a11 a10 a1 a2 p4 p3 a9)
   let p6:=fun hu=>k99 p0 hu
   let p7:=fun hu=>k453 hu a11 a10
   let p8:=nn (fun hu=>k604 p5 p6 hu p1 a2 a9 p7 a10)
   let p9:=fun hu=>k261 hu p8
   k519 p5 a1 a0 p9
  have k731:c 6 = 0 → c 28 ≠ 1 → c 53 = 2 → c 47 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k152 a0 hu
   let p2:=nn (fun hu=>k49 p1 a1 hu)
   let p3:=fun hu=>k355 p2 hu
   let p4:=fun hu=>k602 hu p0 p3 a3
   let p5:=fun hu=>k125 hu a2
   let p6:=nn (fun hu=>k640 hu p5)
   let p7:=fun hu=>k273 hu p6
   let p8:=fun hu=>k438 hu p7 a4
   k613 p4 a0 a2 a4 p8
  have k732:c 14 ≠ 2 → c 50 ≠ 0 → c 55 ≠ 1 → c 46 ≠ 1 → c 33 ≠ 2 → c 6 ≠ 0 → c 10 ≠ 0 → c 26 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k383 hu a6 a0
   let p1:=nn (fun hu=>k628 a8 a7 p0 hu a0 a3 a4 a2 a5)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k91 hu p1
   let p4:=fun hu=>k518 hu a0 a2 p3
   k95 a1 p2 p4
  have k733:c 14 = 2 → c 55 ≠ 1 → c 28 ≠ 1 → c 53 = 2 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k211 hu a0
   let p1:=nn (fun hu=>k494 a4 p0 a2 hu a3)
   let p2:=fun hu=>k205 a0 hu
   let p3:=nn (fun hu=>k110 hu a1 p2)
   k206 p1 p3
  have k734:c 55 ≠ 1 → c 46 ≠ 1 → c 33 ≠ 2 → c 6 ≠ 0 → c 10 ≠ 0 → c 28 ≠ 1 → c 53 = 2 → c 41 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k733 hu a0 a5 a6 a7
   let p1:=fun hu=>k125 hu a6
   let p2:=nn (fun hu=>k640 hu p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k438 hu p3 a8
   let p5:=nn (fun hu=>k732 p0 hu a0 a1 a2 a3 a4 p4 a8)
   let p6:=nn (fun hu=>k519 p5 a0 a3 hu)
   let p7:=fun hu=>k97 p5 hu
   let p8:=fun hu=>k96 p5 hu
   let p9:=fun hu=>k383 hu a4 p0
   let p10:=nn (fun hu=>k628 a8 p4 p9 hu p0 a1 a2 a0 a3)
   let p11:=fun hu=>k92 p10 hu
   let p12:=nn (fun hu=>k559 p7 p3 p8 p11 hu a8)
   k261 p6 p12
  have k735:c 53 = 2 → c 52 = 1 → c 41 = 0 → c 15 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k225 hu a1
   let p1:=fun hu=>k194 a2 hu
   let p2:=fun hu=>k74 a2 hu
   let p3:=fun hu=>k382 hu p2 a0
   let p4:=nn (fun hu=>k93 p1 hu p3)
   let p5:=fun hu=>k201 hu p4
   let p6:=fun hu=>k150 hu a1
   let p7:=fun hu=>k731 hu p5 a0 p6 a4
   let p8:=fun hu=>k125 hu a0
   let p9:=nn (fun hu=>k640 hu p8)
   let p10:=fun hu=>k273 hu p9
   let p11:=fun hu=>k438 hu p10 a4
   let p12:=fun hu=>k601 p7 p5 a1 hu p2 a0 a4 p11
   let p13:=nn (fun hu=>k30 p12 a3 hu)
   let p14:=fun hu=>k277 p13 hu
   let p15:=fun hu=>k509 hu p0 p14
   let p16:=fun hu=>k381 hu p2 a0
   let p17:=fun hu=>k119 hu p4
   let p18:=nn (fun hu=>k14 p16 p17 hu)
   let p19:=fun hu=>k339 p18 hu
   let p20:=fun hu=>k442 hu p16 p19
   let p21:=nn (fun hu=>k734 hu p15 p14 p7 p20 p5 a0 p2 a4)
   let p22:=fun hu=>k207 hu p21
   let p23:=nn (fun hu=>k98 hu p22 p19)
   let p24:=fun hu=>k316 hu p23
   let p25:=fun hu=>k217 hu p21
   let p26:=nn (fun hu=>k10 p7 p25 hu)
   let p27:=fun hu=>k154 p26 hu
   k49 p24 p5 p27
  have k736:c 15 = 2 → c 31 ≠ 0 → c 21 ≠ 0 → c 53 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k128 hu a0
   let p1:=nn (fun hu=>k456 p0 a3 hu a2)
   let p2:=fun hu=>k33 hu a0
   let p3:=nn (fun hu=>k680 p0 p2 hu a3 a1 a2)
   k23 p1 p3
  have k737:c 15 ≠ 1 → c 31 ≠ 0 → c 33 ≠ 2 → c 21 ≠ 0 → c 53 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k736 hu a1 a3 a4 a5
   let p1:=nn (fun hu=>k30 hu a0 p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=nn (fun hu=>k722 a3 a0 a1 a4 hu a5)
   let p4:=fun hu=>k230 p3 hu
   k58 p2 p4 a2
  have k738:c 49 = 1 → c 46 ≠ 1 → c 33 ≠ 2 → c 8 ≠ 2 → c 21 ≠ 0 → c 53 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k286 hu a0
   let p1:=fun hu=>k119 hu a0
   let p2:=nn (fun hu=>k14 hu p1 a3)
   let p3:=fun hu=>k278 p2 hu
   let p4:=nn (fun hu=>k637 p3 hu)
   let p5:=fun hu=>k146 hu p4
   let p6:=nn (fun hu=>k36 hu p0 p5)
   let p7:=fun hu=>k344 p6 hu
   let p8:=nn (fun hu=>k737 hu p7 a2 a4 a5 a6)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k58 hu p9 a2)
   let p11:=fun hu=>k238 p10 hu
   let p12:=fun hu=>k160 p8 hu
   let p13:=fun hu=>k31 hu p8
   let p14:=fun hu=>k195 hu a0
   let p15:=nn (fun hu=>k593 p12 p13 hu p14 p2)
   let p16:=fun hu=>k226 hu p15
   let p17:=fun hu=>k377 hu p16 p9
   k86 p11 a1 p17
  have k739:c 44 = 2 → c 33 = 0 → c 49 ≠ 0 → c 41 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 a4 hu
   let p1:=fun hu=>k226 a0 hu
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k149 hu p2
   let p4:=fun hu=>k220 hu a0
   let p5:=nn (fun hu=>k635 hu p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=nn (fun hu=>k88 p3 p6 hu)
   let p8:=fun hu=>k31 hu a4
   let p9:=fun hu=>k160 a4 hu
   let p10:=fun hu=>k575 hu p9 p8 p1
   let p11:=fun hu=>k582 hu p6 p10 p1
   let p12:=nn (fun hu=>k73 p10 hu a3)
   let p13:=nn (fun hu=>k388 p12 p1 a2 hu p6)
   let p14:=fun hu=>k716 p6 hu a1 p1 p13 p10
   k586 p7 a1 p8 p11 p14 p13 p10 p1
  have k740:c 6 = 0 → c 8 ≠ 0 → c 55 ≠ 1 → c 46 = 1 → c 26 ≠ 0 → c 52 ≠ 0 → c 15 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k453 hu a4 a7
   let p1:=fun hu=>k614 a6 a5 hu a0 p0 a7
   k623 a0 a1 a2 a3 p1 a7 a4
  have k741:c 55 ≠ 1 → c 46 = 1 → c 14 ≠ 2 → c 26 ≠ 0 → c 52 ≠ 0 → c 15 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k239 hu a1
   let p1:=fun hu=>k160 a5 hu
   let p2:=nn (fun hu=>k501 a1 hu)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k639 hu p3)
   let p5:=fun hu=>k129 p4 hu
   let p6:=fun hu=>k378 hu p5 a2
   let p7:=fun hu=>k657 hu a0 p6 a2
   let p8:=fun hu=>k405 hu p6 p7
   let p9:=fun hu=>k740 hu p8 a0 a1 a3 a4 a5 a6
   let p10:=fun hu=>k622 p9 hu p8 p7 a0 p1
   let p11:=fun hu=>k620 hu p9 p7 a0
   let p12:=fun hu=>k627 hu p1 p10 p8 p11 p7 p9
   let p13:=nn (fun hu=>k58 hu p0 p12)
   let p14:=fun hu=>k138 a5 hu
   let p15:=nn (fun hu=>k102 a4 p14 hu)
   let p16:=fun hu=>k226 hu p15
   let p17:=nn (fun hu=>k81 hu p10 p16)
   k256 p13 p17
  have k742:c 55 = 1 → c 26 ≠ 0 → c 44 ≠ 2 → c 15 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k204 hu a0
   let p1:=fun hu=>k276 a3 hu
   let p2:=fun hu=>k376 hu a2 p1
   let p3:=fun hu=>k476 hu a2 a3 a1 a4
   let p4:=fun hu=>k618 hu p0 p2 p3
   let p5:=fun hu=>k624 a2 hu a3 a4 a1
   let p6:=fun hu=>k728 a3 a2 hu a4 a1
   let p7:=fun hu=>k676 hu a2 a4
   let p8:=fun hu=>k132 hu a0
   let p9:=nn (fun hu=>k106 hu p6 a4)
   let p10:=fun hu=>k265 hu p9
   let p11:=fun hu=>k377 hu a2 p1
   let p12:=fun hu=>k127 hu a3
   let p13:=fun hu=>k453 hu a1 a4
   let p14:=fun hu=>k551 hu p12 a4 p13
   let p15:=fun hu=>k479 hu p11 p14 p1
   let p16:=fun hu=>k619 hu p10 p15 p3
   let p17:=nn (fun hu=>k90 p4 p16 hu)
   let p18:=fun hu=>k173 p17 hu
   let p19:=nn (fun hu=>k95 hu p8 p18)
   let p20:=fun hu=>k614 a3 p7 p19 hu p13 a4
   let p21:=nn (fun hu=>k527 a0 p4 p5 p6 hu p20)
   let p22:=fun hu=>k16 hu p21
   let p23:=fun hu=>k310 p21 hu
   let p24:=nn (fun hu=>k526 p18 hu a0 p5 p6 p20)
   let p25:=fun hu=>k157 p24 hu
   let p26:=nn (fun hu=>k641 p25 hu)
   let p27:=fun hu=>k292 hu p26
   let p28:=fun hu=>k400 hu p22 p23 p27
   let p29:=fun hu=>k379 hu p27
   let p30:=fun hu=>k138 a3 hu
   let p31:=nn (fun hu=>k102 p7 p30 hu)
   let p32:=fun hu=>k151 hu p31
   k88 p28 p29 p32
  have k743:c 6 ≠ 0 → c 8 ≠ 0 → c 51 ≠ 2 → c 33 = 2 → c 55 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k622 a0 hu a1 a2 a4 a5
   let p1:=fun hu=>k620 hu a0 a2 a4
   k627 a3 a5 p0 a1 p1 a2 a0
  have k744:c 26 ≠ 0 → c 44 ≠ 2 → c 15 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k742 hu a0 a1 a2 a3
   let p1:=fun hu=>k693 a2 a0 hu a1 a3
   let p2:=fun hu=>k676 hu a1 a3
   let p3:=fun hu=>k741 p0 hu p1 a0 p2 a2 a3
   let p4:=fun hu=>k276 a2 hu
   let p5:=fun hu=>k377 hu a1 p4
   let p6:=nn (fun hu=>k86 hu p3 p5)
   let p7:=fun hu=>k232 hu p6
   let p8:=fun hu=>k127 hu a2
   let p9:=fun hu=>k453 hu a0 a3
   let p10:=fun hu=>k551 hu p8 a3 p9
   let p11:=fun hu=>k479 hu p5 p10 p4
   let p12:=nn (fun hu=>k45 p7 p11 hu)
   let p13:=fun hu=>k728 a2 a1 hu a3 a0
   let p14:=nn (fun hu=>k106 hu p13 a3)
   let p15:=fun hu=>k265 hu p14
   let p16:=fun hu=>k476 hu a1 a2 a0 a3
   let p17:=fun hu=>k619 hu p15 p11 p16
   let p18:=fun hu=>k569 p12 p17 hu
   let p19:=fun hu=>k657 hu p0 p18 p1
   let p20:=fun hu=>k405 hu p18 p19
   let p21:=fun hu=>k238 hu p6
   let p22:=nn (fun hu=>k58 p21 p4 hu)
   let p23:=fun hu=>k160 a2 hu
   let p24:=nn (fun hu=>k743 hu p20 p19 p22 p0 p23)
   let p25:=fun hu=>k152 p24 hu
   let p26:=fun hu=>k138 a2 hu
   let p27:=nn (fun hu=>k102 p2 p26 hu)
   let p28:=fun hu=>k556 p27 p24 p25 a1 hu p10 p9 p11 a3
   let p29:=fun hu=>k216 p24 hu
   let p30:=nn (fun hu=>k110 p29 p0 hu)
   let p31:=fun hu=>k133 hu p30
   let p32:=nn (fun hu=>k95 p28 hu p31)
   let p33:=fun hu=>k11 p24 hu
   let p34:=nn (fun hu=>k587 p32 p29 hu p33)
   let p35:=fun hu=>k261 p34 hu
   let p36:=fun hu=>k393 p12 hu
   let p37:=fun hu=>k543 p35 p17 p36 p30 p31 hu
   let p38:=nn (fun hu=>k49 p25 p37 hu)
   let p39:=fun hu=>k202 p38 hu
   let p40:=fun hu=>k420 p39 p23 hu p20
   let p41:=fun hu=>k472 p30 hu
   let p42:=nn (fun hu=>k641 hu p41)
   let p43:=fun hu=>k157 hu p42
   let p44:=nn (fun hu=>k63 p43 hu p35)
   let p45:=fun hu=>k305 hu p44
   let p46:=fun hu=>k355 p38 hu
   let p47:=fun hu=>k595 hu p45 p46
   let p48:=fun hu=>k12 p24 hu
   let p49:=fun hu=>k625 hu p47 p46 p48 p2 p20 p19
   let p50:=fun hu=>k223 hu p27
   k73 p40 p49 p50
  have k745:c 14 ≠ 2 → c 46 = 1 → c 6 ≠ 0 → c 55 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 hu a1
   let p1:=nn (fun hu=>k501 a1 hu)
   let p2:=fun hu=>k336 p1 hu
   let p3:=nn (fun hu=>k639 hu p2)
   let p4:=fun hu=>k129 p3 hu
   let p5:=fun hu=>k378 hu p4 a0
   let p6:=fun hu=>k657 hu a3 p5 a0
   let p7:=fun hu=>k405 hu p5 p6
   let p8:=fun hu=>k620 hu a2 p6 a3
   let p9:=fun hu=>k421 hu p8 p7 p6
   let p10:=fun hu=>k568 p7 p9 a4 hu
   let p11:=fun hu=>k423 hu p10 p7 a4
   let p12:=fun hu=>k658 hu p8 p7 p6 p10
   let p13:=fun hu=>k621 p12 p10 p8 a2 hu
   let p14:=fun hu=>k627 hu p11 p13 p7 p8 p6 a2
   let p15:=nn (fun hu=>k58 hu p0 p14)
   let p16:=fun hu=>k162 hu a1
   let p17:=nn (fun hu=>k634 p16 hu)
   let p18:=fun hu=>k255 p17 hu
   let p19:=nn (fun hu=>k81 hu p13 p18)
   k256 p15 p19
  have k746:c 46 = 1 → c 6 ≠ 0 → c 55 ≠ 1 → c 53 ≠ 2 → c 44 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k745 hu a0 a1 a2 a3)
   let p1:=fun hu=>k205 p0 hu
   let p2:=nn (fun hu=>k110 hu a2 p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=nn (fun hu=>k501 a0 hu)
   let p5:=fun hu=>k348 p4 hu
   let p6:=fun hu=>k239 hu a0
   let p7:=fun hu=>k376 hu a4 p6
   let p8:=nn (fun hu=>k662 p0 p5 hu p7)
   let p9:=fun hu=>k172 p8 hu
   let p10:=nn (fun hu=>k95 p3 p9 hu)
   let p11:=nn (fun hu=>k696 p0 hu a4 a5)
   let p12:=fun hu=>k192 hu p10
   let p13:=nn (fun hu=>k488 p11 hu p12)
   let p14:=fun hu=>k259 hu p11
   let p15:=fun hu=>k522 hu p14 p9 p1
   let p16:=nn (fun hu=>k10 a1 p15 hu)
   let p17:=fun hu=>k189 p16 hu
   let p18:=fun hu=>k154 p16 hu
   let p19:=fun hu=>k64 p11 hu
   let p20:=fun hu=>k532 p13 p17 p18 p19 hu
   let p21:=fun hu=>k65 p11 hu
   k643 p10 p20 p21 p14
  have k747:c 9 ≠ 2 → c 50 ≠ 0 → c 35 = 0 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 hu a2
   let p1:=fun hu=>k304 hu a2
   let p2:=nn (fun hu=>k15 p1 hu a0)
   let p3:=fun hu=>k188 hu p2
   let p4:=nn (fun hu=>k10 a3 p3 hu)
   let p5:=fun hu=>k301 p4 hu
   let p6:=nn (fun hu=>k35 p0 hu p5)
   let p7:=nn (fun hu=>k488 a2 hu p5)
   let p8:=fun hu=>k154 p4 hu
   let p9:=fun hu=>k64 a2 hu
   let p10:=fun hu=>k532 p7 a0 p8 p9 hu
   let p11:=fun hu=>k65 a2 hu
   let p12:=fun hu=>k643 hu p10 p11 p0
   let p13:=nn (fun hu=>k95 a1 hu p12)
   k191 p6 p13
  have k748:c 35 = 0 → c 6 ≠ 0 → c 55 ≠ 1 → c 21 = 0 → c 52 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k641 p0 hu)
   let p2:=fun hu=>k472 hu p1
   let p3:=nn (fun hu=>k110 hu a2 p2)
   let p4:=fun hu=>k131 hu p3
   let p5:=nn (fun hu=>k747 hu p4 a0 a1)
   let p6:=fun hu=>k18 hu p5
   let p7:=nn (fun hu=>k523 a5 a3 hu p2 p6 a1)
   let p8:=fun hu=>k189 hu p5
   let p9:=nn (fun hu=>k10 a1 hu p8)
   let p10:=fun hu=>k259 hu a0
   let p11:=nn (fun hu=>k522 p9 p10 hu p2)
   let p12:=fun hu=>k172 hu p11
   let p13:=fun hu=>k203 hu p3
   let p14:=nn (fun hu=>k520 p7 p12 p13 hu)
   let p15:=fun hu=>k20 hu p14
   let p16:=fun hu=>k185 p14 hu
   let p17:=fun hu=>k405 hu p15 p16
   let p18:=fun hu=>k311 p5 hu
   let p19:=fun hu=>k521 hu p18 p6 a1
   let p20:=fun hu=>k421 hu p19 p17 p16
   let p21:=fun hu=>k273 a3 hu
   let p22:=nn (fun hu=>k640 p21 hu)
   let p23:=fun hu=>k125 p22 hu
   let p24:=fun hu=>k568 p17 p20 p23 hu
   let p25:=fun hu=>k687 hu p5 a4
   let p26:=fun hu=>k463 hu a3 p17 a4
   k73 p24 p25 p26
  have k749:c 10 ≠ 0 → c 41 ≠ 0 → c 26 ≠ 0 → c 46 ≠ 1 → c 33 ≠ 2 → c 52 ≠ 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 48 ≠ 1 → c 55 = 0 → c 9 = 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k311 a10 hu
   let p1:=fun hu=>k18 hu a10
   let p2:=fun hu=>k521 hu p0 p1 a11
   let p3:=fun hu=>k206 hu a9
   let p4:=fun hu=>k131 hu a9
   let p5:=fun hu=>k111 a9 hu
   let p6:=nn (fun hu=>k732 hu p4 p5 a3 a4 a11 a0 a2 a7)
   let p7:=fun hu=>k211 hu p6
   let p8:=nn (fun hu=>k19 a0 hu p7)
   let p9:=fun hu=>k184 p8 hu
   let p10:=nn (fun hu=>k98 p3 p9 hu)
   let p11:=fun hu=>k318 hu p10
   let p12:=nn (fun hu=>k49 hu p2 p11)
   let p13:=fun hu=>k200 p12 hu
   let p14:=fun hu=>k245 a10 hu
   let p15:=fun hu=>k379 hu p14
   let p16:=fun hu=>k388 hu a5 p13 p2 p15
   let p17:=fun hu=>k203 hu a9
   let p18:=fun hu=>k166 p6 hu
   let p19:=nn (fun hu=>k90 hu a8 p18)
   let p20:=fun hu=>k322 hu p19
   let p21:=fun hu=>k524 hu p17 p20 p7
   let p22:=fun hu=>k679 hu p21 p20
   let p23:=fun hu=>k596 p15 p2 hu a2 a7 p21 p22
   let p24:=fun hu=>k423 hu a1 p23 a6
   let p25:=fun hu=>k686 hu p3 p2 p24 p7
   k73 a1 p16 p25
  have k750:c 49 ≠ 0 → c 49 ≠ 1 → c 41 ≠ 0 → c 52 ≠ 2 → c 47 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k388 hu a3 a0 a5 a4
   let p1:=nn (fun hu=>k93 a0 a1 hu)
   let p2:=fun hu=>k196 hu p1
   k73 a2 p0 p2
  have k751:c 41 ≠ 0 → c 26 ≠ 0 → c 48 ≠ 1 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 55 = 0 → c 9 = 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k84 hu a3
   let p1:=fun hu=>k258 hu a3
   let p2:=fun hu=>k509 hu p0 p1
   let p3:=fun hu=>k226 a3 hu
   let p4:=nn (fun hu=>k749 hu a0 a1 p2 p1 p3 a4 a5 a2 a6 a7 a8)
   let p5:=fun hu=>k246 p4 hu
   let p6:=nn (fun hu=>k638 p5 hu)
   let p7:=fun hu=>k303 hu p6
   let p8:=fun hu=>k453 hu a1 a5
   let p9:=fun hu=>k738 hu p2 p1 p7 p8 a4 a5
   let p10:=fun hu=>k245 a7 hu
   let p11:=fun hu=>k379 hu p10
   let p12:=fun hu=>k311 a7 hu
   let p13:=fun hu=>k18 hu a7
   let p14:=fun hu=>k521 hu p12 p13 a8
   let p15:=nn (fun hu=>k750 hu p9 a0 p3 p11 p14)
   let p16:=fun hu=>k200 hu p15
   let p17:=nn (fun hu=>k49 p16 p14 hu)
   let p18:=fun hu=>k118 hu p15
   let p19:=nn (fun hu=>k442 p4 p18 hu)
   k318 p17 p19
  have k752:c 26 ≠ 0 → c 48 ≠ 1 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 55 = 0 → c 9 = 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k751 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k268 hu p0
   let p2:=fun hu=>k258 hu a2
   let p3:=fun hu=>k453 hu a0 a4
   let p4:=nn (fun hu=>k737 hu p1 p2 p3 a3 a4)
   let p5:=fun hu=>k221 p0 hu
   let p6:=fun hu=>k226 a2 hu
   let p7:=nn (fun hu=>k102 p5 hu p6)
   k138 p4 p7
  have k753:c 48 ≠ 1 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 55 = 0 → c 9 = 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k752 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=nn (fun hu=>k438 p0 hu a3)
   let p2:=fun hu=>k112 a4 hu
   let p3:=fun hu=>k18 hu a5
   let p4:=nn (fun hu=>k523 a3 p1 hu p2 p3 a6)
   let p5:=fun hu=>k203 hu a4
   let p6:=nn (fun hu=>k520 p4 a0 p5 hu)
   let p7:=fun hu=>k20 hu p6
   let p8:=fun hu=>k185 p6 hu
   let p9:=fun hu=>k405 hu p7 p8
   let p10:=fun hu=>k311 a5 hu
   let p11:=fun hu=>k521 hu p10 p3 a6
   let p12:=fun hu=>k421 hu p11 p9 p8
   let p13:=fun hu=>k568 p9 p12 a2 hu
   let p14:=fun hu=>k319 p4 hu
   let p15:=nn (fun hu=>k90 p14 a0 hu)
   let p16:=fun hu=>k166 hu p15
   let p17:=fun hu=>k383 hu p7 p16
   let p18:=fun hu=>k189 hu a5
   let p19:=nn (fun hu=>k10 a6 hu p18)
   let p20:=fun hu=>k300 p19 hu
   let p21:=fun hu=>k121 p0 hu
   let p22:=fun hu=>k44 p0 hu
   let p23:=fun hu=>k671 hu p20 p21 p22
   let p24:=fun hu=>k306 a5 hu
   let p25:=fun hu=>k443 hu p17 a1 a3 p16 p23 p24
   let p26:=fun hu=>k444 p1 p25 hu p9
   let p27:=nn (fun hu=>k73 p13 hu p26)
   let p28:=fun hu=>k349 hu p1
   let p29:=fun hu=>k226 a1 hu
   k418 p27 p28 p25 p29 a2
  have k754:c 55 = 0 → c 50 ≠ 2 → c 9 = 2 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k753 hu a3 a4 a5 a0 a2 a6)
   let p1:=fun hu=>k131 hu a0
   let p2:=nn (fun hu=>k95 p1 hu a1)
   k172 p0 p2
  have k755:c 14 = 0 → c 51 ≠ 2 → c 14 ≠ 2 → c 50 ≠ 2 → c 35 ≠ 2 → c 21 = 0 → c 41 ≠ 0 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=fun hu=>k443 hu p0 a7 a9 a2 a3 a4
   let p2:=fun hu=>k209 hu a0
   let p3:=fun hu=>k405 hu p2 a1
   let p4:=fun hu=>k444 a5 p1 hu p3
   let p5:=nn (fun hu=>k73 a6 hu p4)
   let p6:=fun hu=>k349 hu a5
   let p7:=fun hu=>k226 a7 hu
   k418 p5 p6 p1 p7 a8
  have k756:c 9 = 2 → c 21 = 0 → c 41 ≠ 0 → c 44 = 2 → c 53 ≠ 2 → c 54 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k189 hu a0
   let p1:=nn (fun hu=>k10 a6 hu p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=nn (fun hu=>k453 a1 hu a5)
   let p4:=fun hu=>k121 p3 hu
   let p5:=fun hu=>k44 p3 hu
   let p6:=fun hu=>k671 hu p2 p4 p5
   let p7:=fun hu=>k754 hu p6 a0 a3 a4 a5 a6
   let p8:=fun hu=>k217 p1 hu
   let p9:=nn (fun hu=>k110 p7 p8 hu)
   let p10:=fun hu=>k208 hu p9
   let p11:=fun hu=>k205 hu p9
   let p12:=fun hu=>k306 a0 hu
   let p13:=fun hu=>k755 hu p10 p11 p6 p12 a1 a2 a3 a4 a5
   let p14:=nn (fun hu=>k27 p13 hu p11)
   let p15:=fun hu=>k165 p14 hu
   let p16:=fun hu=>k213 a1 hu
   let p17:=nn (fun hu=>k106 p16 hu a5)
   let p18:=fun hu=>k266 hu p17
   let p19:=fun hu=>k472 p9 hu
   let p20:=nn (fun hu=>k641 hu p19)
   let p21:=fun hu=>k157 hu p20
   let p22:=nn (fun hu=>k675 p15 hu p13 p18 p4 p5 p21)
   let p23:=fun hu=>k20 hu p22
   let p24:=fun hu=>k383 hu p23 p11
   let p25:=fun hu=>k443 hu p24 a3 a5 p11 p6 p12
   let p26:=fun hu=>k405 hu p23 p10
   let p27:=fun hu=>k444 a1 p25 hu p26
   let p28:=nn (fun hu=>k73 a2 hu p27)
   let p29:=fun hu=>k349 hu a1
   let p30:=fun hu=>k226 a3 hu
   k418 p28 p29 p25 p30 a4
  have k757:c 10 ≠ 0 → c 8 = 0 → c 49 ≠ 2 → c 41 ≠ 1 → c 54 = 1 → c 40 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 44 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k405 a1 a0 hu)
   let p1:=fun hu=>k289 hu a4
   let p2:=fun hu=>k185 hu p0
   let p3:=nn (fun hu=>k645 a1 a0 a2 hu)
   let p4:=fun hu=>k50 p3 hu
   let p5:=fun hu=>k220 hu a9
   let p6:=nn (fun hu=>k635 hu p5)
   let p7:=fun hu=>k307 p6 hu
   let p8:=fun hu=>k226 a9 hu
   let p9:=fun hu=>k724 p0 p1 p2 a10 hu a3 p4 p7 p8
   let p10:=fun hu=>k208 p0 hu
   let p11:=nn (fun hu=>k110 hu p9 p10)
   let p12:=fun hu=>k131 hu p11
   let p13:=nn (fun hu=>k95 p12 hu a7)
   let p14:=fun hu=>k172 hu p13
   let p15:=fun hu=>k203 hu p11
   let p16:=fun hu=>k266 hu a4
   let p17:=fun hu=>k152 hu p3
   let p18:=fun hu=>k747 a8 p12 hu p17
   k675 p14 p2 p15 p16 a5 a6 p18
  have k758:c 51 = 2 → c 41 = 2 → c 15 ≠ 1 → c 21 = 0 → c 40 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 44 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=fun hu=>k101 hu a0
   let p2:=nn (fun hu=>k515 a1 a3 p1 hu a2)
   let p3:=fun hu=>k353 p2 hu
   let p4:=fun hu=>k361 a1 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k152 hu p2
   let p8:=nn (fun hu=>k523 a9 a3 hu p0 p6 p7)
   let p9:=fun hu=>k213 a3 hu
   let p10:=nn (fun hu=>k106 p9 hu a9)
   let p11:=fun hu=>k289 hu p10
   let p12:=fun hu=>k185 hu a0
   let p13:=fun hu=>k76 hu a1
   let p14:=fun hu=>k50 p2 hu
   let p15:=fun hu=>k220 hu a8
   let p16:=nn (fun hu=>k635 hu p15)
   let p17:=fun hu=>k307 p16 hu
   let p18:=fun hu=>k223 a1 hu
   let p19:=fun hu=>k724 a0 p11 p12 a9 hu p13 p14 p17 p18
   let p20:=nn (fun hu=>k110 hu p19 p0)
   let p21:=fun hu=>k131 hu p20
   let p22:=nn (fun hu=>k95 p21 hu a6)
   let p23:=fun hu=>k172 hu p22
   let p24:=fun hu=>k203 hu p20
   k520 p8 p23 p24 p12
  have k759:c 55 = 0 → c 14 ≠ 0 → c 10 ≠ 2 → c 29 ≠ 1 → c 40 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k95 p0 hu a6)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k216 hu a0
   let p4:=fun hu=>k747 a7 p0 hu p3
   k675 p2 a2 a1 a3 a4 a5 p4
  have k760:c 15 ≠ 1 → c 21 = 0 → c 41 ≠ 0 → c 40 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 44 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k226 a7 hu
   let p1:=fun hu=>k433 a1 a0 hu p0
   let p2:=nn (fun hu=>k73 a2 p1 hu)
   let p3:=fun hu=>k349 hu a1
   let p4:=fun hu=>k273 a1 hu
   let p5:=nn (fun hu=>k640 p4 hu)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k417 p2 p3 a0 hu p6)
   let p8:=fun hu=>k196 p2 hu
   let p9:=fun hu=>k213 a1 hu
   let p10:=nn (fun hu=>k106 p9 hu a8)
   let p11:=nn (fun hu=>k757 hu p7 p8 p1 p10 a3 a4 a5 a6 a7 a8)
   let p12:=fun hu=>k209 p11 hu
   let p13:=fun hu=>k20 p11 hu
   let p14:=fun hu=>k266 hu p10
   let p15:=fun hu=>k759 hu p12 p13 p14 a3 a4 a5 a6
   let p16:=fun hu=>k183 p11 hu
   let p17:=fun hu=>k758 hu p2 a0 a1 a3 a4 a5 a6 a7 a8
   let p18:=nn (fun hu=>k98 p16 hu p17)
   let p19:=fun hu=>k207 p18 hu
   let p20:=nn (fun hu=>k110 p15 p19 hu)
   let p21:=fun hu=>k205 hu p20
   let p22:=nn (fun hu=>k27 p12 hu p21)
   let p23:=fun hu=>k165 p22 hu
   let p24:=fun hu=>k472 p20 hu
   let p25:=nn (fun hu=>k641 hu p24)
   let p26:=fun hu=>k157 hu p25
   k675 p23 p13 p12 p14 a3 a4 p26
  have k761:c 21 = 0 → c 41 ≠ 0 → c 40 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 44 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k760 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k276 p0 hu
   let p2:=fun hu=>k258 hu a6
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k229 hu p3
   let p5:=fun hu=>k213 a0 hu
   let p6:=nn (fun hu=>k106 p5 hu a7)
   let p7:=fun hu=>k289 hu p6
   let p8:=fun hu=>k349 hu a0
   let p9:=fun hu=>k127 hu p0
   let p10:=nn (fun hu=>k22 p8 p9 hu)
   let p11:=fun hu=>k142 hu p10
   k5 p4 p7 p11
  have k762:c 28 ≠ 1 → c 31 ≠ 1 → c 51 ≠ 0 → c 10 ≠ 2 → c 41 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k686 hu a2 a0 a1 a3
   let p1:=nn (fun hu=>k73 a4 hu p0)
   let p2:=fun hu=>k226 a5 hu
   let p3:=fun hu=>k220 hu a5
   let p4:=nn (fun hu=>k635 hu p3)
   let p5:=fun hu=>k307 p4 hu
   let p6:=nn (fun hu=>k388 p1 p2 hu a0 p5)
   let p7:=fun hu=>k200 hu p6
   let p8:=nn (fun hu=>k49 p7 a0 hu)
   let p9:=fun hu=>k118 hu p6
   let p10:=nn (fun hu=>k483 hu p9 a2 a3)
   k318 p8 p10
  have k763:c 28 = 1 → c 33 = 0 → c 41 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 a0 hu
   let p1:=fun hu=>k220 hu a3
   let p2:=nn (fun hu=>k635 hu p1)
   let p3:=fun hu=>k307 p2 hu
   let p4:=fun hu=>k226 a3 hu
   let p5:=fun hu=>k582 hu p3 a2 p4
   let p6:=nn (fun hu=>k77 hu p0 p5)
   let p7:=fun hu=>k341 p6 hu
   let p8:=fun hu=>k275 hu a1
   let p9:=fun hu=>k716 p3 hu a1 p4 a0 a2
   let p10:=fun hu=>k586 hu a1 p8 p5 p9 a0 a2 p4
   k88 p7 p3 p10
  have k764:c 53 = 2 → c 54 ≠ 2 → c 41 ≠ 1 → c 28 = 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 a3 hu
   let p1:=fun hu=>k220 hu a4
   let p2:=nn (fun hu=>k635 hu p1)
   let p3:=fun hu=>k307 p2 hu
   let p4:=fun hu=>k201 a3 hu
   let p5:=fun hu=>k382 hu a2 a0
   let p6:=nn (fun hu=>k93 hu p4 p5)
   let p7:=fun hu=>k194 hu p6
   let p8:=fun hu=>k226 a4 hu
   let p9:=fun hu=>k582 hu p3 p7 p8
   let p10:=nn (fun hu=>k77 hu p0 p9)
   let p11:=fun hu=>k309 hu p10
   let p12:=fun hu=>k602 hu p11 p9 p3
   let p13:=fun hu=>k125 hu a0
   let p14:=nn (fun hu=>k640 hu p13)
   let p15:=fun hu=>k273 hu p14
   let p16:=fun hu=>k438 hu p15 a1
   let p17:=fun hu=>k613 p12 hu a0 a1 p16
   let p18:=fun hu=>k84 hu a4
   let p19:=fun hu=>k258 hu a4
   let p20:=fun hu=>k509 hu p18 p19
   let p21:=nn (fun hu=>k584 p17 p16 a1 hu p20 p12 p9 a3)
   let p22:=fun hu=>k763 a3 hu p7 a4
   let p23:=nn (fun hu=>k58 p22 hu p19)
   let p24:=fun hu=>k230 hu p23
   let p25:=fun hu=>k153 hu a3
   let p26:=nn (fun hu=>k10 p17 p25 hu)
   let p27:=fun hu=>k189 p26 hu
   let p28:=nn (fun hu=>k521 a3 p9 hu p17)
   let p29:=nn (fun hu=>k691 p28 p3 p9 hu)
   let p30:=nn (fun hu=>k747 p27 hu p29 p17)
   let p31:=fun hu=>k97 p30 hu
   let p32:=fun hu=>k437 hu p15 a1 p31 p12
   k507 p21 p24 p32 a1
  have k765:c 41 ≠ 0 → c 33 = 1 → c 54 ≠ 2 → c 41 ≠ 1 → c 28 = 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k201 a4 hu
   let p1:=nn (fun hu=>k73 a0 a3 hu)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k93 hu p0 p2)
   let p4:=fun hu=>k285 hu p3
   let p5:=fun hu=>k764 hu a2 a3 a4 a5
   let p6:=fun hu=>k398 hu p4 p5
   let p7:=fun hu=>k270 hu p1
   let p8:=fun hu=>k276 hu a1
   let p9:=nn (fun hu=>k416 p6 p7 hu p8 p5)
   let p10:=fun hu=>k140 hu p9
   let p11:=fun hu=>k230 hu a1
   let p12:=nn (fun hu=>k5 p10 p11 hu)
   let p13:=fun hu=>k237 p12 hu
   let p14:=fun hu=>k317 a4 hu
   let p15:=fun hu=>k50 hu a4
   let p16:=fun hu=>k515 p1 hu p14 p15 p8
   let p17:=fun hu=>k239 a1 hu
   let p18:=fun hu=>k438 hu p16 a2
   let p19:=fun hu=>k354 a4 hu
   let p20:=fun hu=>k361 p1 hu
   let p21:=nn (fun hu=>k77 hu p19 p20)
   let p22:=fun hu=>k309 hu p21
   let p23:=fun hu=>k599 hu p11 p16 a2
   let p24:=fun hu=>k615 p8 hu p17 p23 p16
   let p25:=fun hu=>k602 hu p22 p20 p24
   let p26:=nn (fun hu=>k584 hu p18 a2 p13 p17 p25 p20 a4)
   let p27:=fun hu=>k689 p26 p24 p20 p18 hu a2
   let p28:=nn (fun hu=>k585 hu p18 a2 p13 p17 p25 p20 a4)
   let p29:=fun hu=>k192 p28 hu
   let p30:=nn (fun hu=>k439 p13 p16 hu p17 a2 p27 p29 p25)
   let p31:=fun hu=>k583 hu p18 p25 p20 a4
   k540 p30 p27 p31 p14
  have k766:c 6 = 0 → c 0 ≠ 2 → c 42 ≠ 0 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 a0 hu
   let p1:=fun hu=>k12 a0 hu
   let p2:=nn (fun hu=>k419 a3 a2 p1 hu)
   let p3:=fun hu=>k292 p2 hu
   let p4:=nn (fun hu=>k641 hu p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k669 hu a1 p5
   let p7:=nn (fun hu=>k35 p0 p6 hu)
   let p8:=fun hu=>k187 a0 hu
   let p9:=fun hu=>k245 hu p2
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k305 p10 hu
   let p12:=nn (fun hu=>k63 p5 p11 hu)
   k261 p7 p12
  have k767:c 33 = 1 → c 54 ≠ 2 → c 41 ≠ 1 → c 28 = 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k765 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k359 p0 hu
   let p2:=fun hu=>k354 a3 hu
   let p3:=nn (fun hu=>k77 p1 p2 hu)
   let p4:=fun hu=>k276 hu a0
   let p5:=fun hu=>k268 hu p0
   let p6:=fun hu=>k764 hu a1 a2 a3 a4
   let p7:=fun hu=>k230 hu a0
   let p8:=nn (fun hu=>k722 hu p4 p5 p6 p7 a1)
   let p9:=nn (fun hu=>k453 p8 hu a1)
   let p10:=fun hu=>k155 hu p9
   let p11:=nn (fun hu=>k632 p10 hu)
   let p12:=fun hu=>k264 hu p11
   let p13:=fun hu=>k766 hu p12 p1 a3
   let p14:=fun hu=>k220 hu a4
   let p15:=nn (fun hu=>k635 hu p14)
   let p16:=fun hu=>k307 p15 hu
   let p17:=fun hu=>k226 a4 hu
   let p18:=fun hu=>k723 p3 p13 p6 p7 a1 hu p16 p17
   let p19:=fun hu=>k153 hu a3
   let p20:=nn (fun hu=>k10 p13 p19 hu)
   let p21:=fun hu=>k218 p20 hu
   let p22:=nn (fun hu=>k110 hu p18 p21)
   let p23:=fun hu=>k203 hu p22
   let p24:=fun hu=>k213 p8 hu
   let p25:=nn (fun hu=>k106 p24 hu a1)
   let p26:=fun hu=>k266 hu p25
   let p27:=fun hu=>k121 p9 hu
   let p28:=fun hu=>k44 p9 hu
   let p29:=fun hu=>k221 p0 hu
   let p30:=fun hu=>k748 hu p13 p18 p8 p29 a1
   let p31:=fun hu=>k669 hu p12 p30
   let p32:=fun hu=>k671 hu p31 p27 p28
   let p33:=fun hu=>k311 hu p3
   let p34:=nn (fun hu=>k759 p22 p23 hu p26 p27 p28 p32 p33)
   let p35:=nn (fun hu=>k620 a3 p13 hu p18)
   k185 p34 p35
  have k768:c 54 ≠ 2 → c 41 ≠ 1 → c 28 = 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k767 hu a0 a1 a2 a3
   let p1:=fun hu=>k258 hu a3
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=nn (fun hu=>k763 a2 p2 hu a3)
   let p4:=fun hu=>k359 p3 hu
   let p5:=fun hu=>k354 a2 hu
   let p6:=nn (fun hu=>k77 p4 p5 hu)
   let p7:=fun hu=>k275 hu p2
   let p8:=fun hu=>k194 p3 hu
   let p9:=fun hu=>k75 p3 hu
   let p10:=fun hu=>k739 a3 p2 p8 p9 hu
   let p11:=nn (fun hu=>k30 p7 p10 hu)
   let p12:=fun hu=>k268 hu p3
   let p13:=fun hu=>k764 hu a0 a1 a2 a3
   let p14:=nn (fun hu=>k736 p11 p12 hu p13 a0)
   let p15:=nn (fun hu=>k453 p14 hu a0)
   let p16:=fun hu=>k155 hu p15
   let p17:=nn (fun hu=>k632 p16 hu)
   let p18:=fun hu=>k264 hu p17
   let p19:=fun hu=>k766 hu p18 p4 a2
   let p20:=fun hu=>k226 a3 hu
   let p21:=nn (fun hu=>k575 p3 hu p7 p20)
   let p22:=nn (fun hu=>k389 p21 p7 hu p13)
   let p23:=fun hu=>k141 hu p22
   let p24:=fun hu=>k220 hu a3
   let p25:=nn (fun hu=>k635 hu p24)
   let p26:=fun hu=>k307 p25 hu
   let p27:=fun hu=>k723 p6 p19 p13 p23 a0 hu p26 p20
   let p28:=fun hu=>k153 hu a2
   let p29:=nn (fun hu=>k10 p19 p28 hu)
   let p30:=fun hu=>k218 p29 hu
   let p31:=nn (fun hu=>k110 hu p27 p30)
   let p32:=fun hu=>k203 hu p31
   let p33:=fun hu=>k213 p14 hu
   let p34:=nn (fun hu=>k106 p33 hu a0)
   let p35:=fun hu=>k266 hu p34
   let p36:=fun hu=>k121 p15 hu
   let p37:=fun hu=>k44 p15 hu
   let p38:=fun hu=>k221 p3 hu
   let p39:=fun hu=>k748 hu p19 p27 p14 p38 a0
   let p40:=fun hu=>k669 hu p18 p39
   let p41:=fun hu=>k671 hu p40 p36 p37
   let p42:=fun hu=>k311 hu p6
   let p43:=nn (fun hu=>k759 p31 p32 hu p35 p36 p37 p41 p42)
   let p44:=nn (fun hu=>k620 a2 p19 hu p27)
   k185 p43 p44
  have k769:c 33 = 0 → c 2 ≠ 2 → c 52 ≠ 2 → c 53 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k575 a4 hu p0 a2)
   let p2:=fun hu=>k229 hu a0
   let p3:=nn (fun hu=>k5 p2 hu a1)
   let p4:=fun hu=>k141 p3 hu
   k389 p1 p0 p4 a3
  have k770:c 40 ≠ 0 → c 48 ≠ 0 → c 27 ≠ 0 → c 55 = 0 → c 51 = 2 → c 55 ≠ 1 → c 26 ≠ 2 → c 50 ≠ 0 → c 17 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k203 hu a3
   let p1:=fun hu=>k185 hu a4
   let p2:=fun hu=>k671 hu a8 a0 a6
   let p3:=nn (fun hu=>k759 a3 p0 p1 hu a0 a6 p2 a9)
   let p4:=fun hu=>k357 hu p3
   let p5:=nn (fun hu=>k45 a2 p4 hu)
   let p6:=nn (fun hu=>k95 a7 hu p2)
   let p7:=fun hu=>k172 hu p6
   let p8:=fun hu=>k569 p5 p7 hu
   let p9:=nn (fun hu=>k90 a1 p7 hu)
   let p10:=fun hu=>k166 hu p9
   k657 a4 a5 p8 p10
  have k771:c 29 = 1 → c 48 ≠ 0 → c 27 ≠ 0 → c 51 = 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu a0
   let p1:=nn (fun hu=>k45 a2 p0 hu)
   let p2:=fun hu=>k320 a0 hu
   let p3:=fun hu=>k569 p1 p2 hu
   let p4:=nn (fun hu=>k90 a1 p2 hu)
   let p5:=fun hu=>k166 hu p4
   k657 a3 a4 p3 p5
  have k772:c 6 ≠ 0 → c 28 = 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k50 hu a1
   let p1:=fun hu=>k717 p0 a3 hu
   let p2:=nn (fun hu=>k620 a1 a0 hu p1)
   let p3:=fun hu=>k185 hu p2
   let p4:=fun hu=>k267 hu a3
   let p5:=fun hu=>k290 hu a3
   let p6:=fun hu=>k153 hu a1
   let p7:=nn (fun hu=>k10 a0 p6 hu)
   let p8:=fun hu=>k218 p7 hu
   let p9:=nn (fun hu=>k110 hu p1 p8)
   let p10:=fun hu=>k203 hu p9
   let p11:=fun hu=>k570 hu p5 p10 a2 p3
   let p12:=fun hu=>k720 hu p3 p4 p11
   let p13:=fun hu=>k771 hu p12 p11 p2 p1
   let p14:=nn (fun hu=>k52 hu p13 p4)
   let p15:=fun hu=>k134 p14 hu
   let p16:=fun hu=>k109 hu a3
   let p17:=fun hu=>k301 p7 hu
   let p18:=fun hu=>k189 p7 hu
   let p19:=fun hu=>k519 hu p1 a0 p17
   let p20:=fun hu=>k747 p18 p19 hu a0
   let p21:=nn (fun hu=>k566 hu p3 p14 p4 p16 p8 a0 p17 p20)
   let p22:=fun hu=>k327 hu p21
   let p23:=nn (fun hu=>k71 p15 hu p22)
   let p24:=fun hu=>k282 hu a3
   let p25:=nn (fun hu=>k671 p21 hu p15 p24)
   let p26:=nn (fun hu=>k669 p25 hu p20)
   let p27:=fun hu=>k3 hu p26
   k567 p23 p24 p27
  have k773:c 28 = 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k772 hu a0 a1 a2)
   let p1:=fun hu=>k216 p0 hu
   let p2:=fun hu=>k50 hu a0
   let p3:=fun hu=>k717 p2 a2 hu
   let p4:=fun hu=>k153 hu a0
   let p5:=fun hu=>k187 p0 hu
   let p6:=fun hu=>k642 hu p1 p4 p5 a2
   k110 p1 p3 p6
  have k774:c 6 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=fun hu=>k152 a0 hu
   let p2:=fun hu=>k717 p1 a1 hu
   let p3:=fun hu=>k11 a0 hu
   let p4:=fun hu=>k187 a0 hu
   let p5:=fun hu=>k642 hu p0 p3 p4 a1
   k110 p0 p2 p5
  have k775:c 14 ≠ 0 → c 29 = 0 → c 10 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k27 a0 hu a3)
   let p1:=fun hu=>k165 p0 hu
   k520 a1 p1 a0 a2
  have k776:c 41 = 0 → c 8 ≠ 0 → c 49 ≠ 2 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k568 a1 a2 hu a0)
   let p1:=fun hu=>k125 hu p0
   let p2:=nn (fun hu=>k640 hu p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k215 hu a4
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k350 hu p5
   let p7:=fun hu=>k315 hu p0
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k140 hu p8
   let p10:=fun hu=>k290 hu a4
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k230 p11 hu
   let p13:=fun hu=>k126 p8 hu
   let p14:=nn (fun hu=>k420 a2 hu a0 a1)
   let p15:=fun hu=>k160 hu p14
   let p16:=nn (fun hu=>k30 p13 p15 hu)
   let p17:=fun hu=>k277 p16 hu
   k58 a3 p12 p17
  have k777:c 8 ≠ 0 → c 52 ≠ 0 → c 41 ≠ 1 → c 49 ≠ 2 → c 51 ≠ 2 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k776 hu a0 a3 a5 a6
   let p1:=nn (fun hu=>k73 p0 a2 hu)
   let p2:=fun hu=>k223 p1 hu
   let p3:=nn (fun hu=>k102 a1 hu p2)
   let p4:=fun hu=>k138 hu p3
   let p5:=fun hu=>k215 hu a6
   let p6:=nn (fun hu=>k630 p1 hu p4 p5 a0)
   let p7:=fun hu=>k773 hu a5 a6
   let p8:=fun hu=>k774 hu a6
   let p9:=fun hu=>k631 hu a6 p0 a0 p7 a4 p8
   let p10:=nn (fun hu=>k58 a5 p9 hu)
   let p11:=fun hu=>k277 hu p10
   let p12:=nn (fun hu=>k30 hu p4 p11)
   k126 p6 p12
  have k778:c 28 ≠ 0 → c 55 = 2 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k774 hu a3
   let p1:=fun hu=>k218 hu a1
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k773 hu a2 a3
   let p5:=nn (fun hu=>k49 a0 p4 hu)
   let p6:=fun hu=>k355 p5 hu
   let p7:=fun hu=>k595 hu p3 p6
   let p8:=nn (fun hu=>k428 a3 a1 hu)
   let p9:=fun hu=>k199 p8 hu
   let p10:=nn (fun hu=>k88 hu p7 p9)
   let p11:=fun hu=>k149 p10 hu
   let p12:=fun hu=>k245 hu p8
   let p13:=nn (fun hu=>k15 hu p3 p12)
   let p14:=fun hu=>k309 p13 hu
   let p15:=nn (fun hu=>k77 p14 hu p6)
   let p16:=fun hu=>k360 hu p15
   let p17:=fun hu=>k202 p5 hu
   let p18:=fun hu=>k208 hu a1
   let p19:=nn (fun hu=>k777 hu p11 p16 p17 p18 a2 a3)
   let p20:=nn (fun hu=>k405 p19 hu p18)
   let p21:=fun hu=>k381 p19 p16 hu
   let p22:=fun hu=>k290 hu a3
   let p23:=fun hu=>k267 hu a3
   let p24:=fun hu=>k394 hu p21 p22 p23 a1 p7
   let p25:=fun hu=>k205 hu a1
   k378 p20 p24 p25
  have k779:c 10 = 0 → c 55 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a1
   let p1:=nn (fun hu=>k442 a0 hu p0)
   let p2:=fun hu=>k574 p1 a2 hu a0
   let p3:=fun hu=>k205 hu a1
   let p4:=nn (fun hu=>k378 a0 hu p3)
   let p5:=fun hu=>k393 hu p4
   let p6:=nn (fun hu=>k45 p2 hu p5)
   let p7:=fun hu=>k209 a0 hu
   let p8:=fun hu=>k20 a0 hu
   let p9:=fun hu=>k775 p7 hu p8 p3
   let p10:=fun hu=>k267 hu a2
   let p11:=nn (fun hu=>k52 p9 hu p10)
   k357 p6 p11
  have k780:c 55 = 2 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k779 hu a0 a2
   let p1:=fun hu=>k208 hu a0
   let p2:=fun hu=>k405 hu p0 p1
   let p3:=nn (fun hu=>k778 hu a0 a1 a2)
   let p4:=fun hu=>k353 p3 hu
   let p5:=fun hu=>k773 hu a1 a2
   let p6:=fun hu=>k629 hu p4 p2 p5 p1
   let p7:=fun hu=>k421 hu p5 p2 p1
   let p8:=nn (fun hu=>k777 p2 hu p6 p7 p1 a1 a2)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k774 hu a2
   let p11:=fun hu=>k218 hu a0
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k188 p12 hu
   let p14:=fun hu=>k776 hu p2 p7 a1 a2
   let p15:=nn (fun hu=>k73 p14 p6 hu)
   let p16:=fun hu=>k361 p15 hu
   let p17:=fun hu=>k595 hu p13 p16
   let p18:=nn (fun hu=>k428 a2 a0 hu)
   let p19:=fun hu=>k199 p18 hu
   k88 p9 p17 p19
  have k781:c 8 ≠ 0 → c 51 ≠ 2 → c 55 ≠ 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k773 hu a3 a4
   let p1:=fun hu=>k421 hu p0 a0 a1
   let p2:=fun hu=>k776 hu a0 p1 a3 a4
   let p3:=fun hu=>k774 hu a4
   let p4:=fun hu=>k631 hu a4 p2 a0 p0 a1 p3
   let p5:=nn (fun hu=>k58 a3 p4 hu)
   let p6:=fun hu=>k658 hu p0 a0 a1 p2
   let p7:=fun hu=>k621 p6 p2 p0 p3 hu
   let p8:=nn (fun hu=>k627 p5 hu p7 a0 p0 a1 p3)
   let p9:=fun hu=>k780 hu a3 a4
   let p10:=nn (fun hu=>k110 hu a2 p9)
   let p11:=fun hu=>k206 hu p10
   let p12:=nn (fun hu=>k98 p11 hu a1)
   let p13:=fun hu=>k338 hu p12
   let p14:=nn (fun hu=>k14 a0 p13 hu)
   let p15:=fun hu=>k279 p14 hu
   let p16:=nn (fun hu=>k637 hu p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=nn (fun hu=>k398 p8 p17 hu)
   let p19:=fun hu=>k277 hu p5
   let p20:=fun hu=>k55 hu p8
   let p21:=fun hu=>k269 p8 hu
   k549 p18 p11 p3 p0 p19 p20 p21
  have k782:c 14 ≠ 2 → c 27 ≠ 0 → c 10 = 0 → c 14 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k378 a2 hu a0)
   let p1:=fun hu=>k393 hu p0
   let p2:=nn (fun hu=>k45 a1 hu p1)
   let p3:=nn (fun hu=>k27 a3 hu a0)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k20 a2 hu
   let p6:=fun hu=>k520 hu p4 a3 p5
   let p7:=nn (fun hu=>k52 p6 hu a4)
   k357 p2 p7
  have k783:c 48 = 1 → c 50 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 hu a0
   let p1:=fun hu=>k267 hu a2
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k172 a0 hu
   let p5:=nn (fun hu=>k95 a1 p4 hu)
   let p6:=fun hu=>k327 hu p5
   let p7:=nn (fun hu=>k71 p3 hu p6)
   let p8:=fun hu=>k282 hu a2
   let p9:=nn (fun hu=>k567 p7 p8 hu)
   let p10:=fun hu=>k774 hu a2
   let p11:=nn (fun hu=>k671 p5 hu p3 p8)
   let p12:=fun hu=>k300 hu p11
   let p13:=nn (fun hu=>k10 p10 p12 hu)
   let p14:=fun hu=>k189 p13 hu
   let p15:=fun hu=>k154 p13 hu
   let p16:=fun hu=>k260 p11 hu
   k532 p9 p14 p15 p16 p7
  have k784:c 51 ≠ 2 → c 48 = 0 → c 55 ≠ 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k781 hu a0 a2 a3 a4)
   let p1:=nn (fun hu=>k405 p0 hu a0)
   let p2:=fun hu=>k267 hu a4
   let p3:=fun hu=>k574 p0 a4 hu p1
   let p4:=nn (fun hu=>k720 a1 hu p2 p3)
   k20 p1 p4
  have k785:c 48 = 0 → c 55 ≠ 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k784 hu a0 a1 a2 a3)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k267 hu a3
   let p3:=fun hu=>k290 hu a3
   let p4:=fun hu=>k164 hu a0
   let p5:=fun hu=>k570 hu p3 p4 a2 p1
   k720 a0 p1 p2 p5
  have k786:c 51 = 2 → c 55 ≠ 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k785 hu a1 a2 a3
   let p1:=fun hu=>k290 hu a3
   let p2:=fun hu=>k208 a0 hu
   let p3:=nn (fun hu=>k110 hu a1 p2)
   let p4:=fun hu=>k203 hu p3
   let p5:=fun hu=>k185 hu a0
   let p6:=fun hu=>k570 hu p1 p4 a2 p5
   let p7:=fun hu=>k771 hu p0 p6 a0 a1
   let p8:=fun hu=>k267 hu a3
   let p9:=nn (fun hu=>k52 hu p7 p8)
   let p10:=fun hu=>k131 hu p3
   let p11:=fun hu=>k783 hu p10 a3
   k520 p9 p11 p4 p5
  have k787:c 55 ≠ 1 → c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k785 hu a0 a1 a2
   let p1:=fun hu=>k780 hu a1 a2
   let p2:=nn (fun hu=>k110 hu a0 p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=fun hu=>k783 hu p3 a2
   let p5:=nn (fun hu=>k90 p0 p4 hu)
   let p6:=fun hu=>k166 hu p5
   let p7:=fun hu=>k786 hu a0 a1 a2
   let p8:=nn (fun hu=>k781 hu p7 a0 a1 a2)
   let p9:=nn (fun hu=>k405 p8 hu p7)
   let p10:=fun hu=>k574 p8 a2 hu p9
   let p11:=fun hu=>k203 hu p2
   let p12:=fun hu=>k267 hu a2
   k782 p6 p10 p9 p11 p12
  have k788:c 27 ≠ 0 → c 55 = 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k717 hu a2 a1)
   let p1:=fun hu=>k316 p0 hu
   let p2:=fun hu=>k207 hu a1
   let p3:=nn (fun hu=>k98 p1 p2 hu)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k267 hu a2
   let p6:=fun hu=>k720 hu p4 p5 a0
   let p7:=nn (fun hu=>k721 a2 a1 a0 hu)
   let p8:=nn (fun hu=>k379 p7 hu)
   let p9:=fun hu=>k292 p8 hu
   let p10:=nn (fun hu=>k641 hu p9)
   let p11:=fun hu=>k157 hu p10
   let p12:=fun hu=>k109 hu a2
   let p13:=fun hu=>k774 hu a2
   let p14:=nn (fun hu=>k526 hu p11 a1 p5 p12 p13)
   let p15:=fun hu=>k97 hu p14
   let p16:=fun hu=>k783 hu p15 a2
   let p17:=fun hu=>k173 hu p14
   k90 p6 p16 p17
  have k789:c 33 ≠ 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k787 hu a0 a1)
   let p1:=nn (fun hu=>k788 hu p0 a1)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k290 hu a1
   let p4:=nn (fun hu=>k717 hu a1 p0)
   let p5:=fun hu=>k316 p4 hu
   let p6:=fun hu=>k207 hu p0
   let p7:=nn (fun hu=>k98 p5 p6 hu)
   let p8:=fun hu=>k185 hu p7
   let p9:=nn (fun hu=>k570 p1 p3 hu a0 p8)
   let p10:=fun hu=>k164 p9 hu
   let p11:=fun hu=>k356 p1 hu
   let p12:=fun hu=>k267 hu a1
   let p13:=nn (fun hu=>k52 p11 hu p12)
   let p14:=fun hu=>k320 p13 hu
   let p15:=nn (fun hu=>k90 p10 p14 hu)
   let p16:=fun hu=>k324 hu p15
   let p17:=nn (fun hu=>k67 p2 hu p16)
   let p18:=fun hu=>k115 p9 hu
   let p19:=fun hu=>k28 p9 hu
   let p20:=nn (fun hu=>k385 p18 p14 p2 hu p19)
   let p21:=fun hu=>k47 p1 hu
   let p22:=fun hu=>k774 hu a1
   let p23:=fun hu=>k353 p4 hu
   let p24:=fun hu=>k780 hu a0 a1
   let p25:=nn (fun hu=>k525 p1 p24 hu p22 p20 p8)
   let p26:=fun hu=>k310 p25 hu
   let p27:=nn (fun hu=>k77 p23 p26 hu)
   let p28:=fun hu=>k343 p27 hu
   let p29:=fun hu=>k217 hu p0
   let p30:=nn (fun hu=>k10 p22 p29 hu)
   let p31:=fun hu=>k189 p30 hu
   let p32:=fun hu=>k173 p15 hu
   let p33:=fun hu=>k109 hu a1
   let p34:=nn (fun hu=>k526 p32 hu p0 p12 p33 p22)
   let p35:=nn (fun hu=>k747 p31 hu p34 p22)
   k550 p17 p20 p21 p22 p28 p8 p0 p35
  have k790:c 48 ≠ 0 → c 55 = 1 → c 27 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 a2 hu
   let p1:=fun hu=>k356 a2 hu
   let p2:=fun hu=>k267 hu a3
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k320 p3 hu
   let p5:=nn (fun hu=>k90 a0 p4 hu)
   let p6:=fun hu=>k324 hu p5
   let p7:=nn (fun hu=>k67 p0 hu p6)
   let p8:=fun hu=>k166 hu p5
   let p9:=fun hu=>k111 hu a1
   let p10:=fun hu=>k207 hu a1
   let p11:=fun hu=>k540 hu p8 p9 p10
   let p12:=nn (fun hu=>k384 p7 p11 hu)
   let p13:=fun hu=>k47 a2 hu
   let p14:=fun hu=>k774 hu a3
   let p15:=nn (fun hu=>k717 hu a3 a1)
   let p16:=fun hu=>k353 p15 hu
   let p17:=fun hu=>k109 hu a3
   let p18:=nn (fun hu=>k527 a1 a0 p2 p17 hu p14)
   let p19:=fun hu=>k310 p18 hu
   let p20:=nn (fun hu=>k77 p16 p19 hu)
   let p21:=fun hu=>k343 p20 hu
   let p22:=fun hu=>k316 p15 hu
   let p23:=nn (fun hu=>k98 p22 p10 hu)
   let p24:=fun hu=>k185 hu p23
   let p25:=fun hu=>k217 hu a1
   let p26:=nn (fun hu=>k10 p14 p25 hu)
   let p27:=fun hu=>k189 p26 hu
   let p28:=fun hu=>k173 p5 hu
   let p29:=nn (fun hu=>k526 p28 hu a1 p2 p17 p14)
   let p30:=nn (fun hu=>k747 p27 hu p29 p14)
   k550 p7 p12 p13 p14 p21 p24 a1 p30
  have k791:c 55 = 1 → c 27 = 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k789 hu a2)
   let p1:=fun hu=>k290 hu a2
   let p2:=fun hu=>k232 a1 hu
   let p3:=nn (fun hu=>k790 hu a0 a1 a2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k168 a1 hu
   let p6:=nn (fun hu=>k717 hu a2 a0)
   let p7:=fun hu=>k316 p6 hu
   let p8:=fun hu=>k207 hu a0
   let p9:=nn (fun hu=>k98 p7 p8 hu)
   let p10:=fun hu=>k185 hu p9
   let p11:=fun hu=>k524 hu p4 p5 p10
   let p12:=fun hu=>k501 hu p11
   let p13:=nn (fun hu=>k86 p2 p12 hu)
   let p14:=fun hu=>k59 p0 hu
   let p15:=nn (fun hu=>k377 p13 hu p14)
   let p16:=fun hu=>k226 p15 hu
   let p17:=fun hu=>k200 p6 hu
   let p18:=fun hu=>k50 p6 hu
   let p19:=fun hu=>k719 hu a1 a2 a0
   let p20:=fun hu=>k388 hu p16 p17 p18 p19
   let p21:=fun hu=>k494 p20 p10 p18 p7 hu
   let p22:=fun hu=>k275 hu p0
   let p23:=fun hu=>k235 hu a1
   let p24:=nn (fun hu=>k5 p23 hu p1)
   let p25:=fun hu=>k141 p24 hu
   let p26:=nn (fun hu=>k718 p20 p22 p25 hu p10 p7 p18)
   k769 p0 p1 p16 p21 p26
  have k792:c 28 = 0 → c 51 ≠ 0 → c 47 ≠ 1 → c 52 ≠ 2 → c 10 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k789 hu a5)
   let p1:=fun hu=>k290 hu a5
   let p2:=fun hu=>k200 a0 hu
   let p3:=fun hu=>k50 a0 hu
   let p4:=fun hu=>k388 hu a3 p2 p3 a2
   let p5:=fun hu=>k494 p4 a4 p3 a1 hu
   let p6:=fun hu=>k769 p0 p1 a3 p5 hu
   let p7:=nn (fun hu=>k73 p6 p4 hu)
   let p8:=fun hu=>k275 hu p0
   let p9:=fun hu=>k229 hu p0
   let p10:=nn (fun hu=>k5 p9 hu p1)
   let p11:=fun hu=>k141 p10 hu
   let p12:=fun hu=>k389 hu p8 p11 p5
   k686 p7 a1 p3 p12 a4
  have k793:c 28 = 1 → c 44 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 hu a1
   let p1:=nn (fun hu=>k635 hu p0)
   let p2:=fun hu=>k307 p1 hu
   let p3:=nn (fun hu=>k789 hu a2)
   let p4:=fun hu=>k84 hu a1
   let p5:=fun hu=>k258 hu a1
   let p6:=fun hu=>k509 hu p4 p5
   let p7:=fun hu=>k290 hu a2
   let p8:=nn (fun hu=>k415 p3 p6 hu p7)
   let p9:=fun hu=>k226 a1 hu
   let p10:=nn (fun hu=>k716 p2 p8 p3 p9 a0 hu)
   let p11:=fun hu=>k194 p10 hu
   let p12:=fun hu=>k201 a0 hu
   let p13:=fun hu=>k74 p10 hu
   let p14:=nn (fun hu=>k769 p3 p7 p9 hu p10)
   let p15:=fun hu=>k382 hu p13 p14
   k93 p11 p12 p15
  have k794:c 51 ≠ 2 → c 51 ≠ 1 → c 47 ≠ 1 → c 52 ≠ 2 → c 46 = 2 → c 10 ≠ 2 → c 14 ≠ 0 → c 55 ≠ 1 → c 2 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k98 hu a1 a0)
   let p1:=fun hu=>k183 hu p0
   let p2:=nn (fun hu=>k19 p1 hu a5)
   let p3:=fun hu=>k210 p2 hu
   let p4:=fun hu=>k206 p0 hu
   let p5:=nn (fun hu=>k110 p4 a7 hu)
   let p6:=fun hu=>k205 hu p5
   k27 a6 p3 p6
  have k795:c 51 = 2 → c 28 ≠ 1 → c 47 ≠ 1 → c 52 ≠ 2 → c 10 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k100 hu a0
   let p1:=fun hu=>k792 hu p0 a2 a3 a4 a5
   let p2:=fun hu=>k318 hu a0
   k49 p1 a1 p2
  have k796:c 10 ≠ 2 → c 14 ≠ 0 → c 27 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 a2 hu
   let p1:=fun hu=>k168 a2 hu
   let p2:=fun hu=>k524 hu a1 p1 a0
   let p3:=fun hu=>k501 hu p2
   let p4:=nn (fun hu=>k86 p0 p3 hu)
   let p5:=fun hu=>k290 hu a3
   let p6:=nn (fun hu=>k570 a2 p5 a1 hu a0)
   let p7:=fun hu=>k59 p6 hu
   let p8:=nn (fun hu=>k377 p4 hu p7)
   let p9:=fun hu=>k793 hu p8 a3
   let p10:=fun hu=>k220 hu p8
   let p11:=nn (fun hu=>k635 hu p10)
   let p12:=fun hu=>k307 p11 hu
   let p13:=fun hu=>k226 p8 hu
   let p14:=fun hu=>k795 hu p9 p12 p13 a0 a3
   let p15:=fun hu=>k235 hu a2
   let p16:=nn (fun hu=>k5 p15 hu p5)
   let p17:=fun hu=>k571 p14 p12 p13 p16 p4 hu
   let p18:=nn (fun hu=>k19 p17 hu a0)
   let p19:=fun hu=>k791 hu a2 a3
   let p20:=nn (fun hu=>k794 p14 hu p12 p13 p4 a0 a1 p19 p16)
   k184 p18 p20
  have k797:c 10 = 2 → c 27 = 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 a1 hu
   let p1:=fun hu=>k267 hu a2
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k20 hu a0
   let p5:=fun hu=>k211 a0 hu
   let p6:=fun hu=>k383 hu p4 p5
   let p7:=nn (fun hu=>k432 a1 p3 p6 hu p5)
   let p8:=nn (fun hu=>k789 hu a2)
   let p9:=fun hu=>k60 p8 hu
   let p10:=nn (fun hu=>k509 p7 hu p9)
   let p11:=fun hu=>k275 hu p8
   let p12:=fun hu=>k774 hu a2
   let p13:=fun hu=>k185 a0 hu
   let p14:=fun hu=>k405 hu p4 p13
   let p15:=fun hu=>k791 hu a1 a2
   let p16:=nn (fun hu=>k622 p12 p10 p14 p13 p15 hu)
   let p17:=fun hu=>k160 hu p16
   let p18:=nn (fun hu=>k30 p11 p17 hu)
   let p19:=fun hu=>k139 p18 hu
   let p20:=nn (fun hu=>k512 p10 p19 hu)
   let p21:=fun hu=>k620 hu p12 p13 p15
   let p22:=nn (fun hu=>k597 hu p20 p21 p12)
   let p23:=nn (fun hu=>k658 p22 p21 p14 p13 hu)
   let p24:=nn (fun hu=>k745 p5 p7 p12 p15 hu)
   let p25:=fun hu=>k315 hu p24
   let p26:=fun hu=>k125 hu p24
   let p27:=nn (fun hu=>k640 hu p26)
   let p28:=fun hu=>k273 hu p27
   let p29:=nn (fun hu=>k600 p20 p17 hu p25 p28)
   k221 p23 p29
  have k798:c 27 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=fun hu=>k267 hu a1
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k797 hu a0 a1
   let p5:=nn (fun hu=>k796 p4 hu a0 a1)
   let p6:=fun hu=>k115 p5 hu
   let p7:=fun hu=>k28 p5 hu
   let p8:=nn (fun hu=>k432 a0 p3 p6 hu p7)
   let p9:=nn (fun hu=>k789 hu a1)
   let p10:=fun hu=>k60 p9 hu
   let p11:=nn (fun hu=>k509 p8 hu p10)
   let p12:=fun hu=>k275 hu p9
   let p13:=fun hu=>k774 hu a1
   let p14:=fun hu=>k209 hu p5
   let p15:=fun hu=>k791 hu a0 a1
   let p16:=fun hu=>k657 hu p15 p14 p7
   let p17:=fun hu=>k405 hu p14 p16
   let p18:=nn (fun hu=>k622 p13 p11 p17 p16 p15 hu)
   let p19:=fun hu=>k160 hu p18
   let p20:=nn (fun hu=>k30 p12 p19 hu)
   let p21:=fun hu=>k139 p20 hu
   let p22:=nn (fun hu=>k512 p11 p21 hu)
   let p23:=fun hu=>k203 p5 hu
   let p24:=nn (fun hu=>k110 p23 p15 hu)
   let p25:=fun hu=>k218 hu p24
   let p26:=nn (fun hu=>k10 p13 hu p25)
   let p27:=fun hu=>k188 p26 hu
   let p28:=nn (fun hu=>k483 p16 p17 hu p4)
   let p29:=fun hu=>k316 hu p28
   let p30:=fun hu=>k620 hu p13 p16 p15
   let p31:=nn (fun hu=>k49 p29 p30 hu)
   let p32:=fun hu=>k355 p31 hu
   k595 p22 p27 p32
  have k799:c 10 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k798 hu a1
   let p1:=fun hu=>k209 a0 hu
   let p2:=fun hu=>k267 hu a1
   let p3:=nn (fun hu=>k782 hu p0 a0 p1 p2)
   let p4:=nn (fun hu=>k789 hu a1)
   let p5:=fun hu=>k290 hu a1
   let p6:=nn (fun hu=>k415 p4 hu p0 p5)
   let p7:=nn (fun hu=>k501 p6 hu)
   let p8:=fun hu=>k20 a0 hu
   let p9:=nn (fun hu=>k524 p7 p1 hu p8)
   let p10:=fun hu=>k68 p9 hu
   let p11:=fun hu=>k38 hu p7
   let p12:=nn (fun hu=>k662 p3 p10 hu p11)
   let p13:=fun hu=>k788 p0 hu a1
   let p14:=fun hu=>k779 a0 hu a1
   let p15:=nn (fun hu=>k110 hu p13 p14)
   let p16:=fun hu=>k131 hu p15
   k783 p12 p16 a1
  have k800:c 51 ≠ 2 → c 52 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k789 hu a2)
   let p1:=fun hu=>k798 hu a2
   let p2:=fun hu=>k290 hu a2
   let p3:=nn (fun hu=>k415 p0 hu p1 p2)
   let p4:=fun hu=>k60 p0 hu
   let p5:=nn (fun hu=>k509 p3 hu p4)
   let p6:=nn (fun hu=>k512 p5 a1 hu)
   let p7:=fun hu=>k774 hu a2
   let p8:=fun hu=>k788 p1 hu a2
   let p9:=fun hu=>k620 hu p7 a0 p8
   let p10:=nn (fun hu=>k597 hu p6 p9 p7)
   let p11:=fun hu=>k799 hu a2
   let p12:=fun hu=>k405 hu p11 a0
   let p13:=fun hu=>k150 p6 hu
   let p14:=nn (fun hu=>k102 hu p13 a1)
   let p15:=fun hu=>k221 hu p14
   k658 p10 p9 p12 a0 p15
  have k801:c 51 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k798 hu a1
   let p1:=fun hu=>k788 p0 hu a1
   let p2:=fun hu=>k799 hu a1
   let p3:=nn (fun hu=>k657 a0 p1 p2 hu)
   let p4:=nn (fun hu=>k789 hu a1)
   let p5:=fun hu=>k290 hu a1
   let p6:=nn (fun hu=>k415 p4 hu p0 p5)
   let p7:=nn (fun hu=>k501 p6 hu)
   let p8:=fun hu=>k348 p7 hu
   let p9:=fun hu=>k38 hu p7
   let p10:=nn (fun hu=>k662 p3 p8 hu p9)
   let p11:=fun hu=>k208 a0 hu
   let p12:=nn (fun hu=>k110 hu p1 p11)
   let p13:=fun hu=>k131 hu p12
   k783 p10 p13 a1
  have k802:c 54 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k789 hu a0)
   let p1:=fun hu=>k275 hu p0
   let p2:=fun hu=>k801 hu a0
   let p3:=nn (fun hu=>k800 p2 hu a0)
   let p4:=fun hu=>k139 hu p3
   let p5:=nn (fun hu=>k30 p1 hu p4)
   let p6:=fun hu=>k774 hu a0
   let p7:=fun hu=>k798 hu a0
   let p8:=fun hu=>k290 hu a0
   let p9:=nn (fun hu=>k415 p0 hu p7 p8)
   let p10:=fun hu=>k60 p0 hu
   let p11:=nn (fun hu=>k509 p9 hu p10)
   let p12:=fun hu=>k799 hu a0
   let p13:=fun hu=>k405 hu p12 p2
   let p14:=fun hu=>k788 p7 hu a0
   let p15:=nn (fun hu=>k622 p6 p11 p13 p2 p14 hu)
   k160 p5 p15
  have k803:c 42 = 2 → c 28 ≠ 1 → c 15 ≠ 2 → c 8 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k421 hu a1 a3 a4
   let p1:=fun hu=>k355 hu a0
   let p2:=nn (fun hu=>k49 hu a1 p1)
   let p3:=fun hu=>k316 p2 hu
   let p4:=fun hu=>k152 hu p2
   let p5:=nn (fun hu=>k658 a0 a1 a3 a4 hu)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k78 hu a0
   let p8:=fun hu=>k629 hu p7 a3 a1 a4
   let p9:=fun hu=>k549 hu p3 p4 a1 a2 p6 p8
   k568 a3 p0 p9 p5
  have k804:c 55 = 0 → c 52 = 2 → c 8 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k620 hu p0 a4 a3
   let p2:=fun hu=>k421 hu p1 a2 a4
   let p3:=fun hu=>k206 hu a0
   let p4:=fun hu=>k139 hu a1
   let p5:=fun hu=>k803 hu p1 p4 a2 a4
   let p6:=fun hu=>k597 p5 hu p1 p0
   let p7:=fun hu=>k151 hu a1
   let p8:=nn (fun hu=>k88 hu p6 p7)
   let p9:=fun hu=>k341 hu p8
   let p10:=fun hu=>k629 hu p9 a2 p1 a4
   let p11:=fun hu=>k223 hu a1
   let p12:=nn (fun hu=>k73 hu p10 p11)
   let p13:=fun hu=>k268 hu p12
   let p14:=fun hu=>k549 hu p3 p0 p1 p4 p13 p10
   k568 a2 p2 p14 p12
  have k805:c 28 ≠ 1 → c 47 ≠ 1 → c 52 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 hu a3 a5
   let p1:=fun hu=>k421 hu a0 p0 a5
   let p2:=fun hu=>k139 hu a2
   let p3:=fun hu=>k803 hu a0 p2 p0 a5
   let p4:=fun hu=>k804 hu a2 p0 a4 a5
   let p5:=nn (fun hu=>k110 p4 a4 hu)
   let p6:=fun hu=>k218 hu p5
   let p7:=fun hu=>k103 hu a2
   let p8:=fun hu=>k625 hu a1 p3 p6 p7 p0 a5
   let p9:=fun hu=>k223 hu a2
   let p10:=nn (fun hu=>k73 hu p8 p9)
   let p11:=nn (fun hu=>k568 p0 p1 hu p10)
   let p12:=fun hu=>k802 hu
   let p13:=fun hu=>k731 hu a0 p11 a1 p12
   let p14:=nn (fun hu=>k420 p1 hu p10 p0)
   let p15:=fun hu=>k160 hu p14
   let p16:=nn (fun hu=>k30 hu p15 p2)
   let p17:=fun hu=>k268 hu p10
   let p18:=fun hu=>k315 hu p11
   let p19:=fun hu=>k125 hu p11
   let p20:=nn (fun hu=>k640 hu p19)
   let p21:=fun hu=>k273 hu p20
   let p22:=fun hu=>k438 hu p21 p12
   k730 p13 a4 p16 p2 a3 a0 p11 p17 p8 p18 p12 p22
  have k806:c 47 ≠ 1 → c 52 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k805 hu a0 a1 a2 a3 a4)
   let p1:=nn (fun hu=>k620 p0 hu a4 a3)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k50 hu p0
   let p4:=fun hu=>k405 hu a2 a4
   let p5:=fun hu=>k804 hu a1 p4 a3 a4
   let p6:=nn (fun hu=>k110 p5 a3 hu)
   let p7:=fun hu=>k218 hu p6
   let p8:=fun hu=>k151 hu a1
   let p9:=nn (fun hu=>k88 hu a0 p8)
   let p10:=fun hu=>k341 hu p9
   let p11:=nn (fun hu=>k766 p1 hu p10 p0)
   let p12:=fun hu=>k264 p11 hu
   let p13:=nn (fun hu=>k632 hu p12)
   let p14:=fun hu=>k155 p13 hu
   let p15:=fun hu=>k802 hu
   let p16:=fun hu=>k453 hu p14 p15
   let p17:=fun hu=>k103 hu a1
   let p18:=fun hu=>k178 p11 hu
   let p19:=fun hu=>k153 hu p0
   let p20:=fun hu=>k587 hu p5 p18 p19
   let p21:=fun hu=>k133 hu p6
   let p22:=nn (fun hu=>k95 hu p20 p21)
   let p23:=fun hu=>k614 hu p17 p22 p1 p16 p15
   let p24:=fun hu=>k139 hu a1
   let p25:=nn (fun hu=>k30 hu p23 p24)
   let p26:=fun hu=>k159 p25 hu
   let p27:=fun hu=>k226 hu a1
   let p28:=fun hu=>k354 p0 hu
   let p29:=fun hu=>k545 a0 p23 hu p27 p28 p8 p3
   let p30:=nn (fun hu=>k722 p16 p23 p26 p29 hu p15)
   let p31:=fun hu=>k236 p30 hu
   let p32:=nn (fun hu=>k737 p23 p26 hu p16 p29 p15)
   let p33:=fun hu=>k240 p32 hu
   let p34:=fun hu=>k6 hu p30
   k552 p0 p2 p3 p7 p31 p33 p8 p10 p34 p15 p22 p16
  have k807:c 28 = 1 → c 47 = 1 → c 55 ≠ 0 → c 52 = 2 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k103 hu a3
   let p1:=nn (fun hu=>k110 a2 a4 hu)
   let p2:=fun hu=>k472 p1 hu
   let p3:=nn (fun hu=>k641 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k620 a0 hu a5 a4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=nn (fun hu=>k379 a1 hu)
   let p8:=fun hu=>k245 hu p7
   let p9:=nn (fun hu=>k15 p6 hu p8)
   let p10:=fun hu=>k305 p9 hu
   let p11:=nn (fun hu=>k63 p4 p10 hu)
   let p12:=fun hu=>k261 hu p11
   let p13:=fun hu=>k153 hu a0
   let p14:=fun hu=>k587 hu a2 p12 p13
   let p15:=fun hu=>k133 hu p1
   let p16:=nn (fun hu=>k95 hu p14 p15)
   let p17:=nn (fun hu=>k588 p16 hu p11)
   let p18:=fun hu=>k180 hu p11
   let p19:=nn (fun hu=>k633 hu p18)
   let p20:=fun hu=>k143 hu p19
   let p21:=nn (fun hu=>k567 p17 hu p20)
   let p22:=fun hu=>k44 hu p21
   let p23:=fun hu=>k774 p5 hu
   let p24:=fun hu=>k453 hu p22 p23
   let p25:=fun hu=>k614 hu p0 p16 p5 p24 p23
   let p26:=fun hu=>k135 hu p17
   let p27:=fun hu=>k342 hu a1
   let p28:=fun hu=>k89 a1 hu
   let p29:=fun hu=>k50 hu a0
   let p30:=fun hu=>k546 hu p24 p23 p26 p27 p28 p29 p16
   let p31:=nn (fun hu=>k615 p25 a1 p30 hu p24)
   let p32:=nn (fun hu=>k599 p31 hu p24 p23)
   let p33:=fun hu=>k226 hu a3
   let p34:=fun hu=>k729 a1 hu p23 p22
   let p35:=nn (fun hu=>k106 hu p34 p23)
   let p36:=fun hu=>k288 hu p35
   let p37:=nn (fun hu=>k556 a3 p5 p29 p33 p16 p36 p24 hu p23)
   k236 p32 p37
  have k808:c 52 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a0
   let p1:=fun hu=>k405 hu a1 a3
   let p2:=fun hu=>k804 hu a0 p1 a2 a3
   let p3:=nn (fun hu=>k110 p2 a2 hu)
   let p4:=fun hu=>k472 p3 hu
   let p5:=nn (fun hu=>k641 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k806 hu a0 a1 a2 a3)
   let p8:=fun hu=>k807 hu p7 p2 a0 a2 a3
   let p9:=fun hu=>k139 hu a0
   let p10:=fun hu=>k803 hu p8 p9 p1 a3
   let p11:=nn (fun hu=>k595 p7 hu p10)
   let p12:=fun hu=>k305 p11 hu
   let p13:=nn (fun hu=>k63 p6 p12 hu)
   let p14:=fun hu=>k261 hu p13
   let p15:=nn (fun hu=>k597 p10 p7 p8 hu)
   let p16:=fun hu=>k11 p15 hu
   let p17:=fun hu=>k587 hu p2 p14 p16
   let p18:=fun hu=>k133 hu p3
   let p19:=nn (fun hu=>k95 hu p17 p18)
   let p20:=nn (fun hu=>k588 p19 hu p13)
   let p21:=fun hu=>k180 hu p13
   let p22:=nn (fun hu=>k633 hu p21)
   let p23:=fun hu=>k143 hu p22
   let p24:=nn (fun hu=>k567 p20 hu p23)
   let p25:=fun hu=>k44 hu p24
   let p26:=fun hu=>k802 hu
   let p27:=fun hu=>k453 hu p25 p26
   let p28:=fun hu=>k614 hu p0 p19 p15 p27 p26
   let p29:=fun hu=>k135 hu p20
   let p30:=fun hu=>k342 hu p7
   let p31:=fun hu=>k151 hu a0
   let p32:=nn (fun hu=>k77 hu p30 p10)
   let p33:=fun hu=>k353 hu p32
   let p34:=fun hu=>k546 hu p27 p26 p29 p30 p31 p33 p19
   let p35:=nn (fun hu=>k615 p28 p7 p34 hu p27)
   let p36:=nn (fun hu=>k599 p35 hu p27 p26)
   let p37:=fun hu=>k226 hu a0
   let p38:=fun hu=>k729 p7 hu p26 p25
   let p39:=nn (fun hu=>k106 hu p38 p26)
   let p40:=fun hu=>k288 hu p39
   let p41:=nn (fun hu=>k556 a0 p15 p33 p37 p19 p40 p27 hu p26)
   k236 p36 p41
  have k809:c 47 = 1 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k102 hu p0 a1)
   let p2:=fun hu=>k307 hu a0
   let p3:=nn (fun hu=>k635 p2 hu)
   let p4:=fun hu=>k220 p3 hu
   let p5:=fun hu=>k802 hu
   k676 p1 p4 p5
  have k810:c 6 = 0 → c 52 = 0 → c 44 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 hu a3 a5
   let p1:=fun hu=>k221 hu a1
   let p2:=fun hu=>k137 hu a1
   let p3:=fun hu=>k103 a1 hu
   let p4:=fun hu=>k774 a0 hu
   let p5:=fun hu=>k216 a0 hu
   let p6:=nn (fun hu=>k110 p5 a4 hu)
   let p7:=fun hu=>k205 hu p6
   let p8:=fun hu=>k133 hu p6
   let p9:=nn (fun hu=>k445 p0 a2 p1 p2 p3 p4 a5 p7 p8 hu)
   let p10:=fun hu=>k149 hu a1
   let p11:=fun hu=>k809 hu p3
   let p12:=nn (fun hu=>k88 p10 p11 hu)
   let p13:=fun hu=>k199 hu p12
   let p14:=fun hu=>k187 a0 hu
   k533 p9 p13 p14
  have k811:c 55 = 2 → c 52 = 0 → c 44 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k205 hu a0
   let p1:=fun hu=>k810 hu a1 a2 a3 a4 a5
   let p2:=fun hu=>k405 hu a3 a5
   let p3:=fun hu=>k221 hu a1
   let p4:=fun hu=>k137 hu a1
   let p5:=fun hu=>k103 a1 hu
   let p6:=fun hu=>k800 a5 p5 hu
   let p7:=fun hu=>k133 hu a0
   let p8:=nn (fun hu=>k445 p2 a2 p3 p4 p5 p6 a5 p0 p7 hu)
   let p9:=fun hu=>k261 hu p8
   let p10:=fun hu=>k519 hu a4 p1 p9
   let p11:=fun hu=>k84 hu a2
   let p12:=fun hu=>k258 hu a2
   let p13:=fun hu=>k509 hu p11 p12
   let p14:=nn (fun hu=>k732 p0 p10 a4 p13 p12 p1 a3 hu p6)
   let p15:=nn (fun hu=>k438 p14 hu p6)
   let p16:=fun hu=>k121 p14 hu
   let p17:=fun hu=>k44 p14 hu
   let p18:=fun hu=>k149 hu a1
   let p19:=fun hu=>k809 hu p5
   let p20:=nn (fun hu=>k88 p18 p19 hu)
   let p21:=fun hu=>k199 hu p20
   let p22:=nn (fun hu=>k533 p8 p21 hu)
   let p23:=fun hu=>k17 p22 hu
   k761 p15 p3 p16 p17 p7 p23 a2 p6
  have k812:c 52 = 0 → c 44 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k405 hu a2 a4
   let p1:=fun hu=>k221 hu a0
   let p2:=fun hu=>k137 hu a0
   let p3:=fun hu=>k103 a0 hu
   let p4:=fun hu=>k800 a4 p3 hu
   let p5:=fun hu=>k811 hu a0 a1 a2 a3 a4
   let p6:=nn (fun hu=>k110 hu a3 p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=nn (fun hu=>k483 a4 p0 p7 hu)
   let p9:=fun hu=>k211 p8 hu
   let p10:=fun hu=>k203 hu p6
   let p11:=nn (fun hu=>k27 p10 hu p9)
   let p12:=fun hu=>k165 p11 hu
   let p13:=fun hu=>k84 hu a1
   let p14:=fun hu=>k258 hu a1
   let p15:=fun hu=>k509 hu p13 p14
   let p16:=fun hu=>k383 hu a2 p9
   let p17:=nn (fun hu=>k513 hu p12 p15 p14 p9 p16 p4)
   let p18:=fun hu=>k319 p17 hu
   let p19:=fun hu=>k518 hu p9 a3 p18
   let p20:=fun hu=>k131 hu p6
   let p21:=fun hu=>k810 hu a0 a1 a2 a3 a4
   let p22:=nn (fun hu=>k732 p9 p20 a3 p15 p14 p21 a2 hu p4)
   let p23:=nn (fun hu=>k438 p22 hu p4)
   let p24:=fun hu=>k121 p22 hu
   let p25:=fun hu=>k44 p22 hu
   let p26:=nn (fun hu=>k761 p23 p1 p24 p25 p19 hu a1 p4)
   let p27:=fun hu=>k306 p26 hu
   k445 p0 a1 p1 p2 p3 p4 a4 p9 p19 p27
  have k813:c 55 = 0 → c 26 ≠ 0 → c 6 ≠ 0 → c 33 ≠ 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k405 hu a4 a6
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k483 a6 p0 p1 hu)
   let p3:=fun hu=>k211 p2 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=fun hu=>k802 hu
   let p6:=nn (fun hu=>k732 p3 p4 a5 hu a3 a2 a4 a1 p5)
   let p7:=fun hu=>k804 a0 hu p0 a5 a6
   let p8:=fun hu=>k809 hu p7
   let p9:=fun hu=>k512 hu p7 p8
   k509 p6 p9 a3
  have k814:c 6 ≠ 0 → c 44 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k812 hu a1 a2 a3 a4
   let p1:=fun hu=>k226 a1 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k138 hu p2
   let p4:=fun hu=>k405 hu a2 a4
   let p5:=fun hu=>k620 hu a0 a4 a3
   let p6:=fun hu=>k421 hu p5 p4 a4
   let p7:=fun hu=>k84 hu a1
   let p8:=fun hu=>k258 hu a1
   let p9:=fun hu=>k509 hu p7 p8
   let p10:=fun hu=>k222 hu p2
   let p11:=fun hu=>k800 a4 p1 hu
   let p12:=fun hu=>k734 a3 p9 p8 a0 a2 p5 hu p10 p11
   let p13:=fun hu=>k568 p4 p6 p12 hu
   let p14:=nn (fun hu=>k73 p13 p10 hu)
   let p15:=fun hu=>k444 hu p3 p14 p4
   let p16:=fun hu=>k438 hu p15 p11
   let p17:=fun hu=>k813 hu p16 a0 p8 a2 a3 a4
   let p18:=nn (fun hu=>k110 p17 a3 hu)
   let p19:=fun hu=>k205 hu p18
   let p20:=nn (fun hu=>k732 p19 hu a3 p9 p8 a0 a2 p16 p11)
   let p21:=nn (fun hu=>k417 p14 hu p3 p4 p12)
   let p22:=fun hu=>k126 p21 hu
   let p23:=fun hu=>k133 hu p18
   let p24:=nn (fun hu=>k445 p4 a1 p13 p22 p1 p11 a4 p19 p23 hu)
   let p25:=fun hu=>k261 hu p24
   k519 p20 a3 a0 p25
  have k815:c 44 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k405 hu a1 a3
   let p1:=nn (fun hu=>k814 hu a0 a1 a2 a3)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k226 a0 hu
   let p4:=fun hu=>k800 a3 p3 hu
   let p5:=fun hu=>k812 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k102 p5 hu p3)
   let p7:=fun hu=>k222 hu p6
   let p8:=fun hu=>k768 p4 p7 hu a0
   let p9:=nn (fun hu=>k49 p2 p8 hu)
   let p10:=fun hu=>k202 p9 hu
   let p11:=fun hu=>k809 hu p3
   let p12:=fun hu=>k731 p1 p8 hu p11 p4
   let p13:=fun hu=>k568 p0 p10 p12 hu
   let p14:=nn (fun hu=>k73 p13 p7 hu)
   let p15:=fun hu=>k138 hu p6
   let p16:=nn (fun hu=>k417 p14 hu p15 p0 p12)
   let p17:=fun hu=>k216 p1 hu
   let p18:=nn (fun hu=>k110 p17 a2 hu)
   let p19:=fun hu=>k205 hu p18
   let p20:=fun hu=>k133 hu p18
   let p21:=fun hu=>k187 p1 hu
   let p22:=fun hu=>k355 p9 hu
   let p23:=fun hu=>k602 hu p21 p22 p11
   let p24:=nn (fun hu=>k445 p0 a0 p13 hu p3 p4 a3 p19 p20 p23)
   let p25:=fun hu=>k444 hu p15 p14 p0
   let p26:=fun hu=>k383 hu a1 p19
   let p27:=fun hu=>k467 hu p25 p26 p4 p19 p20 p23
   let p28:=fun hu=>k466 hu p25 p26 p4 p19 p20 p23
   let p29:=nn (fun hu=>k470 p24 p27 p28 hu)
   k24 p16 p29
  have k816:c 6 = 0 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k405 hu a1 a3
   let p1:=fun hu=>k815 hu a1 a2 a3
   let p2:=fun hu=>k808 hu a1 a2 a3
   let p3:=fun hu=>k809 hu p2
   let p4:=fun hu=>k396 hu p1 p3
   let p5:=nn (fun hu=>k102 p4 hu p2)
   let p6:=fun hu=>k222 hu p5
   let p7:=fun hu=>k774 a0 hu
   let p8:=fun hu=>k655 a0 p1 p7 hu p0
   let p9:=nn (fun hu=>k73 hu p6 p8)
   let p10:=fun hu=>k138 hu p5
   let p11:=fun hu=>k735 hu p5 p9 p10 p7
   let p12:=nn (fun hu=>k568 p0 hu p11 p9)
   let p13:=nn (fun hu=>k421 p12 hu p0 a3)
   let p14:=fun hu=>k187 a0 hu
   let p15:=fun hu=>k152 a0 hu
   let p16:=fun hu=>k12 a0 hu
   let p17:=fun hu=>k359 p9 hu
   let p18:=nn (fun hu=>k766 a0 hu p17 p13)
   let p19:=fun hu=>k264 p18 hu
   let p20:=nn (fun hu=>k632 hu p19)
   let p21:=fun hu=>k155 p20 hu
   let p22:=fun hu=>k453 hu p21 p7
   let p23:=fun hu=>k268 hu p9
   let p24:=nn (fun hu=>k722 p22 p10 p23 p11 hu p7)
   let p25:=fun hu=>k236 p24 hu
   let p26:=nn (fun hu=>k737 p10 p23 hu p22 p11 p7)
   let p27:=fun hu=>k240 p26 hu
   let p28:=fun hu=>k94 hu p12
   let p29:=nn (fun hu=>k462 p9 p28 p0 p16 a3 hu)
   let p30:=fun hu=>k199 p29 hu
   let p31:=fun hu=>k6 hu p24
   let p32:=fun hu=>k216 a0 hu
   let p33:=fun hu=>k178 p18 hu
   let p34:=fun hu=>k11 a0 hu
   let p35:=fun hu=>k587 hu p32 p33 p34
   let p36:=nn (fun hu=>k110 p32 a2 hu)
   let p37:=fun hu=>k133 hu p36
   let p38:=nn (fun hu=>k95 hu p35 p37)
   k552 p13 p14 p15 p16 p25 p27 p30 p17 p31 p7 p38 p22
  have k817:c 41 = 0 → c 49 ≠ 2 → c 52 = 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 a2 hu
   let p1:=nn (fun hu=>k568 a3 a1 hu a0)
   let p2:=fun hu=>k138 hu a2
   let p3:=nn (fun hu=>k735 p1 a2 a0 p2 hu)
   let p4:=nn (fun hu=>k800 hu p0 p3)
   k801 p4 p3
  have k818:c 53 ≠ 2 → c 55 = 2 → c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 hu a1
   let p1:=fun hu=>k816 hu a2 a3 a4
   let p2:=fun hu=>k745 p0 hu p1 a3 a0
   let p3:=fun hu=>k405 hu a2 a4
   let p4:=fun hu=>k218 hu a1
   let p5:=nn (fun hu=>k10 p1 hu p4)
   let p6:=fun hu=>k153 p5 hu
   let p7:=fun hu=>k421 hu p6 p3 a4
   let p8:=fun hu=>k568 p3 p7 a0 hu
   let p9:=fun hu=>k423 hu p8 p3 a0
   let p10:=fun hu=>k808 hu a2 a3 a4
   let p11:=fun hu=>k809 hu p10
   let p12:=fun hu=>k512 hu p10 p11
   let p13:=fun hu=>k627 hu p9 p12 p3 p6 a4 p1
   let p14:=fun hu=>k815 hu a2 a3 a4
   let p15:=fun hu=>k396 hu p14 p11
   let p16:=nn (fun hu=>k102 p15 hu p10)
   let p17:=fun hu=>k138 hu p16
   let p18:=fun hu=>k582 hu p11 p8 p10
   let p19:=fun hu=>k625 hu p11 p18 p4 p15 p3 a4
   let p20:=nn (fun hu=>k73 p8 p19 hu)
   let p21:=fun hu=>k444 hu p17 p20 p3
   let p22:=fun hu=>k802 hu
   let p23:=fun hu=>k438 hu p21 p22
   let p24:=nn (fun hu=>k732 p0 hu a3 p2 p13 p1 a2 p23 p22)
   let p25:=nn (fun hu=>k626 p20 p15 p14 hu p9 p7)
   let p26:=fun hu=>k383 hu a2 p0
   let p27:=fun hu=>k133 hu a1
   let p28:=nn (fun hu=>k466 p25 p21 p26 p22 p0 p27 hu)
   let p29:=fun hu=>k261 hu p28
   k519 p24 a3 p1 p29
  have k819:c 53 = 2 → c 26 ≠ 0 → c 28 ≠ 1 → c 6 ≠ 0 → c 52 = 1 → c 44 ≠ 1 → c 10 ≠ 0 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k222 hu a4
   let p1:=fun hu=>k802 hu
   let p2:=fun hu=>k601 a3 a2 a4 hu p0 a0 p1 a1
   let p3:=fun hu=>k138 hu a4
   let p4:=nn (fun hu=>k30 p2 p3 hu)
   let p5:=fun hu=>k277 p4 hu
   let p6:=fun hu=>k509 hu a5 p5
   k734 a7 p6 p5 a3 a6 a2 a0 p0 p1
  have k820:c 10 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k815 hu a0 a1 a2
   let p1:=fun hu=>k808 hu a0 a1 a2
   let p2:=fun hu=>k809 hu p1
   let p3:=fun hu=>k396 hu p0 p2
   let p4:=nn (fun hu=>k102 p3 hu p1)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k816 hu a0 a1 a2
   let p7:=fun hu=>k620 hu p6 a2 a1
   let p8:=fun hu=>k405 hu a0 a2
   let p9:=fun hu=>k421 hu p7 p8 a2
   let p10:=fun hu=>k817 hu p9 p4 p8
   let p11:=fun hu=>k222 hu p4
   let p12:=nn (fun hu=>k73 p10 p11 hu)
   let p13:=fun hu=>k444 hu p5 p12 p8
   let p14:=fun hu=>k802 hu
   let p15:=fun hu=>k438 hu p13 p14
   let p16:=fun hu=>k512 hu p1 p2
   let p17:=fun hu=>k819 hu p15 p7 p6 p4 p16 a0 a1
   let p18:=fun hu=>k423 hu p10 p8 p17
   let p19:=fun hu=>k627 hu p18 p16 p8 p7 a2 p6
   let p20:=fun hu=>k813 hu p15 p6 p19 a0 a1 a2
   let p21:=fun hu=>k818 p17 hu a0 a1 a2
   k110 p20 a1 p21
  have k821:c 52 = 1 → c 33 ≠ 2 → c 21 ≠ 0 → c 53 ≠ 2 → c 8 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 hu a0
   let p1:=fun hu=>k802 hu
   let p2:=nn (fun hu=>k737 p0 hu a1 a2 a3 p1)
   let p3:=fun hu=>k55 p2 hu
   let p4:=fun hu=>k159 hu p2
   let p5:=fun hu=>k104 a0 hu
   let p6:=fun hu=>k222 hu a0
   k593 p3 p4 p5 p6 a4
  have k822:c 33 ≠ 2 → c 21 ≠ 0 → c 52 ≠ 0 → c 53 ≠ 2 → c 8 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k438 hu a1 p0
   let p2:=fun hu=>k821 hu a0 a1 a3 a4
   let p3:=nn (fun hu=>k102 a2 p2 hu)
   let p4:=fun hu=>k226 hu p3
   let p5:=fun hu=>k744 p1 p4 hu p0
   let p6:=fun hu=>k139 hu p3
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k159 p7 hu
   k737 p5 p8 a0 a1 a3 p0
  have k823:c 21 ≠ 0 → c 52 ≠ 0 → c 53 ≠ 2 → c 8 = 0 → c 10 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k799 a4 hu
   let p1:=fun hu=>k438 hu a0 p0
   let p2:=nn (fun hu=>k822 hu a0 a1 a2 a3)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k744 p1 p3 hu p0
   let p5:=fun hu=>k277 hu p2
   let p6:=nn (fun hu=>k30 hu p4 p5)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k20 a4 hu
   let p9:=fun hu=>k209 a4 hu
   let p10:=nn (fun hu=>k683 a2 p7 p1 p8 hu p9 p3 p0)
   let p11:=fun hu=>k166 hu p10
   let p12:=fun hu=>k231 hu p2
   let p13:=fun hu=>k60 hu p2
   let p14:=fun hu=>k570 hu p12 p9 p13 p8
   let p15:=fun hu=>k321 hu p10
   k782 p11 p14 a4 p9 p15
  have k824:c 35 ≠ 0 → c 29 ≠ 1 → c 26 = 0 → c 52 ≠ 0 → c 10 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k209 a4 hu
   let p1:=fun hu=>k20 a4 hu
   let p2:=fun hu=>k121 a2 hu
   let p3:=fun hu=>k44 a2 hu
   let p4:=nn (fun hu=>k675 hu p1 p0 a1 p2 p3 a0)
   let p5:=fun hu=>k165 hu p4
   let p6:=fun hu=>k799 a4 hu
   let p7:=fun hu=>k678 a2 hu a0 a3 p6
   k27 p0 p5 p7
  have k825:c 52 ≠ 0 → c 53 ≠ 2 → c 8 = 0 → c 10 = 0 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k823 hu a0 a1 a2 a3)
   let p1:=fun hu=>k213 p0 hu
   let p2:=fun hu=>k799 a3 hu
   let p3:=nn (fun hu=>k106 p1 hu p2)
   let p4:=fun hu=>k266 hu p3
   let p5:=nn (fun hu=>k453 p0 hu p2)
   let p6:=nn (fun hu=>k824 hu p4 p5 a0 a3)
   let p7:=nn (fun hu=>k748 p6 hu a4 p0 a0 p2)
   let p8:=fun hu=>k216 p7 hu
   let p9:=fun hu=>k157 p6 hu
   let p10:=nn (fun hu=>k641 p9 hu)
   let p11:=fun hu=>k472 hu p10
   k110 p8 a4 p11
  have k826:c 55 = 2 → c 21 = 0 → c 10 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k799 a2 hu
   let p1:=nn (fun hu=>k453 a1 hu p0)
   let p2:=fun hu=>k209 a2 hu
   let p3:=fun hu=>k205 hu a0
   let p4:=nn (fun hu=>k27 p2 hu p3)
   let p5:=fun hu=>k165 p4 hu
   let p6:=fun hu=>k20 a2 hu
   let p7:=fun hu=>k213 a1 hu
   let p8:=nn (fun hu=>k106 p7 hu p0)
   let p9:=fun hu=>k266 hu p8
   let p10:=fun hu=>k181 a1 hu
   let p11:=nn (fun hu=>k636 p10 hu)
   let p12:=fun hu=>k175 hu p11
   let p13:=fun hu=>k472 a0 hu
   let p14:=nn (fun hu=>k641 hu p13)
   let p15:=fun hu=>k157 hu p14
   let p16:=nn (fun hu=>k675 p5 p6 p2 p9 hu p12 p15)
   k121 p1 p16
  have k827:c 53 ≠ 2 → c 28 ≠ 1 → c 8 = 0 → c 10 = 0 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 a3 hu
   let p1:=fun hu=>k20 a3 hu
   let p2:=nn (fun hu=>k825 hu a0 a2 a3 a4)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k799 a3 hu
   let p5:=nn (fun hu=>k676 p2 hu p4)
   let p6:=nn (fun hu=>k762 a1 hu p0 p1 p3 p5)
   let p7:=fun hu=>k160 hu p6
   let p8:=fun hu=>k55 hu p6
   let p9:=fun hu=>k258 hu p5
   let p10:=nn (fun hu=>k737 p7 p8 p9 hu a0 p4)
   let p11:=fun hu=>k826 hu p10 a3
   let p12:=nn (fun hu=>k110 hu a4 p11)
   let p13:=fun hu=>k209 a3 hu
   let p14:=fun hu=>k213 p10 hu
   let p15:=nn (fun hu=>k106 p14 hu p4)
   let p16:=fun hu=>k266 hu p15
   let p17:=nn (fun hu=>k453 p10 hu p4)
   let p18:=fun hu=>k121 p17 hu
   let p19:=fun hu=>k44 p17 hu
   let p20:=fun hu=>k216 hu p12
   let p21:=fun hu=>k756 hu p10 p3 p5 a0 p4 p20
   let p22:=nn (fun hu=>k759 p12 p13 p1 p16 p18 p19 hu p21)
   let p23:=fun hu=>k155 hu p17
   let p24:=nn (fun hu=>k632 p23 hu)
   let p25:=fun hu=>k264 hu p24
   let p26:=fun hu=>k131 hu p12
   let p27:=fun hu=>k747 p21 p26 hu p20
   let p28:=fun hu=>k669 hu p25 p27
   k671 p22 p28 p18 p19
  have k828:c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k820 hu a0 a1)
   let p1:=fun hu=>k183 p0 hu
   let p2:=nn (fun hu=>k98 p1 hu a1)
   let p3:=fun hu=>k317 hu p2
   let p4:=nn (fun hu=>k442 p0 hu a1)
   let p5:=nn (fun hu=>k827 hu p3 p4 p0 a0)
   let p6:=nn (fun hu=>k454 p5 hu p4)
   let p7:=fun hu=>k159 hu p6
   let p8:=fun hu=>k125 hu p5
   let p9:=nn (fun hu=>k640 hu p8)
   let p10:=fun hu=>k273 hu p9
   let p11:=fun hu=>k802 hu
   let p12:=fun hu=>k438 hu p10 p11
   let p13:=fun hu=>k55 p6 hu
   let p14:=fun hu=>k20 p0 hu
   let p15:=nn (fun hu=>k381 p4 hu p5)
   let p16:=fun hu=>k74 hu p15
   let p17:=fun hu=>k762 p3 p13 p1 p14 p16 hu
   let p18:=fun hu=>k744 p12 p17 hu p11
   let p19:=nn (fun hu=>k30 p7 p18 hu)
   let p20:=fun hu=>k676 hu p17 p11
   let p21:=fun hu=>k222 p15 hu
   let p22:=nn (fun hu=>k102 p20 p21 hu)
   k139 p19 p22
  have k829:c 28 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k828 hu a3)
   let p1:=fun hu=>k207 hu p0
   let p2:=nn (fun hu=>k98 hu p1 a3)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k802 hu
   let p5:=fun hu=>k731 hu a0 a2 a1 p4
   let p6:=fun hu=>k217 hu p0
   let p7:=nn (fun hu=>k10 p5 p6 hu)
   let p8:=fun hu=>k154 p7 hu
   k49 p3 a0 p8
  have k830:c 44 ≠ 2 → c 52 ≠ 0 → c 53 = 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k828 hu a4)
   let p1:=fun hu=>k204 hu p0
   let p2:=fun hu=>k802 hu
   let p3:=fun hu=>k438 hu a3 p2
   let p4:=fun hu=>k744 p3 a0 hu p2
   let p5:=fun hu=>k315 hu a2
   let p6:=fun hu=>k600 hu p4 a1 p5 a3
   let p7:=nn (fun hu=>k829 hu p6 a2 a4)
   let p8:=fun hu=>k354 p7 hu
   let p9:=fun hu=>k207 hu p0
   let p10:=nn (fun hu=>k98 hu p9 a4)
   let p11:=fun hu=>k316 hu p10
   let p12:=nn (fun hu=>k545 p6 p4 a2 a0 p8 hu p11)
   let p13:=fun hu=>k343 hu p12
   let p14:=fun hu=>k183 hu p10
   let p15:=fun hu=>k243 hu a2
   let p16:=fun hu=>k504 hu a1 p4 p15
   let p17:=nn (fun hu=>k700 p7 hu p13 p14 p16 a0 p2)
   let p18:=fun hu=>k18 p17 hu
   let p19:=nn (fun hu=>k691 p17 p6 p13 hu)
   let p20:=fun hu=>k199 hu p12
   let p21:=fun hu=>k16 hu p17
   let p22:=fun hu=>k533 hu p20 p21
   let p23:=fun hu=>k613 p22 hu a2 p2 p3
   let p24:=nn (fun hu=>k747 p18 hu p19 p23)
   let p25:=fun hu=>k97 p24 hu
   let p26:=fun hu=>k111 hu p0
   let p27:=fun hu=>k612 hu p25 p22 p26 a3 p2
   let p28:=nn (fun hu=>k27 hu p1 p27)
   let p29:=fun hu=>k115 p28 hu
   let p30:=fun hu=>k157 p19 hu
   let p31:=nn (fun hu=>k641 p30 hu)
   k511 a2 p29 p2 p31
  have k831:c 52 ≠ 0 → c 53 = 2 → c 51 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k802 hu
   let p1:=nn (fun hu=>k830 hu a0 a1 a3 a2)
   let p2:=fun hu=>k226 p1 hu
   let p3:=nn (fun hu=>k102 a0 hu p2)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k809 hu p2
   let p6:=nn (fun hu=>k829 hu p5 a1 a2)
   k768 p0 p4 p6 p1
  have k832:c 53 = 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k831 hu a0 a2 a1)
   let p1:=fun hu=>k149 hu p0
   let p2:=fun hu=>k103 p0 hu
   let p3:=fun hu=>k809 hu p2
   let p4:=nn (fun hu=>k88 p1 p3 hu)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k829 hu p3 a0 a2)
   let p7:=fun hu=>k354 p6 hu
   let p8:=fun hu=>k343 hu p4
   let p9:=nn (fun hu=>k77 hu p7 p8)
   let p10:=fun hu=>k309 hu p9
   let p11:=fun hu=>k533 hu p5 p10
   let p12:=fun hu=>k802 hu
   let p13:=fun hu=>k438 hu a1 p12
   let p14:=fun hu=>k613 p11 hu a0 p12 p13
   let p15:=nn (fun hu=>k676 p0 hu p12)
   let p16:=fun hu=>k84 hu p15
   let p17:=fun hu=>k258 hu p15
   let p18:=fun hu=>k509 hu p16 p17
   let p19:=nn (fun hu=>k584 p14 p13 p12 hu p18 p11 p8 p6)
   let p20:=fun hu=>k221 hu p0
   let p21:=fun hu=>k763 p6 hu p20 p15
   let p22:=nn (fun hu=>k58 p21 hu p17)
   let p23:=fun hu=>k230 hu p22
   let p24:=nn (fun hu=>k828 hu a2)
   let p25:=fun hu=>k217 hu p24
   let p26:=nn (fun hu=>k10 p14 p25 hu)
   let p27:=fun hu=>k189 p26 hu
   let p28:=nn (fun hu=>k490 p24 p14 a2 hu p8)
   let p29:=nn (fun hu=>k691 p28 p3 p8 hu)
   let p30:=nn (fun hu=>k747 p27 hu p29 p14)
   let p31:=fun hu=>k97 p30 hu
   let p32:=fun hu=>k437 hu a1 p12 p31 p11
   k507 p19 p23 p32 p12
  have k833:c 28 = 1 → c 52 = 0 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 a1 hu
   let p1:=fun hu=>k800 a3 p0 hu
   let p2:=fun hu=>k809 hu p0
   let p3:=nn (fun hu=>k396 a1 hu p2)
   let p4:=nn (fun hu=>k768 p1 hu a0 p3)
   let p5:=fun hu=>k221 hu a1
   let p6:=fun hu=>k763 a0 hu p5 p3
   let p7:=fun hu=>k258 hu p3
   let p8:=nn (fun hu=>k58 p6 hu p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k832 hu a2 a3
   let p11:=nn (fun hu=>k418 p4 hu p9 p0 p10)
   let p12:=fun hu=>k140 hu p11
   let p13:=fun hu=>k230 hu p8
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k237 p14 hu
   let p16:=nn (fun hu=>k828 hu a3)
   let p17:=fun hu=>k204 hu p16
   let p18:=fun hu=>k438 hu a2 p1
   let p19:=fun hu=>k512 hu p0 p2
   let p20:=fun hu=>k509 hu p19 p7
   let p21:=fun hu=>k149 hu a1
   let p22:=nn (fun hu=>k88 p21 p2 hu)
   let p23:=fun hu=>k199 hu p22
   let p24:=fun hu=>k354 a0 hu
   let p25:=fun hu=>k343 hu p22
   let p26:=nn (fun hu=>k77 hu p24 p25)
   let p27:=fun hu=>k309 hu p26
   let p28:=fun hu=>k533 hu p23 p27
   let p29:=nn (fun hu=>k584 hu p18 p1 p15 p20 p28 p25 a0)
   let p30:=fun hu=>k689 p29 p2 p25 p18 hu p1
   let p31:=nn (fun hu=>k27 hu p17 p30)
   let p32:=fun hu=>k115 p31 hu
   let p33:=nn (fun hu=>k585 hu p18 p1 p15 p20 p28 p25 a0)
   let p34:=fun hu=>k192 p33 hu
   k439 p15 a2 p32 p20 p1 p30 p34 p28
  have k834:c 52 = 0 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k828 hu a2)
   let p1:=fun hu=>k207 hu p0
   let p2:=nn (fun hu=>k98 hu p1 a2)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k103 a0 hu
   let p5:=fun hu=>k809 hu p4
   let p6:=nn (fun hu=>k396 a0 hu p5)
   let p7:=fun hu=>k221 hu a0
   let p8:=fun hu=>k137 hu a0
   let p9:=fun hu=>k800 a2 p4 hu
   let p10:=fun hu=>k149 hu a0
   let p11:=nn (fun hu=>k88 p10 p5 hu)
   let p12:=fun hu=>k199 hu p11
   let p13:=fun hu=>k217 hu p0
   let p14:=fun hu=>k316 hu p2
   let p15:=fun hu=>k833 hu a0 a1 a2
   let p16:=nn (fun hu=>k49 p14 p15 hu)
   let p17:=fun hu=>k154 hu p16
   let p18:=nn (fun hu=>k10 hu p13 p17)
   let p19:=fun hu=>k187 p18 hu
   let p20:=fun hu=>k533 hu p12 p19
   let p21:=fun hu=>k299 p18 hu
   let p22:=fun hu=>k438 hu a1 p9
   let p23:=fun hu=>k605 hu p20 p21 p22
   let p24:=fun hu=>k111 hu p0
   let p25:=fun hu=>k612 hu p23 p20 p24 a1 p9
   k445 p3 p6 p7 p8 p4 p9 a2 p25 p23 p20
  have k835:c 47 ≠ 1 → c 28 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k828 hu a3)
   let p1:=fun hu=>k207 hu p0
   let p2:=nn (fun hu=>k98 hu p1 a3)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k217 hu p0
   let p5:=fun hu=>k316 hu p2
   let p6:=nn (fun hu=>k49 p5 a1 hu)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k10 hu p4 p7)
   let p9:=fun hu=>k802 hu
   let p10:=fun hu=>k421 hu a1 p3 a3
   let p11:=fun hu=>k829 a1 a0 hu a3
   let p12:=fun hu=>k568 p3 p10 p11 hu
   let p13:=fun hu=>k658 hu a1 p3 a3 p12
   let p14:=fun hu=>k834 hu a2 a3
   let p15:=fun hu=>k625 hu a0 p13 p7 p14 p3 a3
   let p16:=nn (fun hu=>k73 p12 p15 hu)
   let p17:=nn (fun hu=>k655 p8 hu p9 p16 p3)
   let p18:=fun hu=>k423 hu p12 p3 p11
   let p19:=fun hu=>k270 hu p16
   let p20:=nn (fun hu=>k54 hu p18 p19)
   let p21:=fun hu=>k159 hu p20
   let p22:=fun hu=>k223 p16 hu
   let p23:=fun hu=>k187 p8 hu
   let p24:=fun hu=>k602 hu p23 p13 a0
   let p25:=fun hu=>k299 p8 hu
   let p26:=fun hu=>k438 hu a2 p9
   let p27:=fun hu=>k605 hu p24 p25 p26
   let p28:=fun hu=>k111 hu p0
   let p29:=fun hu=>k612 hu p27 p24 p28 a2 p9
   k445 p3 p17 p12 p21 p22 p9 a3 p29 p27 p24
  have k836:c 28 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k832 hu a1 a2
   let p1:=fun hu=>k802 hu
   let p2:=fun hu=>k438 hu a1 p1
   let p3:=nn (fun hu=>k835 hu a0 a1 a2)
   let p4:=fun hu=>k307 hu p3
   let p5:=nn (fun hu=>k635 p4 hu)
   let p6:=fun hu=>k220 p5 hu
   let p7:=fun hu=>k744 p2 p6 hu p1
   let p8:=nn (fun hu=>k809 p3 hu)
   let p9:=fun hu=>k139 hu p8
   let p10:=nn (fun hu=>k30 hu p7 p9)
   let p11:=fun hu=>k126 hu p10
   let p12:=nn (fun hu=>k456 hu p0 p11 a1)
   let p13:=nn (fun hu=>k599 p12 hu a1 p1)
   let p14:=fun hu=>k236 p13 hu
   let p15:=nn (fun hu=>k828 hu a2)
   let p16:=fun hu=>k204 hu p15
   let p17:=nn (fun hu=>k379 p3 hu)
   let p18:=fun hu=>k292 p17 hu
   let p19:=nn (fun hu=>k641 hu p18)
   let p20:=fun hu=>k157 hu p19
   let p21:=fun hu=>k696 hu p20 p6 p1
   let p22:=nn (fun hu=>k27 hu p16 p21)
   let p23:=fun hu=>k164 p22 hu
   let p24:=fun hu=>k207 hu p15
   let p25:=nn (fun hu=>k98 hu p24 a2)
   let p26:=fun hu=>k337 hu p25
   let p27:=fun hu=>k421 hu a0 p26 a2
   let p28:=fun hu=>k568 p26 p27 p0 hu
   let p29:=fun hu=>k223 hu p8
   let p30:=nn (fun hu=>k73 p28 hu p29)
   let p31:=fun hu=>k159 p10 hu
   let p32:=nn (fun hu=>k737 p7 p31 hu a1 p0 p1)
   let p33:=fun hu=>k240 p32 hu
   let p34:=fun hu=>k658 hu a0 p26 a2 p28
   let p35:=nn (fun hu=>k597 p34 p3 a0 hu)
   let p36:=fun hu=>k316 hu p25
   let p37:=fun hu=>k729 p3 hu p1 p2
   let p38:=nn (fun hu=>k106 hu p37 p1)
   let p39:=fun hu=>k288 hu p38
   let p40:=fun hu=>k553 p30 p33 p8 p35 p36 hu p39 a1 p14 p1
   let p41:=fun hu=>k132 hu p15
   let p42:=nn (fun hu=>k95 p40 p41 hu)
   let p43:=fun hu=>k173 hu p42
   let p44:=nn (fun hu=>k90 p23 hu p43)
   let p45:=fun hu=>k265 hu p38
   let p46:=nn (fun hu=>k619 p44 p45 p14 hu)
   let p47:=fun hu=>k170 hu p46
   let p48:=nn (fun hu=>k45 hu p14 p47)
   let p49:=fun hu=>k348 hu p46
   let p50:=fun hu=>k501 hu p49
   let p51:=nn (fun hu=>k86 hu p50 p33)
   k232 p48 p51
  have k837:c 37 = 2 → c 46 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 hu a0
   let p1:=nn (fun hu=>k45 hu a2 p0)
   let p2:=fun hu=>k348 hu a0
   let p3:=fun hu=>k501 hu p2
   let p4:=nn (fun hu=>k86 hu p3 a1)
   k232 p1 p4
  have k838:c 47 = 1 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k809 a0 hu)
   let p1:=nn (fun hu=>k828 hu a2)
   let p2:=fun hu=>k204 hu p1
   let p3:=nn (fun hu=>k379 a0 hu)
   let p4:=fun hu=>k292 p3 hu
   let p5:=nn (fun hu=>k641 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=fun hu=>k307 hu a0
   let p8:=nn (fun hu=>k635 p7 hu)
   let p9:=fun hu=>k220 p8 hu
   let p10:=fun hu=>k802 hu
   let p11:=fun hu=>k696 hu p6 p9 p10
   let p12:=nn (fun hu=>k27 hu p2 p11)
   let p13:=fun hu=>k164 p12 hu
   let p14:=fun hu=>k438 hu a1 p10
   let p15:=fun hu=>k729 a0 hu p10 p14
   let p16:=nn (fun hu=>k106 hu p15 p10)
   let p17:=fun hu=>k265 hu p16
   let p18:=fun hu=>k832 hu a1 a2
   let p19:=fun hu=>k744 p14 p9 hu p10
   let p20:=fun hu=>k139 hu p0
   let p21:=nn (fun hu=>k30 hu p19 p20)
   let p22:=fun hu=>k126 hu p21
   let p23:=nn (fun hu=>k456 hu p18 p22 a1)
   let p24:=nn (fun hu=>k599 p23 hu a1 p10)
   let p25:=fun hu=>k236 p24 hu
   let p26:=fun hu=>k159 p21 hu
   let p27:=nn (fun hu=>k737 p19 p26 hu a1 p18 p10)
   let p28:=fun hu=>k240 p27 hu
   let p29:=fun hu=>k837 hu p28 p25
   let p30:=fun hu=>k619 hu p17 p25 p29
   let p31:=nn (fun hu=>k90 p13 p30 hu)
   let p32:=fun hu=>k173 p31 hu
   let p33:=fun hu=>k321 hu p31
   let p34:=nn (fun hu=>k526 p32 p6 p1 p33 p15 hu)
   let p35:=nn (fun hu=>k836 hu a1 a2)
   let p36:=fun hu=>k50 hu p35
   let p37:=fun hu=>k288 hu p16
   let p38:=fun hu=>k556 p0 p34 p36 p9 hu p37 a1 p25 p10
   let p39:=fun hu=>k132 hu p1
   k95 p38 p39 p32
  have k839:c 6 = 0 → c 21 ≠ 2 → c 12 ≠ 0 → c 0 ≠ 2 → c 50 = 0 → c 27 ≠ 1 → c 2 ≠ 0 → c 44 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k834 hu a8 a9
   let p1:=fun hu=>k152 a0 hu
   let p2:=fun hu=>k774 a0 hu
   let p3:=fun hu=>k556 hu a0 p1 a7 a4 a6 a8 a5 p2
   let p4:=nn (fun hu=>k102 p0 hu p3)
   let p5:=nn (fun hu=>k828 hu a9)
   let p6:=fun hu=>k207 hu p5
   let p7:=nn (fun hu=>k836 hu a8 a9)
   let p8:=fun hu=>k201 p7 hu
   let p9:=nn (fun hu=>k766 a0 a3 hu p7)
   let p10:=fun hu=>k359 hu p9
   k529 p4 a2 p6 p8 p10 p1 a1
  have k840:c 2 = 1 → c 48 ≠ 1 → c 29 ≠ 0 → c 44 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k802 hu
   let p2:=nn (fun hu=>k106 hu p0 p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k744 p3 a3 hu p1
   let p5:=nn (fun hu=>k828 hu a5)
   let p6:=fun hu=>k204 hu p5
   let p7:=fun hu=>k230 a0 hu
   let p8:=fun hu=>k377 hu a3 p7
   let p9:=fun hu=>k236 a0 hu
   let p10:=fun hu=>k837 hu p8 p9
   let p11:=fun hu=>k376 hu a3 p7
   let p12:=fun hu=>k662 hu p10 a1 p11
   let p13:=nn (fun hu=>k27 hu p6 p12)
   let p14:=fun hu=>k115 p13 hu
   let p15:=fun hu=>k838 hu a4 a5
   let p16:=fun hu=>k618 hu p6 p11 p10
   let p17:=nn (fun hu=>k90 p16 a1 hu)
   let p18:=fun hu=>k173 p17 hu
   let p19:=fun hu=>k132 hu p5
   let p20:=nn (fun hu=>k95 hu p19 p18)
   let p21:=fun hu=>k321 hu p17
   let p22:=nn (fun hu=>k52 a2 hu p21)
   let p23:=fun hu=>k135 p22 hu
   let p24:=fun hu=>k588 p20 p23 hu
   let p25:=fun hu=>k608 hu p14 p15 p12 p18 p24 a4 p1
   let p26:=nn (fun hu=>k30 hu p4 p25)
   let p27:=fun hu=>k126 hu p26
   let p28:=fun hu=>k832 hu a4 a5
   let p29:=nn (fun hu=>k456 hu p28 p27 a4)
   let p30:=fun hu=>k351 p29 hu
   let p31:=fun hu=>k325 hu p20
   let p32:=nn (fun hu=>k71 p31 p23 hu)
   let p33:=fun hu=>k298 hu p32
   let p34:=fun hu=>k6 hu a0
   let p35:=fun hu=>k839 hu p30 p27 p33 p20 p9 p34 a3 a4 a5
   let p36:=nn (fun hu=>k527 p5 p16 p21 p0 hu p35)
   let p37:=fun hu=>k16 hu p36
   let p38:=nn (fun hu=>k836 hu a4 a5)
   let p39:=fun hu=>k354 p38 hu
   let p40:=nn (fun hu=>k526 p18 hu p5 p21 p0 p35)
   let p41:=fun hu=>k157 p40 hu
   let p42:=nn (fun hu=>k641 p41 hu)
   let p43:=fun hu=>k292 hu p42
   let p44:=fun hu=>k400 hu p37 p39 p43
   let p45:=nn (fun hu=>k88 p44 p15 hu)
   let p46:=fun hu=>k151 p45 hu
   let p47:=fun hu=>k418 hu p27 p4 p46 p28
   let p48:=fun hu=>k207 hu p5
   let p49:=nn (fun hu=>k98 hu p48 a5)
   let p50:=fun hu=>k337 hu p49
   let p51:=fun hu=>k417 hu p27 p4 p50 p28
   let p52:=nn (fun hu=>k73 hu p47 p51)
   let p53:=fun hu=>k343 hu p45
   let p54:=nn (fun hu=>k77 hu p39 p53)
   k359 p52 p54
  have k841:c 2 ≠ 1 → c 29 ≠ 0 → c 44 ≠ 2 → c 47 ≠ 1 → c 28 = 1 → c 52 ≠ 0 → c 53 ≠ 2 → c 21 ≠ 0 → c 51 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k438 hu a7 p0
   let p2:=fun hu=>k744 p1 a2 hu p0
   let p3:=nn (fun hu=>k722 a7 p2 hu a6 a0 p0)
   let p4:=fun hu=>k268 p3 hu
   let p5:=fun hu=>k56 p3 hu
   let p6:=fun hu=>k504 hu a5 p2 p5
   let p7:=nn (fun hu=>k73 p4 p6 hu)
   let p8:=fun hu=>k337 hu a8
   let p9:=fun hu=>k655 hu a2 p0 p7 p8
   let p10:=fun hu=>k507 hu a0 a1 p0
   let p11:=fun hu=>k55 p3 hu
   let p12:=fun hu=>k196 p7 hu
   let p13:=nn (fun hu=>k626 p7 a5 a2 hu p11 p12)
   let p14:=fun hu=>k239 p13 hu
   let p15:=fun hu=>k354 a4 hu
   let p16:=fun hu=>k50 hu a4
   let p17:=fun hu=>k599 hu a0 a7 p0
   let p18:=nn (fun hu=>k563 p4 p2 a2 a5 hu p15 p16 p17 a7)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k343 hu p18
   let p21:=fun hu=>k183 hu a8
   let p22:=nn (fun hu=>k700 a4 hu p20 p21 p6 a2 p0)
   let p23:=fun hu=>k16 hu p22
   let p24:=fun hu=>k533 hu p19 p23
   k584 p9 p1 p0 p10 p14 p24 p20 a4
  have k842:c 29 ≠ 0 → c 44 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k838 hu a2 a3
   let p1:=nn (fun hu=>k836 hu a2 a3)
   let p2:=fun hu=>k834 hu a2 a3
   let p3:=fun hu=>k832 hu a2 a3
   let p4:=nn (fun hu=>k828 hu a3)
   let p5:=fun hu=>k207 hu p4
   let p6:=nn (fun hu=>k98 hu p5 a3)
   let p7:=nn (fun hu=>k841 hu a0 a1 p0 p1 p2 p3 a2 p6)
   let p8:=nn (fun hu=>k840 p7 hu a0 a1 a2 a3)
   let p9:=fun hu=>k236 p7 hu
   let p10:=fun hu=>k230 p7 hu
   let p11:=fun hu=>k377 hu a1 p10
   let p12:=fun hu=>k837 hu p11 p9
   k619 p8 a0 p9 p12
  have k843:c 44 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k828 hu a2)
   let p1:=nn (fun hu=>k836 hu a1 a2)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k201 p1 hu
   let p4:=fun hu=>k802 hu
   let p5:=fun hu=>k438 hu a1 p4
   let p6:=nn (fun hu=>k842 hu a0 a1 a2)
   let p7:=fun hu=>k265 p6 hu
   let p8:=nn (fun hu=>k106 p7 hu p4)
   let p9:=fun hu=>k281 hu p8
   let p10:=nn (fun hu=>k43 p5 p9 hu)
   let p11:=fun hu=>k50 hu p1
   let p12:=fun hu=>k289 hu p8
   let p13:=fun hu=>k132 hu p0
   let p14:=fun hu=>k838 hu a1 a2
   let p15:=fun hu=>k356 hu p6
   let p16:=fun hu=>k727 hu p2 p3 p10 p5 p11 p12 p13 p14 p4 p15
   let p17:=fun hu=>k744 p5 a0 hu p4
   let p18:=fun hu=>k832 hu a1 a2
   let p19:=nn (fun hu=>k722 a1 p17 hu p18 p12 p4)
   let p20:=fun hu=>k268 p19 hu
   let p21:=fun hu=>k834 hu a1 a2
   let p22:=fun hu=>k599 hu p12 a1 p4
   let p23:=nn (fun hu=>k563 p20 p17 a0 p21 hu p2 p11 p22 a1)
   let p24:=fun hu=>k343 hu p23
   let p25:=nn (fun hu=>k490 p0 p16 a2 hu p24)
   let p26:=fun hu=>k123 p10 hu
   let p27:=fun hu=>k486 hu p26 p5
   let p28:=fun hu=>k153 hu p1
   let p29:=nn (fun hu=>k10 p16 p28 hu)
   let p30:=fun hu=>k301 p29 hu
   let p31:=fun hu=>k488 hu p27 p30
   k691 p25 p14 p24 p31
  have k844:c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k802 hu
   let p1:=nn (fun hu=>k836 hu a0 a1)
   let p2:=nn (fun hu=>k843 hu a0 a1)
   let p3:=nn (fun hu=>k768 p0 hu p1 p2)
   let p4:=fun hu=>k834 hu a0 a1
   let p5:=fun hu=>k226 p2 hu
   let p6:=nn (fun hu=>k102 p4 hu p5)
   k222 p3 p6
  have k845:c 52 ≠ 0 → c 44 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k828 hu a2)
   let p1:=fun hu=>k207 hu p0
   let p2:=nn (fun hu=>k98 hu p1 a2)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k226 a1 hu
   let p5:=fun hu=>k800 a2 p4 hu
   let p6:=nn (fun hu=>k102 a0 hu p4)
   let p7:=fun hu=>k222 hu p6
   let p8:=fun hu=>k768 p5 p7 hu a1
   let p9:=fun hu=>k421 hu p8 p3 a2
   let p10:=fun hu=>k809 hu p4
   let p11:=fun hu=>k829 p8 p10 hu a2
   let p12:=fun hu=>k568 p3 p9 p11 hu
   let p13:=nn (fun hu=>k844 hu a2)
   let p14:=fun hu=>k349 hu p13
   let p15:=fun hu=>k138 hu p6
   let p16:=fun hu=>k417 hu p14 p15 p3 p11
   k73 p12 p7 p16
  have k846:c 44 = 2 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k845 hu a0 a1)
   let p1:=fun hu=>k137 hu p0
   let p2:=nn (fun hu=>k844 hu a1)
   let p3:=fun hu=>k349 hu p2
   let p4:=fun hu=>k221 hu p0
   let p5:=nn (fun hu=>k828 hu a1)
   let p6:=fun hu=>k207 hu p5
   let p7:=nn (fun hu=>k98 hu p6 a1)
   let p8:=fun hu=>k337 hu p7
   let p9:=fun hu=>k273 p2 hu
   let p10:=nn (fun hu=>k640 p9 hu)
   let p11:=fun hu=>k125 p10 hu
   let p12:=fun hu=>k423 hu p4 p8 p11
   let p13:=fun hu=>k408 hu p3 p12 p11
   let p14:=nn (fun hu=>k30 p1 hu p13)
   let p15:=fun hu=>k213 p2 hu
   let p16:=fun hu=>k226 a0 hu
   let p17:=fun hu=>k800 a1 p16 hu
   let p18:=nn (fun hu=>k106 p15 hu p17)
   let p19:=fun hu=>k289 hu p18
   let p20:=fun hu=>k316 hu p7
   let p21:=nn (fun hu=>k453 p2 hu p17)
   let p22:=fun hu=>k531 hu p6 p4 p20 p16 p21
   let p23:=nn (fun hu=>k5 hu p19 p22)
   let p24:=fun hu=>k235 p23 hu
   let p25:=nn (fun hu=>k426 a0 hu p24 p22)
   k276 p14 p25
  have k847:c 52 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k846 hu a1
   let p1:=fun hu=>k809 hu a0
   let p2:=fun hu=>k396 hu p0 p1
   let p3:=nn (fun hu=>k102 p2 hu a0)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k844 hu a1)
   let p6:=fun hu=>k349 hu p5
   let p7:=fun hu=>k138 hu p3
   let p8:=nn (fun hu=>k828 hu a1)
   let p9:=fun hu=>k207 hu p8
   let p10:=nn (fun hu=>k98 hu p9 a1)
   let p11:=fun hu=>k337 hu p10
   let p12:=fun hu=>k273 p5 hu
   let p13:=nn (fun hu=>k640 p12 hu)
   let p14:=fun hu=>k125 p13 hu
   let p15:=fun hu=>k417 hu p6 p7 p11 p14
   let p16:=nn (fun hu=>k73 hu p4 p15)
   let p17:=fun hu=>k359 p16 hu
   let p18:=nn (fun hu=>k568 p11 hu p14 p16)
   let p19:=nn (fun hu=>k421 p18 hu p11 a1)
   let p20:=fun hu=>k354 p19 hu
   let p21:=fun hu=>k800 a1 a0 hu
   let p22:=nn (fun hu=>k453 p5 hu p21)
   let p23:=fun hu=>k155 hu p22
   let p24:=nn (fun hu=>k632 p23 hu)
   let p25:=fun hu=>k264 hu p24
   let p26:=fun hu=>k766 hu p25 p17 p19
   let p27:=fun hu=>k213 p5 hu
   let p28:=nn (fun hu=>k106 p27 hu p21)
   let p29:=fun hu=>k289 hu p28
   let p30:=fun hu=>k723 hu p26 p14 p29 p21 p8 p1 a0
   k77 p17 p20 p30
  have k848:c 41 = 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k844 hu a1)
   let p1:=fun hu=>k802 hu
   let p2:=nn (fun hu=>k453 p0 hu p1)
   let p3:=fun hu=>k155 hu p2
   let p4:=nn (fun hu=>k632 p3 hu)
   let p5:=fun hu=>k264 hu p4
   let p6:=fun hu=>k359 a0 hu
   let p7:=nn (fun hu=>k828 hu a1)
   let p8:=fun hu=>k207 hu p7
   let p9:=nn (fun hu=>k98 hu p8 a1)
   let p10:=fun hu=>k337 hu p9
   let p11:=fun hu=>k273 p0 hu
   let p12:=nn (fun hu=>k640 p11 hu)
   let p13:=fun hu=>k125 p12 hu
   let p14:=nn (fun hu=>k568 p10 hu p13 a0)
   let p15:=nn (fun hu=>k421 p14 hu p10 a1)
   let p16:=fun hu=>k766 hu p5 p6 p15
   let p17:=nn (fun hu=>k702 p2 p16 p7 hu)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k354 p15 hu
   let p20:=fun hu=>k157 p17 hu
   let p21:=nn (fun hu=>k641 p20 hu)
   let p22:=fun hu=>k292 hu p21
   let p23:=fun hu=>k400 hu p18 p19 p22
   let p24:=fun hu=>k379 hu p22
   let p25:=nn (fun hu=>k847 hu a1)
   let p26:=fun hu=>k151 hu p25
   k88 p23 p24 p26
  have k849:c 35 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k844 hu a1)
   let p1:=fun hu=>k802 hu
   let p2:=nn (fun hu=>k453 p0 hu p1)
   let p3:=nn (fun hu=>k828 hu a1)
   let p4:=nn (fun hu=>k702 p2 hu p3 a0)
   let p5:=fun hu=>k299 p4 hu
   let p6:=fun hu=>k155 hu p2
   let p7:=nn (fun hu=>k632 p6 hu)
   let p8:=fun hu=>k264 hu p7
   let p9:=fun hu=>k669 hu p8 a0
   let p10:=nn (fun hu=>k35 p5 p9 hu)
   let p11:=fun hu=>k187 p4 hu
   let p12:=fun hu=>k848 hu a1
   let p13:=nn (fun hu=>k847 hu a1)
   let p14:=fun hu=>k223 hu p13
   let p15:=nn (fun hu=>k73 p12 hu p14)
   let p16:=fun hu=>k103 hu p13
   let p17:=fun hu=>k687 p15 hu p16
   let p18:=nn (fun hu=>k15 p11 hu p17)
   let p19:=fun hu=>k305 p18 hu
   let p20:=nn (fun hu=>k63 a0 p19 hu)
   k261 p10 p20
  have k850:c 51 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k849 hu a1)
   let p1:=fun hu=>k304 hu p0
   let p2:=fun hu=>k848 hu a1
   let p3:=nn (fun hu=>k847 hu a1)
   let p4:=fun hu=>k223 hu p3
   let p5:=nn (fun hu=>k73 p2 hu p4)
   let p6:=fun hu=>k360 p5 hu
   let p7:=fun hu=>k157 p0 hu
   let p8:=nn (fun hu=>k641 p7 hu)
   let p9:=fun hu=>k292 hu p8
   let p10:=fun hu=>k400 hu p1 p6 p9
   let p11:=fun hu=>k379 hu p9
   let p12:=fun hu=>k151 hu p3
   k88 p10 p11 p12
  have k851:c 51 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k850 hu a0)
   let p1:=nn (fun hu=>k828 hu a0)
   k207 p0 p1
  have k852:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=fun hu=>k100 a0 hu
   k850 p0 p1
  have k853:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k101 a0 hu
   k828 p0 p1
  have k854:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k185 a0 hu
   k851 p0
  have k855:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k208 hu a0
   k828 p0 p1
  have k856:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k318 a0 hu
   k851 p0
  have k857:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k339 a0 hu
   k851 p0
  have k858:c 52 ≠ 0 → c 8 ≠ 0 → c 42 ≠ 1 → c 35 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 hu a3
   let p1:=fun hu=>k157 a3 hu
   let p2:=nn (fun hu=>k641 p1 hu)
   let p3:=fun hu=>k292 hu p2
   let p4:=fun hu=>k400 hu p0 a2 p3
   let p5:=fun hu=>k379 hu p3
   let p6:=nn (fun hu=>k88 p4 p5 hu)
   let p7:=fun hu=>k343 hu p6
   let p8:=nn (fun hu=>k77 hu a2 p7)
   let p9:=fun hu=>k359 hu p8
   let p10:=fun hu=>k151 p6 hu
   let p11:=nn (fun hu=>k102 a0 hu p10)
   let p12:=fun hu=>k222 hu p11
   let p13:=nn (fun hu=>k73 p9 p12 hu)
   let p14:=fun hu=>k138 hu p11
   let p15:=fun hu=>k444 hu p14 p13 a1
   let p16:=fun hu=>k802 hu
   let p17:=fun hu=>k438 hu p15 p16
   let p18:=fun hu=>k499 hu a3 p17
   let p19:=fun hu=>k65 a3 hu
   let p20:=fun hu=>k353 hu p8
   let p21:=fun hu=>k856 hu
   let p22:=nn (fun hu=>k49 p20 hu p21)
   let p23:=fun hu=>k583 hu p17 p19 p7 p22
   let p24:=fun hu=>k612 hu p18 p19 p23 p15 p16
   let p25:=fun hu=>k853 hu
   let p26:=fun hu=>k540 hu p24 p23 p25
   let p27:=fun hu=>k608 hu p26 p5 p24 p18 p19 p15 p16
   let p28:=nn (fun hu=>k30 hu p14 p27)
   let p29:=fun hu=>k126 hu p28
   let p30:=nn (fun hu=>k417 p13 p29 p14 a1 hu)
   k511 p30 p26 p16 p2
  have k859:c 44 = 2 → c 42 ≠ 1 → c 35 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k304 hu a2
   let p2:=fun hu=>k157 a2 hu
   let p3:=nn (fun hu=>k641 p2 hu)
   let p4:=fun hu=>k292 hu p3
   let p5:=fun hu=>k400 hu p1 a1 p4
   let p6:=fun hu=>k226 a0 hu
   let p7:=fun hu=>k809 hu p6
   let p8:=nn (fun hu=>k88 p5 p7 hu)
   let p9:=fun hu=>k343 hu p8
   let p10:=nn (fun hu=>k77 hu a1 p9)
   let p11:=fun hu=>k353 hu p10
   let p12:=fun hu=>k856 hu
   let p13:=nn (fun hu=>k49 p11 hu p12)
   let p14:=nn (fun hu=>k768 p0 hu p13 a0)
   let p15:=fun hu=>k853 hu
   let p16:=fun hu=>k359 hu p10
   let p17:=fun hu=>k763 p13 hu p16 a0
   let p18:=fun hu=>k258 hu a0
   let p19:=nn (fun hu=>k58 p17 hu p18)
   let p20:=fun hu=>k276 hu p19
   let p21:=fun hu=>k433 hu p20 p14 p6
   let p22:=fun hu=>k438 hu p21 p0
   let p23:=fun hu=>k499 hu a2 p22
   let p24:=fun hu=>k65 a2 hu
   let p25:=fun hu=>k583 hu p22 p24 p9 p13
   let p26:=fun hu=>k230 hu p19
   let p27:=fun hu=>k599 hu p26 p21 p0
   let p28:=fun hu=>k606 p15 hu p23 p24 p25 p27 p21 p0
   let p29:=fun hu=>k612 hu p23 p24 p25 p21 p0
   let p30:=nn (fun hu=>k441 hu p14 a0 p28 p6 p0 p29 p23 p24)
   k540 p30 p29 p25 p15
  have k860:c 42 ≠ 1 → c 35 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k304 hu a1
   let p1:=fun hu=>k157 a1 hu
   let p2:=nn (fun hu=>k641 p1 hu)
   let p3:=fun hu=>k292 hu p2
   let p4:=fun hu=>k400 hu p0 a0 p3
   let p5:=fun hu=>k379 hu p3
   let p6:=nn (fun hu=>k88 p4 p5 hu)
   let p7:=fun hu=>k343 hu p6
   let p8:=nn (fun hu=>k77 hu a0 p7)
   let p9:=fun hu=>k359 hu p8
   let p10:=fun hu=>k859 hu a0 a1
   let p11:=fun hu=>k396 hu p10 p5
   let p12:=fun hu=>k151 p6 hu
   let p13:=nn (fun hu=>k102 p11 hu p12)
   let p14:=fun hu=>k222 hu p13
   let p15:=nn (fun hu=>k73 p9 p14 hu)
   let p16:=fun hu=>k853 hu
   let p17:=fun hu=>k353 hu p8
   let p18:=fun hu=>k138 hu p13
   let p19:=fun hu=>k515 p15 hu p16 p17 p18
   let p20:=nn (fun hu=>k858 p11 hu a0 a1)
   let p21:=fun hu=>k381 p20 p14 hu
   let p22:=fun hu=>k196 p15 hu
   let p23:=nn (fun hu=>k645 p20 hu p22 p17)
   k823 p19 p11 p21 p20 p23
  have k861:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k802 hu
   let p1:=nn (fun hu=>k860 hu a0)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k856 hu
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k304 hu a0
   let p7:=fun hu=>k310 hu p1
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k189 hu p8
   let p10:=nn (fun hu=>k10 p5 hu p9)
   let p11:=fun hu=>k259 hu a0
   let p12:=fun hu=>k855 hu
   let p13:=nn (fun hu=>k522 p10 p11 hu p12)
   let p14:=fun hu=>k172 hu p13
   let p15:=fun hu=>k217 p10 hu
   let p16:=nn (fun hu=>k110 hu p15 p12)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k854 hu
   let p19:=fun hu=>k520 hu p14 p17 p18
   let p20:=fun hu=>k523 p0 hu p19 p12 p7 p5
   let p21:=fun hu=>k438 hu p20 p0
   let p22:=fun hu=>k360 hu p1
   let p23:=fun hu=>k852 hu
   let p24:=fun hu=>k494 p22 p18 p2 p23 hu
   let p25:=fun hu=>k753 p14 hu p24 p0 p16 p8 p5
   let p26:=fun hu=>k744 p21 p25 hu p0
   let p27:=nn (fun hu=>k688 p8 p21 p18 p12 hu p17 p25 p0)
   let p28:=fun hu=>k166 hu p27
   let p29:=nn (fun hu=>k851 hu)
   let p30:=nn (fun hu=>k657 p29 p15 hu p28)
   let p31:=fun hu=>k321 hu p27
   let p32:=nn (fun hu=>k782 p28 hu p30 p17 p31)
   let p33:=fun hu=>k232 p32 hu
   let p34:=fun hu=>k746 hu p5 p15 p24 p25 p0
   let p35:=nn (fun hu=>k86 p33 p34 hu)
   let p36:=fun hu=>k240 hu p35
   let p37:=nn (fun hu=>k737 p26 hu p36 p20 p24 p0)
   let p38:=fun hu=>k200 p4 hu
   let p39:=fun hu=>k342 p1 hu
   let p40:=fun hu=>k396 hu p25 p39
   let p41:=fun hu=>k823 p20 p40 p24 hu p30
   let p42:=fun hu=>k857 hu
   let p43:=nn (fun hu=>k14 p41 hu p42)
   let p44:=fun hu=>k119 p43 hu
   let p45:=nn (fun hu=>k93 p38 p44 hu)
   let p46:=fun hu=>k196 hu p45
   let p47:=nn (fun hu=>k73 hu p22 p46)
   k268 p37 p47
  have k862:c 14 = 0 → c 41 ≠ 0 → c 42 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k855 hu
   let p1:=fun hu=>k310 hu a2
   let p2:=fun hu=>k354 hu a2
   let p3:=fun hu=>k856 hu
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k152 hu p4
   let p6:=nn (fun hu=>k851 hu)
   let p7:=fun hu=>k854 hu
   let p8:=fun hu=>k802 hu
   let p9:=fun hu=>k203 a0 hu
   let p10:=nn (fun hu=>k110 p9 hu p0)
   let p11:=fun hu=>k360 hu a2
   let p12:=fun hu=>k342 a2 hu
   let p13:=nn (fun hu=>k73 a1 p11 hu)
   let p14:=fun hu=>k223 p13 hu
   let p15:=nn (fun hu=>k724 p6 hu p7 p8 p10 p11 p2 p12 p14)
   let p16:=fun hu=>k852 hu
   let p17:=fun hu=>k494 p11 p7 p2 p16 hu
   let p18:=nn (fun hu=>k686 p13 p16 p2 hu p7)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k55 hu p18
   let p21:=fun hu=>k861 hu
   let p22:=fun hu=>k702 hu p5 p10 p21
   let p23:=fun hu=>k453 hu p22 p8
   let p24:=nn (fun hu=>k737 p19 p20 hu p23 p17 p8)
   let p25:=fun hu=>k258 p24 hu
   let p26:=nn (fun hu=>k423 p18 a1 hu p17)
   let p27:=fun hu=>k164 a0 hu
   let p28:=fun hu=>k289 p15 hu
   let p29:=nn (fun hu=>k527 p10 p27 hu p28 p1 p5)
   let p30:=fun hu=>k358 hu p29
   let p31:=nn (fun hu=>k455 p15 p17 p25 p2 hu p26 p30 p12)
   let p32:=fun hu=>k525 hu p0 p1 p5 p31 p7
   let p33:=fun hu=>k236 p15 hu
   k45 p32 p33 p30
  have k863:c 52 ≠ 0 → c 41 ≠ 0 → c 42 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k862 hu a1 a2
   let p1:=fun hu=>k802 hu
   let p2:=fun hu=>k360 hu a2
   let p3:=nn (fun hu=>k73 a1 p2 hu)
   let p4:=fun hu=>k223 p3 hu
   let p5:=nn (fun hu=>k102 a0 hu p4)
   let p6:=fun hu=>k138 hu p5
   let p7:=fun hu=>k852 hu
   let p8:=fun hu=>k354 hu a2
   let p9:=fun hu=>k854 hu
   let p10:=nn (fun hu=>k686 p3 p7 p8 hu p9)
   let p11:=fun hu=>k55 hu p10
   let p12:=fun hu=>k861 hu
   let p13:=nn (fun hu=>k701 p0 p9 p2 p12 hu p1)
   let p14:=fun hu=>k258 hu p13
   let p15:=fun hu=>k494 p2 p9 p8 p7 hu
   let p16:=nn (fun hu=>k737 p6 p11 p14 hu p15 p1)
   let p17:=fun hu=>k855 hu
   let p18:=fun hu=>k310 hu a2
   let p19:=fun hu=>k856 hu
   let p20:=nn (fun hu=>k49 hu p8 p19)
   let p21:=fun hu=>k152 hu p20
   let p22:=nn (fun hu=>k523 p1 p16 hu p17 p18 p21)
   let p23:=nn (fun hu=>k453 p16 hu p1)
   let p24:=fun hu=>k678 p23 hu p12 a0 p1
   k775 p0 p22 p9 p24
  have k864:c 41 ≠ 0 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k360 hu a1
   let p2:=nn (fun hu=>k863 hu a0 a1)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k854 hu
   let p5:=fun hu=>k852 hu
   let p6:=fun hu=>k354 hu a1
   let p7:=nn (fun hu=>k718 p1 p3 hu a0 p4 p5 p6)
   let p8:=fun hu=>k25 p7 hu
   let p9:=fun hu=>k310 hu a1
   let p10:=fun hu=>k856 hu
   let p11:=nn (fun hu=>k49 hu p6 p10)
   let p12:=fun hu=>k152 hu p11
   let p13:=fun hu=>k342 a1 hu
   let p14:=fun hu=>k484 p9 p12 p5 p4 p2 hu p13
   let p15:=fun hu=>k23 hu p7
   let p16:=nn (fun hu=>k456 p8 p14 p15 hu)
   let p17:=fun hu=>k855 hu
   let p18:=nn (fun hu=>k523 p0 p16 hu p17 p9 p12)
   let p19:=fun hu=>k134 p18 hu
   let p20:=fun hu=>k319 p18 hu
   let p21:=fun hu=>k356 hu p18
   let p22:=nn (fun hu=>k851 hu)
   let p23:=fun hu=>k141 hu p7
   let p24:=fun hu=>k103 p2 hu
   let p25:=fun hu=>k724 p22 p23 p4 p0 hu p1 p6 p13 p24
   let p26:=nn (fun hu=>k110 hu p25 p17)
   let p27:=nn (fun hu=>k453 p16 hu p0)
   let p28:=fun hu=>k44 p27 hu
   let p29:=fun hu=>k131 hu p26
   let p30:=nn (fun hu=>k396 p2 hu p13)
   let p31:=fun hu=>k756 hu p16 a0 p30 p14 p0 p12
   let p32:=nn (fun hu=>k770 p19 p20 p21 p26 p22 p25 p28 p29 hu p31)
   let p33:=fun hu=>k155 hu p27
   let p34:=nn (fun hu=>k632 p33 hu)
   let p35:=fun hu=>k264 hu p34
   let p36:=fun hu=>k861 hu
   k669 p32 p35 p36
  have k865:c 14 ≠ 0 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k802 hu
   let p1:=nn (fun hu=>k864 hu a1)
   let p2:=fun hu=>k221 p1 hu
   let p3:=fun hu=>k854 hu
   let p4:=fun hu=>k360 hu a1
   let p5:=fun hu=>k861 hu
   let p6:=nn (fun hu=>k701 a0 p3 p4 p5 hu p0)
   let p7:=fun hu=>k226 p6 hu
   let p8:=nn (fun hu=>k102 p2 hu p7)
   let p9:=fun hu=>k138 hu p8
   let p10:=fun hu=>k268 hu p1
   let p11:=fun hu=>k258 hu p6
   let p12:=fun hu=>k354 hu a1
   let p13:=fun hu=>k852 hu
   let p14:=fun hu=>k494 p4 p3 p12 p13 hu
   let p15:=nn (fun hu=>k737 p9 p10 p11 hu p14 p0)
   let p16:=fun hu=>k855 hu
   let p17:=fun hu=>k310 hu a1
   let p18:=fun hu=>k856 hu
   let p19:=nn (fun hu=>k49 hu p12 p18)
   let p20:=fun hu=>k152 hu p19
   let p21:=nn (fun hu=>k523 p0 p15 hu p16 p17 p20)
   let p22:=nn (fun hu=>k453 p15 hu p0)
   let p23:=fun hu=>k678 p22 hu p5 p2 p0
   k775 a0 p21 p3 p23
  have k866:c 33 ≠ 2 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k354 hu a1
   let p1:=fun hu=>k856 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k152 hu p2
   let p4:=nn (fun hu=>k851 hu)
   let p5:=nn (fun hu=>k865 hu a1)
   let p6:=fun hu=>k209 hu p5
   let p7:=fun hu=>k28 p5 hu
   let p8:=nn (fun hu=>k657 p4 hu p6 p7)
   let p9:=fun hu=>k861 hu
   let p10:=fun hu=>k702 hu p3 p8 p9
   let p11:=nn (fun hu=>k864 hu a1)
   let p12:=fun hu=>k268 hu p11
   let p13:=fun hu=>k802 hu
   let p14:=fun hu=>k453 hu p10 p13
   let p15:=fun hu=>k360 hu a1
   let p16:=fun hu=>k854 hu
   let p17:=fun hu=>k852 hu
   let p18:=fun hu=>k494 p15 p16 p0 p17 hu
   let p19:=nn (fun hu=>k737 hu p12 a0 p14 p18 p13)
   let p20:=nn (fun hu=>k744 p10 hu p19 p13)
   let p21:=fun hu=>k226 p20 hu
   let p22:=fun hu=>k31 hu p19
   let p23:=fun hu=>k75 p11 hu
   let p24:=fun hu=>k160 p19 hu
   let p25:=fun hu=>k194 p11 hu
   let p26:=fun hu=>k221 p11 hu
   let p27:=fun hu=>k342 a1 hu
   k449 p21 p22 p23 p24 p0 p25 p26 p27
  have k867:c 42 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k865 hu a0)
   let p1:=fun hu=>k164 p0 hu
   let p2:=nn (fun hu=>k851 hu)
   let p3:=fun hu=>k209 hu p0
   let p4:=fun hu=>k28 p0 hu
   let p5:=nn (fun hu=>k657 p2 hu p3 p4)
   let p6:=fun hu=>k360 hu a0
   let p7:=fun hu=>k854 hu
   let p8:=fun hu=>k354 hu a0
   let p9:=fun hu=>k852 hu
   let p10:=fun hu=>k494 p6 p7 p8 p9 hu
   let p11:=fun hu=>k856 hu
   let p12:=nn (fun hu=>k49 hu p8 p11)
   let p13:=fun hu=>k152 hu p12
   let p14:=fun hu=>k861 hu
   let p15:=fun hu=>k702 hu p13 p5 p14
   let p16:=nn (fun hu=>k866 hu a0)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k802 hu
   let p19:=fun hu=>k744 p15 p17 hu p18
   let p20:=fun hu=>k277 hu p16
   let p21:=nn (fun hu=>k30 hu p19 p20)
   let p22:=fun hu=>k126 hu p21
   let p23:=fun hu=>k453 hu p15 p18
   let p24:=nn (fun hu=>k456 hu p10 p22 p23)
   let p25:=nn (fun hu=>k599 p24 hu p23 p18)
   let p26:=fun hu=>k289 p25 hu
   let p27:=fun hu=>k310 hu a0
   let p28:=nn (fun hu=>k527 p5 p1 hu p26 p27 p13)
   let p29:=fun hu=>k53 hu p28
   let p30:=fun hu=>k236 p25 hu
   let p31:=fun hu=>k240 p16 hu
   let p32:=fun hu=>k837 hu p31 p30
   let p33:=fun hu=>k619 hu p29 p30 p32
   let p34:=fun hu=>k321 p28 hu
   k90 p1 p33 p34
  have k868:c 14 ≠ 0 → c 33 = 2 → c 26 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k861 hu
   let p1:=fun hu=>k258 a1 hu
   let p2:=fun hu=>k60 hu a1
   let p3:=fun hu=>k789 p2 hu
   let p4:=fun hu=>k696 hu p0 p1 p3
   let p5:=fun hu=>k231 hu a1
   let p6:=fun hu=>k854 hu
   let p7:=fun hu=>k570 hu p5 a0 p2 p6
   let p8:=nn (fun hu=>k851 hu)
   let p9:=nn (fun hu=>k27 a0 hu p4)
   let p10:=fun hu=>k204 p9 hu
   let p11:=nn (fun hu=>k657 p8 p10 hu p4)
   let p12:=nn (fun hu=>k782 p4 p7 p11 a0 hu)
   let p13:=fun hu=>k744 a2 p1 hu p3
   let p14:=fun hu=>k277 hu a1
   let p15:=nn (fun hu=>k30 hu p13 p14)
   let p16:=fun hu=>k159 p15 hu
   let p17:=nn (fun hu=>k683 a3 p16 a2 p6 hu a0 p1 p3)
   k321 p12 p17
  have k869:c 33 = 2 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k60 hu a0
   let p1:=fun hu=>k789 p0 hu
   let p2:=fun hu=>k438 hu a1 p1
   let p3:=fun hu=>k258 a0 hu
   let p4:=fun hu=>k744 p2 p3 hu p1
   let p5:=fun hu=>k277 hu a0
   let p6:=nn (fun hu=>k30 hu p4 p5)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k456 hu a2 p7 a1)
   let p9:=nn (fun hu=>k599 p8 hu a1 p1)
   let p10:=fun hu=>k289 p9 hu
   let p11:=nn (fun hu=>k106 hu p10 p1)
   let p12:=fun hu=>k265 hu p11
   let p13:=nn (fun hu=>k868 hu a0 p2 a2)
   let p14:=fun hu=>k164 p13 hu
   let p15:=fun hu=>k236 p9 hu
   let p16:=fun hu=>k240 a0 hu
   let p17:=fun hu=>k837 hu p16 p15
   let p18:=fun hu=>k619 hu p12 p15 p17
   let p19:=nn (fun hu=>k90 p14 p18 hu)
   let p20:=fun hu=>k321 hu p19
   let p21:=nn (fun hu=>k52 p12 hu p20)
   let p22:=nn (fun hu=>k843 p3 a1 hu)
   let p23:=fun hu=>k173 p19 hu
   let p24:=fun hu=>k203 p13 hu
   let p25:=fun hu=>k861 hu
   let p26:=fun hu=>k696 hu p25 p3 p1
   let p27:=fun hu=>k853 hu
   let p28:=fun hu=>k209 hu p13
   let p29:=nn (fun hu=>k705 p22 p23 p20 p10 hu p2 p24 p26 p27 p28 p25)
   k135 p21 p29
  have k870:c 44 ≠ 2 → c 10 ≠ 0 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k438 hu a2 p0
   let p2:=fun hu=>k744 p1 a0 hu p0
   let p3:=fun hu=>k869 hu a2 a3
   let p4:=nn (fun hu=>k737 p2 hu p3 a2 a3 p0)
   let p5:=fun hu=>k268 p4 hu
   let p6:=fun hu=>k676 hu a0 p0
   let p7:=fun hu=>k56 p4 hu
   let p8:=fun hu=>k504 hu p6 p2 p7
   let p9:=nn (fun hu=>k73 p5 p8 hu)
   let p10:=fun hu=>k852 hu
   let p11:=fun hu=>k55 p4 hu
   let p12:=fun hu=>k854 hu
   let p13:=nn (fun hu=>k686 p9 p10 hu p11 p12)
   let p14:=nn (fun hu=>k416 p11 p7 hu p2 a3)
   let p15:=fun hu=>k24 p14 hu
   let p16:=fun hu=>k600 hu p2 p6 p15 a2
   let p17:=fun hu=>k361 p9 hu
   let p18:=fun hu=>k861 hu
   let p19:=fun hu=>k691 hu p16 p17 p18
   k700 p13 p19 p17 a1 p8 a0 p0
  have k871:c 42 ≠ 2 → c 35 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k602 a1 hu a0 a2)
   let p1:=fun hu=>k867 hu
   let p2:=nn (fun hu=>k77 hu p1 a0)
   k309 p0 p2
  have k872:c 41 = 0 → c 52 ≠ 2 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k102 p0 hu a1)
   let p2:=fun hu=>k138 hu p1
   let p3:=fun hu=>k268 hu a0
   let p4:=fun hu=>k869 hu a2 a3
   let p5:=fun hu=>k802 hu
   k737 p2 p3 p4 a2 a3 p5
  have k873:c 14 = 0 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k870 hu p1 a1 a2)
   let p3:=fun hu=>k84 hu p2
   let p4:=fun hu=>k869 hu a1 a2
   let p5:=fun hu=>k509 hu p3 p4
   let p6:=fun hu=>k226 p2 hu
   let p7:=fun hu=>k872 hu p6 a1 a2
   let p8:=fun hu=>k809 hu p6
   let p9:=fun hu=>k867 hu
   let p10:=fun hu=>k582 hu p8 p7 p6
   let p11:=nn (fun hu=>k77 hu p9 p10)
   let p12:=fun hu=>k353 hu p11
   let p13:=fun hu=>k856 hu
   let p14:=nn (fun hu=>k49 p12 hu p13)
   let p15:=fun hu=>k871 p10 hu p8
   let p16:=fun hu=>k203 a0 hu
   let p17:=fun hu=>k855 hu
   let p18:=nn (fun hu=>k110 p16 hu p17)
   let p19:=fun hu=>k132 hu p18
   let p20:=fun hu=>k438 hu a1 p0
   let p21:=fun hu=>k115 a0 hu
   let p22:=fun hu=>k28 a0 hu
   let p23:=nn (fun hu=>k704 p0 p5 p6 p7 p8 p14 p15 p19 hu p20 p21 p22)
   let p24:=fun hu=>k192 hu p23
   let p25:=fun hu=>k327 hu p23
   let p26:=fun hu=>k486 hu p25 p20
   k534 p24 p26 p15 p10 p14
  have k874:c 52 ≠ 2 → c 41 ≠ 0 → c 14 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k864 a1 hu
   let p1:=fun hu=>k809 hu a0
   let p2:=fun hu=>k582 hu p1 a1 a0
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=fun hu=>k353 hu p3
   let p5:=fun hu=>k856 hu
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k861 hu
   let p8:=fun hu=>k691 hu p1 p2 p7
   let p9:=nn (fun hu=>k521 p6 p2 p8 hu)
   let p10:=fun hu=>k802 hu
   let p11:=fun hu=>k689 p9 p1 p2 a3 hu p10
   let p12:=nn (fun hu=>k27 a2 hu p11)
   let p13:=fun hu=>k871 p2 hu p1
   let p14:=fun hu=>k583 hu a3 p13 p2 p6
   let p15:=fun hu=>k855 hu
   let p16:=nn (fun hu=>k110 p14 hu p15)
   k204 p12 p16
  have k875:c 52 = 2 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k802 hu
   let p1:=fun hu=>k438 hu a1 p0
   let p2:=fun hu=>k226 hu a0
   let p3:=fun hu=>k744 p1 p2 hu p0
   let p4:=fun hu=>k139 hu a0
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k159 p5 hu
   let p7:=fun hu=>k869 hu a1 a2
   k737 p3 p6 p7 a1 a2 p0
  have k876:c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k875 hu a0 a1
   let p1:=fun hu=>k872 hu p0 a0 a1
   let p2:=fun hu=>k873 hu a0 a1
   let p3:=fun hu=>k802 hu
   let p4:=fun hu=>k438 hu a0 p3
   k874 p0 p1 p2 p4
  have k877:c 52 ≠ 2 → c 41 ≠ 0 → c 21 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k853 hu
   let p1:=fun hu=>k864 a1 hu
   let p2:=fun hu=>k809 hu a0
   let p3:=fun hu=>k582 hu p2 a1 a0
   let p4:=nn (fun hu=>k77 hu p1 p3)
   let p5:=fun hu=>k353 hu p4
   let p6:=fun hu=>k802 hu
   let p7:=nn (fun hu=>k453 a2 hu p6)
   let p8:=fun hu=>k531 hu p0 a1 p5 a0 p7
   let p9:=fun hu=>k213 a2 hu
   let p10:=nn (fun hu=>k106 p9 hu p6)
   let p11:=fun hu=>k289 hu p10
   let p12:=nn (fun hu=>k5 hu p11 p8)
   let p13:=fun hu=>k235 p12 hu
   let p14:=fun hu=>k856 hu
   let p15:=nn (fun hu=>k49 p5 hu p14)
   let p16:=fun hu=>k201 p15 hu
   let p17:=fun hu=>k41 a2 hu
   k530 p8 p13 p0 p16 a1 p5 a0 p2 p17
  have k878:c 41 ≠ 0 → c 21 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k861 hu
   let p1:=fun hu=>k802 hu
   let p2:=nn (fun hu=>k453 a1 hu p1)
   let p3:=nn (fun hu=>k851 hu)
   let p4:=fun hu=>k213 a1 hu
   let p5:=nn (fun hu=>k106 p4 hu p1)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k877 hu a0 a1)
   let p8:=fun hu=>k103 hu p7
   let p9:=fun hu=>k824 p0 p6 p2 p8 hu
   let p10:=fun hu=>k678 p2 hu p0 p8 p1
   let p11:=nn (fun hu=>k657 p3 hu p9 p10)
   let p12:=nn (fun hu=>k702 p2 hu p11 p0)
   let p13:=fun hu=>k187 p12 hu
   let p14:=fun hu=>k223 hu p7
   let p15:=nn (fun hu=>k73 a0 hu p14)
   let p16:=fun hu=>k687 p15 hu p8
   let p17:=nn (fun hu=>k15 p13 hu p16)
   let p18:=fun hu=>k305 p17 hu
   let p19:=fun hu=>k299 p12 hu
   let p20:=fun hu=>k155 hu p2
   let p21:=nn (fun hu=>k632 p20 hu)
   let p22:=fun hu=>k264 hu p21
   let p23:=fun hu=>k669 hu p22 p0
   let p24:=nn (fun hu=>k35 p19 p23 hu)
   let p25:=fun hu=>k261 p24 hu
   k63 p0 p18 p25
  have k879:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k802 hu
   let p1:=nn (fun hu=>k453 a0 hu p0)
   let p2:=nn (fun hu=>k851 hu)
   let p3:=fun hu=>k861 hu
   let p4:=fun hu=>k213 a0 hu
   let p5:=nn (fun hu=>k106 p4 hu p0)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k878 hu a0)
   let p8:=fun hu=>k221 p7 hu
   let p9:=fun hu=>k824 p3 p6 p1 p8 hu
   let p10:=fun hu=>k678 p1 hu p3 p8 p0
   let p11:=nn (fun hu=>k657 p2 hu p9 p10)
   let p12:=nn (fun hu=>k702 p1 hu p11 p3)
   let p13:=fun hu=>k152 p12 hu
   let p14:=fun hu=>k155 hu p1
   let p15:=nn (fun hu=>k632 p14 hu)
   let p16:=fun hu=>k264 hu p15
   let p17:=fun hu=>k359 p7 hu
   let p18:=fun hu=>k766 p12 p16 p17 hu
   let p19:=fun hu=>k856 hu
   k49 p13 p18 p19
  have k880:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k879 hu
   let p1:=fun hu=>k802 hu
   k438 a0 p0 p1
  have k881:c 53 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k876 hu a0)
   k879 p0
  have k882:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k876 hu p0)
   k879 p1
  have k883:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=fun hu=>k854 hu
   let p2:=fun hu=>k311 a0 hu
   let p3:=fun hu=>k189 hu a0
   let p4:=fun hu=>k852 hu
   let p5:=nn (fun hu=>k881 hu)
   let p6:=fun hu=>k245 a0 hu
   let p7:=nn (fun hu=>k495 p1 p2 p3 hu p4 p5 p6)
   let p8:=fun hu=>k802 hu
   let p9:=fun hu=>k880 hu
   k613 p0 p7 p5 p8 p9
  have k884:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=nn (fun hu=>k881 hu)
   let p2:=fun hu=>k381 hu p0 p1
   let p3:=fun hu=>k857 hu
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k194 a0 hu
   let p6:=fun hu=>k382 hu p0 p1
   let p7:=nn (fun hu=>k93 p5 hu p6)
   k119 p4 p7
  have k885:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k226 hu a0
   let p2:=fun hu=>k884 hu
   let p3:=fun hu=>k223 hu a0
   let p4:=nn (fun hu=>k73 p2 hu p3)
   let p5:=fun hu=>k103 hu a0
   let p6:=fun hu=>k882 hu
   let p7:=nn (fun hu=>k504 p4 p5 hu p6)
   let p8:=fun hu=>k802 hu
   k744 p0 p1 p7 p8
  have k886:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k809 a0 hu)
   k885 p0
  have k887:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k886 hu
   let p1:=fun hu=>k884 hu
   let p2:=fun hu=>k885 hu
   k582 a0 p0 p1 p2
  have k888:c 42 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k867 hu
   let p1:=fun hu=>k887 hu
   k77 a0 p0 p1
  have k889:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=fun hu=>k860 p0 hu
   let p2:=fun hu=>k305 a0 hu
   let p3:=nn (fun hu=>k63 p1 p2 hu)
   let p4:=fun hu=>k16 hu a0
   let p5:=fun hu=>k887 hu
   let p6:=fun hu=>k886 hu
   k602 p3 p4 p5 p6
  have k890:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k309 a0 hu
   k888 p0
  have k891:False :=
   let p0:=fun hu=>k890 hu
   let p1:=fun hu=>k889 hu
   let p2:=fun hu=>k883 hu
   k15 p0 p1 p2
  exact k891
