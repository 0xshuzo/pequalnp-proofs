import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27820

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

end PEqualNP.Outside.L_lib_27820

open PEqualNP.Outside.L_lib_27820 in
theorem PEqualNP.Outside.L_lib_27820 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 30), (0, 38), (0, 56), (1, 4), (1, 5), (1, 6), (1, 15), (2, 14), (2, 35), (2, 43), (2, 55), (3, 6), (3, 15), (3, 25), (3, 32), (4, 22), (4, 38), (4, 47), (5, 30), (5, 38), (6, 37), (6, 47), (7, 12), (7, 19), (7, 48), (7, 52), (8, 30), (8, 41), (8, 51), (9, 16), (9, 21), (9, 29), (10, 11), (10, 31), (10, 44), (10, 54), (11, 14), (11, 27), (11, 35), (12, 20), (12, 34), (12, 42), (13, 18), (13, 33), (13, 49), (13, 56), (14, 44), (14, 46), (15, 30), (16, 23), (16, 27), (16, 35), (16, 36), (16, 43), (16, 50), (17, 18), (17, 48), (17, 49), (17, 52), (18, 37), (18, 57), (19, 22), (19, 42), (19, 47), (20, 30), (20, 41), (21, 33), (21, 38), (21, 56), (22, 26), (22, 31), (22, 36), (22, 44), (23, 28), (23, 54), (24, 36), (24, 44), (24, 46), (24, 50), (25, 30), (25, 51), (26, 33), (26, 40), (26, 42), (27, 54), (28, 45), (28, 46), (28, 50), (29, 31), (29, 43), (29, 55), (30, 34), (30, 39), (30, 53), (31, 45), (32, 37), (32, 51), (32, 57), (33, 57), (34, 52), (37, 48), (39, 49), (39, 52), (40, 41), (40, 51), (40, 57), (41, 42), (45, 54), (45, 55), (46, 55), (47, 48), (49, 53), (53, 56)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 20) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 30), (0, 38), (0, 56), (1, 4), (1, 5), (1, 6), (1, 15), (2, 14), (2, 35), (2, 43), (2, 55), (3, 6), (3, 15), (3, 25), (3, 32), (4, 22), (4, 38), (4, 47), (5, 30), (5, 38), (6, 37), (6, 47), (7, 12), (7, 19), (7, 48), (7, 52), (8, 30), (8, 41), (8, 51), (9, 16), (9, 21), (9, 29), (10, 11), (10, 31), (10, 44), (10, 54), (11, 14), (11, 27), (11, 35), (12, 20), (12, 34), (12, 42), (13, 18), (13, 33), (13, 49), (13, 56), (14, 44), (14, 46), (15, 30), (16, 23), (16, 27), (16, 35), (16, 36), (16, 43), (16, 50), (17, 18), (17, 48), (17, 49), (17, 52), (18, 37), (18, 57), (19, 22), (19, 42), (19, 47), (20, 30), (20, 41), (21, 33), (21, 38), (21, 56), (22, 26), (22, 31), (22, 36), (22, 44), (23, 28), (23, 54), (24, 36), (24, 44), (24, 46), (24, 50), (25, 30), (25, 51), (26, 33), (26, 40), (26, 42), (27, 54), (28, 45), (28, 46), (28, 50), (29, 31), (29, 43), (29, 55), (30, 34), (30, 39), (30, 53), (31, 45), (32, 37), (32, 51), (32, 57), (33, 57), (34, 52), (37, 48), (39, 49), (39, 52), (40, 41), (40, 51), (40, 57), (41, 42), (45, 54), (45, 55), (46, 55), (47, 48), (49, 53), (53, 56)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 20) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 20 = 0 := perm_left (col0 20) (col0 30)
  have cv0 : c 30 = 1 := perm_right (col0 20) (col0 30) h_uv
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
  have ⟨e15, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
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
  have ⟨e35, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e65, h⟩ := peel h
  have ⟨e66, h⟩ := peel h
  have ⟨e67, h⟩ := peel h
  have ⟨e68, h⟩ := peel h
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
  have ⟨e109, h⟩ := peel h
  have ⟨e110, h⟩ := peel h
  have ⟨e111, h⟩ := peel h
  have e112 := (peel h).1
  have k0 : c 20 ≠ 0 → False := fun h => h cu0
  have k1 : c 30 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k15 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k16 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k17 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k23 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k24 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k25 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k26 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k34 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k37 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k43 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k44 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k46 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k47 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k50 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k52 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k54 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k55 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k56 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k57 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k59 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k60 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k63 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k65 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k66 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k67 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k68 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k70 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k72 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k73 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k74 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k75 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k77 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k78 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k79 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k80 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k81 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k82 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k83 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k84 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k85 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k86 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k87 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k88 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k90 : c 55 = 0 → c 55 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k92 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k93 : c 56 = 1 → c 56 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k94 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k95 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k96 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k97 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k98 : c 7 = 1 → c 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k99 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k100 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k101 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k102 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k103 : c 18 = 0 → c 57 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k104 : c 18 = 1 → c 57 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k105 : c 18 = 2 → c 57 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k106 : c 16 = 0 → c 23 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k107 : c 16 = 1 → c 23 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k108 : c 16 = 2 → c 23 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k109 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k110 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k111 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k112 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k113 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k114 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k115 : c 40 = 0 → c 51 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k116 : c 40 = 1 → c 51 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k117 : c 40 = 2 → c 51 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k118 : c 28 = 0 → c 50 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k119 : c 28 = 1 → c 50 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k120 : c 28 = 2 → c 50 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k121 : c 45 = 0 → c 55 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k122 : c 45 = 1 → c 55 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k123 : c 45 = 2 → c 55 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k124 : c 11 = 0 → c 27 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k125 : c 11 = 1 → c 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k126 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k127 : c 29 = 0 → c 43 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k128 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k129 : c 29 = 2 → c 43 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k130 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k131 : c 3 = 1 → c 6 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k132 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k133 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k134 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k135 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k136 : c 7 = 0 → c 52 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k137 : c 7 = 1 → c 52 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k138 : c 7 = 2 → c 52 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k139 : c 7 = 0 → c 48 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k140 : c 7 = 1 → c 48 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k141 : c 7 = 2 → c 48 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k142 : c 8 = 0 → c 51 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 19 = 0 → c 47 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k144 : c 19 = 1 → c 47 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k145 : c 19 = 2 → c 47 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k146 : c 3 = 0 → c 32 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k147 : c 3 = 1 → c 32 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k148 : c 3 = 2 → c 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k149 : c 40 = 1 → c 41 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k150 : c 40 = 2 → c 41 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k151 : c 23 = 0 → c 28 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k152 : c 23 = 1 → c 28 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k153 : c 23 = 2 → c 28 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k154 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k155 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k156 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k157 : c 1 = 0 → c 5 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k158 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k159 : c 39 = 0 → c 49 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k160 : c 39 = 2 → c 49 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k161 : c 16 = 0 → c 50 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k162 : c 16 = 1 → c 50 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k163 : c 16 = 2 → c 50 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k164 : c 39 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k165 : c 39 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k166 : c 32 = 1 → c 51 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k167 : c 32 = 2 → c 51 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k168 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k169 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k170 : c 24 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k171 : c 24 = 1 → c 46 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k172 : c 24 = 2 → c 46 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k173 : c 0 = 0 → c 56 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k174 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k175 : c 1 = 0 → c 4 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k176 : c 1 = 1 → c 4 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k177 : c 1 = 2 → c 4 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k178 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k179 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k180 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k181 : c 21 = 0 → c 38 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k182 : c 21 = 1 → c 38 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k183 : c 21 = 2 → c 38 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k184 : c 10 = 0 → c 11 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k185 : c 10 = 1 → c 11 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k186 : c 10 = 2 → c 11 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k187 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k190 : c 24 = 0 → c 50 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k191 : c 24 = 1 → c 50 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k192 : c 24 = 2 → c 50 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k193 : c 6 = 0 → c 47 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k194 : c 6 = 1 → c 47 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k195 : c 6 = 2 → c 47 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k196 : c 3 = 0 → c 25 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k197 : c 3 = 2 → c 25 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k198 : c 26 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k199 : c 26 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k200 : c 26 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k201 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k202 : c 4 = 0 → c 47 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k203 : c 4 = 1 → c 47 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k204 : c 4 = 2 → c 47 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k205 : c 24 = 0 → c 36 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k206 : c 24 = 1 → c 36 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k207 : c 24 = 2 → c 36 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k208 : c 17 = 0 → c 49 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k209 : c 17 = 1 → c 49 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k210 : c 17 = 2 → c 49 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k211 : c 15 = 1 → c 30 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k213 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k214 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k215 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k217 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k218 : c 33 = 0 → c 57 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k219 : c 33 = 1 → c 57 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k220 : c 33 = 2 → c 57 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k221 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k222 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k223 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k224 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k225 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k226 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k227 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k228 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k229 : c 10 = 0 → c 54 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k230 : c 10 = 1 → c 54 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k231 : c 10 = 2 → c 54 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k232 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k233 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k234 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k236 : c 13 = 1 → c 18 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k237 : c 13 = 2 → c 18 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k238 : c 0 = 1 → c 30 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k239 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k240 : c 22 = 1 → c 36 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k241 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k242 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k243 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k244 : c 46 = 0 → c 55 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k245 : c 46 = 1 → c 55 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k246 : c 46 = 2 → c 55 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k247 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k248 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k249 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k250 : c 13 = 0 → c 56 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k251 : c 13 = 1 → c 56 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k252 : c 13 = 2 → c 56 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k253 : c 10 = 0 → c 44 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k254 : c 10 = 1 → c 44 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k255 : c 10 = 2 → c 44 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k256 : c 37 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k257 : c 37 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k258 : c 37 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k259 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k260 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k261 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k262 : c 6 = 0 → c 37 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k263 : c 6 = 1 → c 37 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k264 : c 6 = 2 → c 37 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k265 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k266 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k267 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k268 : c 14 = 0 → c 46 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k269 : c 14 = 1 → c 46 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k270 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k271 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k272 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k273 : c 2 = 0 → c 35 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k274 : c 2 = 1 → c 35 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k275 : c 2 = 2 → c 35 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k276 : c 13 = 0 → c 49 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k277 : c 13 = 1 → c 49 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k278 : c 13 = 2 → c 49 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k279 : c 53 = 0 → c 56 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k280 : c 53 = 2 → c 56 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k281 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k282 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k283 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 8 = 2 → c 41 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k285 : c 21 = 0 → c 56 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k286 : c 21 = 1 → c 56 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k287 : c 21 = 2 → c 56 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k288 : c 25 = 0 → c 51 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k289 : c 25 = 2 → c 51 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k290 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k291 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k292 : c 32 = 0 → c 57 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k293 : c 32 = 1 → c 57 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k294 : c 32 = 2 → c 57 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k295 : c 34 = 0 → c 52 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k296 : c 0 = 0 → c 38 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k297 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k298 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k299 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k300 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k301 : c 29 = 0 → c 55 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k302 : c 29 = 1 → c 55 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k303 : c 29 = 2 → c 55 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k304 : c 17 = 1 → c 52 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k305 : c 17 = 2 → c 52 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k306 : c 11 = 0 → c 35 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k307 : c 11 = 1 → c 35 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k308 : c 11 = 2 → c 35 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k309 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k310 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k311 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k312 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k313 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k314 : c 4 = 1 → c 38 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k315 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k316 : c 16 = 0 → c 27 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k317 : c 16 = 1 → c 27 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k318 : c 16 = 2 → c 27 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k319 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k320 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k321 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k322 : c 49 = 0 → c 53 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k323 : c 49 = 2 → c 53 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k324 : c 32 = 0 → c 37 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k325 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k326 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k327 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k328 : c 28 = 0 → c 45 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k329 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k330 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k331 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k332 : c 10 = 0 → c 31 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k333 : c 10 = 1 → c 31 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k334 : c 10 = 2 → c 31 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k335 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k336 : c 21 = 0 → c 33 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k337 : c 21 = 1 → c 33 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k338 : c 21 = 2 → c 33 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k339 : c 45 = 0 → c 54 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k340 : c 45 = 1 → c 54 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k341 : c 45 = 2 → c 54 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k342 : c 40 = 0 → c 57 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k343 : c 40 = 1 → c 57 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k344 : c 40 = 2 → c 57 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k345 : c 27 = 0 → c 54 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k346 : c 27 = 1 → c 54 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k347 : c 27 = 2 → c 54 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k348 : c 16 = 0 → c 43 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k349 : c 16 = 1 → c 43 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k350 : c 16 = 2 → c 43 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k351 : c 2 = 0 → c 55 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k352 : c 2 = 1 → c 55 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k353 : c 2 = 2 → c 55 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k354 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k355 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k356 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k357 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k358 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k359 : c 24 = 1 → c 44 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k360 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k361 : c 23 = 0 → c 54 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k362 : c 23 = 1 → c 54 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k363 : c 23 = 2 → c 54 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k364 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k365 : c 9 = 1 → c 29 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k366 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k367 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k368 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k369 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k370 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k371 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k372 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k373 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k374 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k375 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k376 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k377 : c 9 = 1 → c 21 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k378 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k379 : c 47 = 0 → c 48 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k380 : c 47 = 1 → c 48 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k381 : c 47 = 2 → c 48 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k382 : c 28 = 0 → c 46 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k383 : c 28 = 1 → c 46 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k384 : c 28 = 2 → c 46 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k385:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k168 p0 a0
  have k386:c 41 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k169 p0 a0
  have k387:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k201 a0 p0
  have k388:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k211 a0 p0
  have k389:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k238 a0 p0
  have k390:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k247 a0 p0
  have k391:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k312 p0 a0
  have k392:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k327 p0 a0
  have k393:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k331 a0 p0
  have k394:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k354 a0 p0
  have k395:c 14 = 0 → c 11 ≠ 1 → c 35 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a3)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k265 hu a0
   let p4:=nn (fun hu=>k22 p3 a1 hu)
   let p5:=fun hu=>k308 p4 hu
   k56 a2 p2 p5
  have k396:c 46 = 1 → c 50 = 2 → c 54 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 hu a0
   let p1:=fun hu=>k120 hu a1
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k363 hu a2
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=fun hu=>k163 hu a1
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=fun hu=>k316 p8 hu
   let p10:=fun hu=>k347 hu a2
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=fun hu=>k373 p8 hu
   let p14:=fun hu=>k395 hu p12 p13 a3
   let p15:=fun hu=>k269 hu a0
   let p16:=nn (fun hu=>k25 p14 p15 hu)
   let p17:=fun hu=>k267 hu p16
   let p18:=nn (fun hu=>k22 hu p12 p17)
   let p19:=fun hu=>k184 hu p18
   let p20:=fun hu=>k171 hu a0
   let p21:=fun hu=>k192 hu a1
   let p22:=nn (fun hu=>k40 hu p20 p21)
   let p23:=fun hu=>k358 p22 hu
   let p24:=fun hu=>k189 p16 hu
   let p25:=nn (fun hu=>k71 p23 hu p24)
   let p26:=fun hu=>k254 hu p25
   let p27:=fun hu=>k231 hu a2
   k19 p19 p26 p27
  have k397:c 11 = 1 → c 44 ≠ 1 → c 14 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a3)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k266 a0 hu
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k71 p2 a1 p5
  have k398:c 50 = 2 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu a2
   let p1:=fun hu=>k396 hu a0 a1 p0
   let p2:=fun hu=>k246 hu a2
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k382 hu p3
   let p5:=fun hu=>k120 hu a0
   let p6:=nn (fun hu=>k46 p4 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k363 hu a1
   let p9:=nn (fun hu=>k39 hu p7 p8)
   let p10:=fun hu=>k106 hu p9
   let p11:=fun hu=>k163 hu a0
   let p12:=nn (fun hu=>k28 p10 hu p11)
   let p13:=fun hu=>k374 p12 hu
   let p14:=fun hu=>k317 p12 hu
   let p15:=fun hu=>k347 hu a1
   let p16:=nn (fun hu=>k45 hu p14 p15)
   let p17:=fun hu=>k124 hu p16
   let p18:=fun hu=>k170 hu p3
   let p19:=fun hu=>k192 hu a0
   let p20:=nn (fun hu=>k40 p18 hu p19)
   let p21:=fun hu=>k359 p20 hu
   let p22:=fun hu=>k268 hu p3
   let p23:=fun hu=>k231 hu a1
   let p24:=fun hu=>k397 hu p21 p22 p23
   let p25:=nn (fun hu=>k22 p17 p24 hu)
   let p26:=fun hu=>k308 p25 hu
   let p27:=nn (fun hu=>k56 hu p13 p26)
   let p28:=fun hu=>k273 hu p27
   let p29:=fun hu=>k267 p25 hu
   let p30:=nn (fun hu=>k25 p22 hu p29)
   let p31:=fun hu=>k213 hu p30
   k5 p28 p31 p0
  have k399:c 48 = 2 → c 4 ≠ 1 → c 37 ≠ 1 → c 3 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k59 hu a2 p0)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k324 hu p1
   let p4:=nn (fun hu=>k53 p3 hu a4)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k8 a3 p5 hu)
   let p7:=fun hu=>k132 p6 hu
   let p8:=nn (fun hu=>k11 p2 hu p7)
   let p9:=fun hu=>k194 p8 hu
   let p10:=fun hu=>k381 hu a0
   let p11:=nn (fun hu=>k79 hu p9 p10)
   let p12:=fun hu=>k202 hu p11
   let p13:=fun hu=>k388 hu
   let p14:=fun hu=>k291 p6 hu
   let p15:=nn (fun hu=>k27 hu p13 p14)
   let p16:=fun hu=>k221 hu p15
   let p17:=fun hu=>k356 hu p8
   let p18:=nn (fun hu=>k3 p16 p17 hu)
   let p19:=fun hu=>k177 p18 hu
   k9 p12 a1 p19
  have k400:c 3 = 2 → c 1 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k132 a0 hu
   let p5:=nn (fun hu=>k11 a2 hu p4)
   let p6:=fun hu=>k356 hu p5
   k3 p3 p6 a1
  have k401:c 22 = 1 → c 48 ≠ 0 → c 37 ≠ 1 → c 3 ≠ 0 → c 7 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k371 hu a0
   let p1:=fun hu=>k399 hu p0 a2 a3 a5
   let p2:=nn (fun hu=>k80 a1 hu p1)
   let p3:=fun hu=>k380 hu p2
   let p4:=fun hu=>k140 hu p2
   let p5:=nn (fun hu=>k14 hu p4 a4)
   let p6:=fun hu=>k100 p5 hu
   let p7:=fun hu=>k110 hu a0
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=fun hu=>k145 p8 hu
   let p10:=nn (fun hu=>k79 hu p3 p9)
   let p11:=fun hu=>k202 hu p10
   let p12:=nn (fun hu=>k9 p11 p0 hu)
   let p13:=fun hu=>k177 hu p12
   let p14:=fun hu=>k193 hu p10
   let p15:=fun hu=>k400 hu p13 p14
   let p16:=nn (fun hu=>k8 a3 hu p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=nn (fun hu=>k53 hu p17 a5)
   let p19:=fun hu=>k324 p18 hu
   let p20:=fun hu=>k131 p16 hu
   let p21:=nn (fun hu=>k11 p14 p20 hu)
   let p22:=fun hu=>k264 p21 hu
   k59 p19 a2 p22
  have k402:c 24 = 1 → c 16 ≠ 1 → c 43 ≠ 0 → c 44 ≠ 1 → c 3 ≠ 0 → c 52 = 2 → c 50 ≠ 2 → c 10 ≠ 2 → c 29 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=fun hu=>k191 a0 hu
   let p2:=nn (fun hu=>k83 hu p1 a6)
   let p3:=fun hu=>k161 hu p2
   let p4:=nn (fun hu=>k28 p3 a1 hu)
   let p5:=fun hu=>k234 p4 hu
   let p6:=nn (fun hu=>k58 hu p0 p5)
   let p7:=fun hu=>k239 hu p6
   let p8:=fun hu=>k350 p4 hu
   let p9:=nn (fun hu=>k69 a2 hu p8)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k49 hu p10 a8)
   let p12:=fun hu=>k364 hu p11
   let p13:=fun hu=>k156 hu p4
   let p14:=nn (fun hu=>k16 p12 hu p13)
   let p15:=fun hu=>k377 p14 hu
   let p16:=fun hu=>k287 hu a9
   let p17:=nn (fun hu=>k33 hu p15 p16)
   let p18:=fun hu=>k336 p17 hu
   let p19:=fun hu=>k220 hu a10
   let p20:=nn (fun hu=>k54 p18 hu p19)
   let p21:=fun hu=>k179 hu p20
   let p22:=fun hu=>k252 hu a9
   let p23:=nn (fun hu=>k24 hu p21 p22)
   let p24:=fun hu=>k235 p23 hu
   let p25:=fun hu=>k105 hu a10
   let p26:=nn (fun hu=>k31 p24 hu p25)
   let p27:=fun hu=>k113 hu p26
   let p28:=fun hu=>k305 hu a5
   let p29:=nn (fun hu=>k30 hu p27 p28)
   let p30:=fun hu=>k259 p29 hu
   let p31:=fun hu=>k227 p26 hu
   let p32:=fun hu=>k138 hu a5
   let p33:=fun hu=>k294 hu a10
   let p34:=fun hu=>k401 hu p30 p31 a4 p32 p33
   let p35:=nn (fun hu=>k36 p7 p34 hu)
   let p36:=fun hu=>k369 p35 hu
   let p37:=nn (fun hu=>k71 hu a3 p36)
   let p38:=fun hu=>k253 hu p37
   let p39:=fun hu=>k281 p11 hu
   let p40:=fun hu=>k217 p35 hu
   let p41:=nn (fun hu=>k51 p39 hu p40)
   let p42:=fun hu=>k333 hu p41
   k19 p38 p42 a7
  have k403:c 18 = 1 → c 22 = 2 → c 37 ≠ 1 → c 3 ≠ 0 → c 52 = 2 → c 13 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k305 hu a4
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k236 hu a0
   let p5:=nn (fun hu=>k24 hu p4 a5)
   let p6:=fun hu=>k178 p5 hu
   let p7:=fun hu=>k220 hu a6
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k134 hu p8
   let p10:=fun hu=>k97 a1 hu
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k198 p11 hu
   let p13:=fun hu=>k386 hu
   let p14:=fun hu=>k309 p11 hu
   let p15:=fun hu=>k344 hu a6
   let p16:=nn (fun hu=>k65 p14 hu p15)
   let p17:=fun hu=>k149 p16 hu
   let p18:=nn (fun hu=>k66 p13 p17 hu)
   let p19:=fun hu=>k272 p18 hu
   let p20:=nn (fun hu=>k67 p12 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k111 hu a1
   let p23:=nn (fun hu=>k32 hu p21 p22)
   let p24:=fun hu=>k100 hu p23
   let p25:=fun hu=>k138 hu a4
   let p26:=nn (fun hu=>k14 p24 hu p25)
   let p27:=fun hu=>k140 p26 hu
   let p28:=nn (fun hu=>k80 p3 p27 hu)
   let p29:=fun hu=>k294 hu a6
   let p30:=nn (fun hu=>k399 p28 hu a2 a3 p29)
   let p31:=fun hu=>k143 p23 hu
   let p32:=fun hu=>k381 hu p28
   let p33:=nn (fun hu=>k79 p31 hu p32)
   k203 p30 p33
  have k404:c 22 = 2 → c 37 ≠ 1 → c 3 ≠ 0 → c 52 = 2 → c 13 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k403 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k105 hu a5
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k305 hu a3
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k260 p5 hu
   let p7:=fun hu=>k226 p2 hu
   let p8:=nn (fun hu=>k59 p7 a1 hu)
   let p9:=fun hu=>k258 p8 hu
   let p10:=nn (fun hu=>k80 hu p6 p9)
   let p11:=fun hu=>k139 hu p10
   let p12:=fun hu=>k138 hu a3
   let p13:=nn (fun hu=>k14 p11 hu p12)
   let p14:=fun hu=>k101 p13 hu
   let p15:=fun hu=>k111 hu a0
   let p16:=nn (fun hu=>k32 hu p14 p15)
   let p17:=fun hu=>k223 p16 hu
   let p18:=fun hu=>k235 hu p2
   let p19:=nn (fun hu=>k24 p18 hu a4)
   let p20:=fun hu=>k179 p19 hu
   let p21:=fun hu=>k220 hu a5
   let p22:=nn (fun hu=>k54 hu p20 p21)
   let p23:=fun hu=>k133 hu p22
   let p24:=fun hu=>k97 a0 hu
   let p25:=nn (fun hu=>k43 p23 hu p24)
   let p26:=fun hu=>k199 p25 hu
   let p27:=fun hu=>k390 hu
   let p28:=fun hu=>k98 p13 hu
   let p29:=nn (fun hu=>k23 p27 p28 hu)
   let p30:=fun hu=>k243 p29 hu
   k67 p17 p26 p30
  have k405:c 37 ≠ 1 → c 22 ≠ 0 → c 36 ≠ 2 → c 16 ≠ 1 → c 43 ≠ 0 → c 3 ≠ 0 → c 52 = 2 → c 29 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k252 hu a8
   let p1:=fun hu=>k404 hu a0 a5 a6 p0 a9
   let p2:=nn (fun hu=>k36 a1 hu p1)
   let p3:=fun hu=>k138 hu a6
   let p4:=fun hu=>k294 hu a9
   let p5:=nn (fun hu=>k401 p2 hu a0 a5 p3 p4)
   let p6:=fun hu=>k259 hu p5
   let p7:=fun hu=>k305 hu a6
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k105 hu a9
   let p11:=nn (fun hu=>k31 hu p9 p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=nn (fun hu=>k24 p12 hu p0)
   let p14:=fun hu=>k179 p13 hu
   let p15:=fun hu=>k220 hu a9
   let p16:=nn (fun hu=>k54 hu p14 p15)
   let p17:=fun hu=>k336 hu p16
   let p18:=fun hu=>k240 p2 hu
   let p19:=nn (fun hu=>k58 hu p18 a2)
   let p20:=fun hu=>k232 hu p19
   let p21:=nn (fun hu=>k28 p20 a3 hu)
   let p22:=fun hu=>k350 p21 hu
   let p23:=nn (fun hu=>k69 a4 hu p22)
   let p24:=fun hu=>k128 hu p23
   let p25:=nn (fun hu=>k49 hu p24 a7)
   let p26:=fun hu=>k364 hu p25
   let p27:=fun hu=>k156 hu p21
   let p28:=nn (fun hu=>k16 p26 hu p27)
   let p29:=fun hu=>k377 p28 hu
   let p30:=fun hu=>k287 hu a8
   k33 p17 p29 p30
  have k406:c 16 = 2 → c 9 ≠ 1 → c 43 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k364 p1 hu
   let p3:=fun hu=>k350 a0 hu
   let p4:=nn (fun hu=>k69 a2 hu p3)
   let p5:=fun hu=>k128 hu p4
   k49 p2 p5 a3
  have k407:c 7 = 1 → c 42 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k223 p1 hu
   let p3:=fun hu=>k390 hu
   let p4:=fun hu=>k98 a0 hu
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k243 p5 hu
   k67 p2 a1 p6
  have k408:c 16 ≠ 1 → c 24 ≠ 0 → c 43 ≠ 0 → c 44 ≠ 1 → c 3 ≠ 0 → c 52 = 2 → c 50 ≠ 2 → c 10 ≠ 2 → c 29 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k174 hu a9
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k402 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p6:=nn (fun hu=>k40 a1 p5 hu)
   let p7:=fun hu=>k360 p6 hu
   let p8:=nn (fun hu=>k71 hu a3 p7)
   let p9:=fun hu=>k367 hu p8
   let p10:=fun hu=>k207 p6 hu
   let p11:=nn (fun hu=>k405 hu p9 p10 a0 a2 a4 a5 a8 a9 a10)
   let p12:=fun hu=>k227 hu p11
   let p13:=fun hu=>k105 hu a10
   let p14:=nn (fun hu=>k31 hu p12 p13)
   let p15:=fun hu=>k235 hu p14
   let p16:=fun hu=>k252 hu a9
   let p17:=nn (fun hu=>k24 p15 hu p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=fun hu=>k220 hu a10
   let p20:=nn (fun hu=>k54 hu p18 p19)
   let p21:=fun hu=>k336 hu p20
   let p22:=fun hu=>k287 hu a9
   let p23:=nn (fun hu=>k33 p21 hu p22)
   let p24:=fun hu=>k182 p23 hu
   let p25:=nn (fun hu=>k62 p4 p24 hu)
   let p26:=fun hu=>k249 hu p25
   let p27:=nn (fun hu=>k10 hu p0 p26)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k133 hu p20
   let p30:=fun hu=>k377 hu p23
   let p31:=fun hu=>k406 hu p30 a2 a8
   let p32:=nn (fun hu=>k28 hu a0 p31)
   let p33:=fun hu=>k232 p32 hu
   let p34:=nn (fun hu=>k58 p33 hu p10)
   let p35:=fun hu=>k240 hu p34
   let p36:=nn (fun hu=>k36 p9 p35 hu)
   let p37:=fun hu=>k97 p36 hu
   let p38:=nn (fun hu=>k43 p29 hu p37)
   let p39:=fun hu=>k199 p38 hu
   let p40:=fun hu=>k111 hu p36
   let p41:=fun hu=>k407 hu p39 p40
   let p42:=fun hu=>k138 hu a5
   let p43:=nn (fun hu=>k14 hu p41 p42)
   let p44:=fun hu=>k100 p43 hu
   let p45:=nn (fun hu=>k32 p44 hu p40)
   let p46:=fun hu=>k144 p45 hu
   let p47:=fun hu=>k139 p43 hu
   let p48:=fun hu=>k257 p11 hu
   let p49:=nn (fun hu=>k80 p47 p48 hu)
   let p50:=fun hu=>k381 hu p49
   let p51:=nn (fun hu=>k79 hu p46 p50)
   let p52:=fun hu=>k202 hu p51
   let p53:=fun hu=>k315 hu p25
   let p54:=nn (fun hu=>k9 p52 hu p53)
   let p55:=fun hu=>k176 hu p54
   let p56:=fun hu=>k193 hu p51
   let p57:=fun hu=>k263 hu p11
   let p58:=nn (fun hu=>k11 p56 p57 hu)
   let p59:=fun hu=>k357 hu p58
   k3 p28 p55 p59
  have k409:c 14 = 1 → c 3 ≠ 0 → c 52 = 2 → c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=fun hu=>k246 hu a4
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=fun hu=>k213 hu a0
   let p5:=fun hu=>k353 hu a4
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k298 p6 hu
   let p8:=fun hu=>k188 a0 hu
   let p9:=fun hu=>k398 hu a3 a4
   let p10:=fun hu=>k231 hu a3
   let p11:=fun hu=>k303 hu a4
   let p12:=nn (fun hu=>k408 hu p3 p7 p8 a1 a2 p9 p10 p11 a5 a6)
   let p13:=fun hu=>k317 p12 hu
   let p14:=fun hu=>k347 hu a3
   let p15:=nn (fun hu=>k45 hu p13 p14)
   let p16:=fun hu=>k124 hu p15
   let p17:=fun hu=>k266 hu a0
   let p18:=fun hu=>k273 p6 hu
   let p19:=fun hu=>k374 p12 hu
   let p20:=nn (fun hu=>k56 p18 p19 hu)
   let p21:=fun hu=>k308 hu p20
   k22 p16 p17 p21
  have k410:c 22 = 2 → c 3 ≠ 0 → c 52 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k174 hu a3
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k252 hu a3
   let p6:=nn (fun hu=>k404 a0 hu a1 a2 p5 a4)
   let p7:=fun hu=>k227 hu p6
   let p8:=fun hu=>k105 hu a4
   let p9:=nn (fun hu=>k31 hu p7 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=nn (fun hu=>k24 p10 hu p5)
   let p12:=fun hu=>k179 p11 hu
   let p13:=fun hu=>k220 hu a4
   let p14:=nn (fun hu=>k54 hu p12 p13)
   let p15:=fun hu=>k336 hu p14
   let p16:=fun hu=>k287 hu a3
   let p17:=nn (fun hu=>k33 p15 hu p16)
   let p18:=fun hu=>k182 p17 hu
   let p19:=nn (fun hu=>k62 p4 p18 hu)
   let p20:=fun hu=>k249 hu p19
   let p21:=nn (fun hu=>k10 hu p0 p20)
   let p22:=fun hu=>k157 hu p21
   let p23:=fun hu=>k133 hu p14
   let p24:=fun hu=>k97 a0 hu
   let p25:=nn (fun hu=>k43 p23 hu p24)
   let p26:=fun hu=>k199 p25 hu
   let p27:=fun hu=>k111 hu a0
   let p28:=fun hu=>k407 hu p26 p27
   let p29:=fun hu=>k138 hu a2
   let p30:=nn (fun hu=>k14 hu p28 p29)
   let p31:=fun hu=>k100 p30 hu
   let p32:=nn (fun hu=>k32 p31 hu p27)
   let p33:=fun hu=>k144 p32 hu
   let p34:=fun hu=>k139 p30 hu
   let p35:=fun hu=>k257 p6 hu
   let p36:=nn (fun hu=>k80 p34 p35 hu)
   let p37:=fun hu=>k381 hu p36
   let p38:=nn (fun hu=>k79 hu p33 p37)
   let p39:=fun hu=>k202 hu p38
   let p40:=fun hu=>k372 hu a0
   let p41:=nn (fun hu=>k9 p39 hu p40)
   let p42:=fun hu=>k176 hu p41
   let p43:=fun hu=>k193 hu p38
   let p44:=fun hu=>k263 hu p6
   let p45:=nn (fun hu=>k11 p43 p44 hu)
   let p46:=fun hu=>k357 hu p45
   k3 p22 p42 p46
  have k411:c 33 = 0 → c 4 ≠ 0 → c 48 ≠ 0 → c 47 ≠ 1 → c 17 ≠ 2 → c 56 = 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k252 hu a5
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k236 p2 hu
   let p4:=nn (fun hu=>k31 hu p3 a6)
   let p5:=fun hu=>k112 hu p4
   let p6:=nn (fun hu=>k30 p5 hu a4)
   let p7:=fun hu=>k260 p6 hu
   let p8:=nn (fun hu=>k80 a2 p7 hu)
   let p9:=fun hu=>k381 hu p8
   let p10:=nn (fun hu=>k79 hu a3 p9)
   let p11:=fun hu=>k193 hu p10
   let p12:=fun hu=>k226 p4 hu
   let p13:=fun hu=>k258 hu p8
   let p14:=nn (fun hu=>k59 p12 hu p13)
   let p15:=fun hu=>k263 hu p14
   let p16:=fun hu=>k387 hu
   let p17:=fun hu=>k389 hu
   let p18:=fun hu=>k174 hu a5
   let p19:=nn (fun hu=>k2 hu p17 p18)
   let p20:=fun hu=>k296 p19 hu
   let p21:=fun hu=>k336 hu a0
   let p22:=fun hu=>k287 hu a5
   let p23:=nn (fun hu=>k33 p21 hu p22)
   let p24:=fun hu=>k182 p23 hu
   let p25:=nn (fun hu=>k62 p20 p24 hu)
   let p26:=fun hu=>k249 hu p25
   let p27:=nn (fun hu=>k10 hu p16 p26)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k315 hu p25
   let p30:=nn (fun hu=>k9 a1 hu p29)
   let p31:=fun hu=>k176 hu p30
   let p32:=nn (fun hu=>k3 p28 p31 hu)
   let p33:=fun hu=>k357 p32 hu
   k11 p11 p15 p33
  have k412:c 16 = 1 → c 36 ≠ 0 → c 24 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k83 hu p0 a3)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k233 a0 hu
   let p4:=nn (fun hu=>k58 a1 p3 hu)
   let p5:=fun hu=>k207 hu p4
   k40 p2 a2 p5
  have k413:c 16 = 2 → c 9 ≠ 0 → c 43 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=nn (fun hu=>k69 hu a2 p0)
   let p2:=fun hu=>k127 hu p1
   let p3:=fun hu=>k156 hu a0
   let p4:=nn (fun hu=>k16 a1 hu p3)
   let p5:=fun hu=>k365 p4 hu
   k49 p2 p5 a3
  have k414:c 16 = 0 → c 14 = 0 → c 27 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 a0 hu
   let p1:=nn (fun hu=>k395 a1 hu p0 a3)
   let p2:=fun hu=>k316 a0 hu
   let p3:=nn (fun hu=>k45 p2 hu a2)
   k125 p1 p3
  have k415:c 22 = 0 → c 33 = 0 → c 19 ≠ 2 → c 52 = 2 → c 56 = 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a2)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k138 hu a3
   let p4:=nn (fun hu=>k14 hu p2 p3)
   let p5:=fun hu=>k370 hu a0
   let p6:=fun hu=>k144 p1 hu
   let p7:=fun hu=>k305 hu a3
   let p8:=nn (fun hu=>k411 a1 p5 hu p6 p7 a4 a5)
   k139 p4 p8
  have k416:c 16 = 2 → c 19 ≠ 2 → c 24 ≠ 1 → c 43 ≠ 1 → c 44 ≠ 0 → c 22 ≠ 2 → c 52 = 2 → c 29 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k413 a0 hu a3 a7)
   let p1:=fun hu=>k376 p0 hu
   let p2:=fun hu=>k287 hu a8
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k337 p3 hu
   let p5:=fun hu=>k220 hu a9
   let p6:=nn (fun hu=>k54 hu p4 p5)
   let p7:=fun hu=>k105 hu a9
   let p8:=fun hu=>k415 hu p6 a1 a6 a8 p7
   let p9:=nn (fun hu=>k36 p8 hu a5)
   let p10:=fun hu=>k240 p9 hu
   let p11:=fun hu=>k234 a0 hu
   let p12:=nn (fun hu=>k58 hu p10 p11)
   let p13:=fun hu=>k205 hu p12
   let p14:=fun hu=>k368 p9 hu
   let p15:=nn (fun hu=>k71 a4 p14 hu)
   let p16:=fun hu=>k360 hu p15
   k40 p13 a2 p16
  have k417:c 36 = 0 → c 24 ≠ 1 → c 44 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k239 hu a0
   let p1:=nn (fun hu=>k36 p0 hu a3)
   let p2:=fun hu=>k368 p1 hu
   let p3:=fun hu=>k205 hu a0
   let p4:=nn (fun hu=>k40 p3 a1 hu)
   let p5:=fun hu=>k360 p4 hu
   k71 a2 p2 p5
  have k418:c 14 = 0 → c 22 ≠ 2 → c 52 = 2 → c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k246 hu a4
   let p2:=nn (fun hu=>k76 p0 hu p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k187 a0 hu
   let p5:=fun hu=>k417 hu p3 p4 a1
   let p6:=fun hu=>k347 hu a3
   let p7:=fun hu=>k353 hu a4
   let p8:=fun hu=>k414 hu a0 p6 p7
   let p9:=fun hu=>k398 hu a3 a4
   let p10:=fun hu=>k412 hu p5 p3 p9
   let p11:=nn (fun hu=>k28 p8 p10 hu)
   let p12:=fun hu=>k234 p11 hu
   let p13:=nn (fun hu=>k58 p5 hu p12)
   let p14:=fun hu=>k240 hu p13
   let p15:=nn (fun hu=>k36 hu p14 a1)
   let p16:=fun hu=>k370 hu p15
   let p17:=fun hu=>k389 hu
   let p18:=fun hu=>k174 hu a5
   let p19:=nn (fun hu=>k2 hu p17 p18)
   let p20:=fun hu=>k296 p19 hu
   let p21:=fun hu=>k212 hu a0
   let p22:=nn (fun hu=>k5 p21 hu p7)
   let p23:=fun hu=>k299 p22 hu
   let p24:=fun hu=>k303 hu a4
   let p25:=nn (fun hu=>k413 p11 hu p23 p24)
   let p26:=fun hu=>k376 p25 hu
   let p27:=fun hu=>k287 hu a5
   let p28:=nn (fun hu=>k33 p26 hu p27)
   let p29:=fun hu=>k182 p28 hu
   let p30:=nn (fun hu=>k62 p20 p29 hu)
   let p31:=fun hu=>k315 hu p30
   let p32:=nn (fun hu=>k9 p16 hu p31)
   let p33:=fun hu=>k203 p32 hu
   let p34:=nn (fun hu=>k416 p11 hu p3 p23 p4 a1 a2 p24 a5 a6)
   let p35:=fun hu=>k145 p34 hu
   let p36:=nn (fun hu=>k79 hu p33 p35)
   let p37:=fun hu=>k337 p28 hu
   let p38:=fun hu=>k220 hu a6
   let p39:=nn (fun hu=>k54 hu p37 p38)
   let p40:=fun hu=>k305 hu a2
   let p41:=fun hu=>k105 hu a6
   let p42:=nn (fun hu=>k411 p39 p16 hu p33 p40 a5 p41)
   k379 p36 p42
  have k419:c 22 = 0 → c 3 ≠ 0 → c 52 = 2 → c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k370 hu a0
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k174 hu a5
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k367 a0 hu
   let p6:=fun hu=>k37 a0 hu
   let p7:=fun hu=>k418 hu p6 a2 a3 a4 a5 a6
   let p8:=fun hu=>k409 hu a1 a2 a3 a4 a5 a6
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k189 p9 hu
   let p11:=nn (fun hu=>k71 p5 hu p10)
   let p12:=fun hu=>k254 hu p11
   let p13:=fun hu=>k231 hu a3
   let p14:=nn (fun hu=>k19 hu p12 p13)
   let p15:=fun hu=>k184 p14 hu
   let p16:=fun hu=>k267 hu p9
   let p17:=nn (fun hu=>k22 p15 hu p16)
   let p18:=fun hu=>k125 p17 hu
   let p19:=fun hu=>k347 hu a3
   let p20:=nn (fun hu=>k45 hu p18 p19)
   let p21:=fun hu=>k316 hu p20
   let p22:=fun hu=>k239 a0 hu
   let p23:=fun hu=>k359 hu p11
   let p24:=fun hu=>k398 hu a3 a4
   let p25:=fun hu=>k412 hu p22 p23 p24
   let p26:=nn (fun hu=>k28 p21 p25 hu)
   let p27:=fun hu=>k307 p17 hu
   let p28:=fun hu=>k375 p26 hu
   let p29:=nn (fun hu=>k56 hu p27 p28)
   let p30:=fun hu=>k273 hu p29
   let p31:=fun hu=>k353 hu a4
   let p32:=nn (fun hu=>k5 p30 hu p31)
   let p33:=fun hu=>k299 p32 hu
   let p34:=fun hu=>k303 hu a4
   let p35:=nn (fun hu=>k413 p26 hu p33 p34)
   let p36:=fun hu=>k376 p35 hu
   let p37:=fun hu=>k287 hu a5
   let p38:=nn (fun hu=>k33 p36 hu p37)
   let p39:=fun hu=>k182 p38 hu
   let p40:=nn (fun hu=>k62 p4 p39 hu)
   let p41:=fun hu=>k315 hu p40
   let p42:=nn (fun hu=>k9 p0 hu p41)
   let p43:=fun hu=>k203 p42 hu
   let p44:=nn (fun hu=>k416 p26 hu p23 p33 p5 p6 a2 p34 a5 a6)
   let p45:=fun hu=>k145 p44 hu
   let p46:=nn (fun hu=>k79 hu p43 p45)
   let p47:=fun hu=>k337 p38 hu
   let p48:=fun hu=>k220 hu a6
   let p49:=nn (fun hu=>k54 hu p47 p48)
   let p50:=fun hu=>k305 hu a2
   let p51:=fun hu=>k105 hu a6
   let p52:=nn (fun hu=>k411 p49 p0 hu p43 p50 a5 p51)
   k379 p46 p52
  have k420:c 3 ≠ 0 → c 52 = 2 → c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k419 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k410 hu a0 a1 a4 a5
   let p2:=nn (fun hu=>k36 p0 hu p1)
   let p3:=fun hu=>k368 p2 hu
   let p4:=fun hu=>k418 hu p1 a1 a2 a3 a4 a5
   let p5:=fun hu=>k231 hu a2
   let p6:=fun hu=>k397 hu p3 p4 p5
   let p7:=fun hu=>k409 hu a0 a1 a2 a3 a4 a5
   let p8:=nn (fun hu=>k25 p4 p7 hu)
   let p9:=fun hu=>k267 hu p8
   let p10:=nn (fun hu=>k22 hu p6 p9)
   let p11:=fun hu=>k306 p10 hu
   let p12:=fun hu=>k124 p10 hu
   let p13:=fun hu=>k347 hu a2
   let p14:=nn (fun hu=>k45 p12 hu p13)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k189 p8 hu
   let p17:=nn (fun hu=>k71 hu p3 p16)
   let p18:=fun hu=>k358 hu p17
   let p19:=fun hu=>k398 hu a2 a3
   let p20:=fun hu=>k303 hu a3
   let p21:=nn (fun hu=>k408 p15 p18 hu p3 a0 a1 p19 p5 p20 a4 a5)
   let p22:=fun hu=>k298 hu p21
   let p23:=fun hu=>k353 hu a3
   let p24:=nn (fun hu=>k5 p22 hu p23)
   let p25:=fun hu=>k274 p24 hu
   let p26:=fun hu=>k348 hu p21
   let p27:=nn (fun hu=>k28 p26 p15 hu)
   let p28:=fun hu=>k375 p27 hu
   k56 p11 p25 p28
  have k421:c 51 = 0 → c 40 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k115 hu a0
   let p2:=nn (fun hu=>k65 p1 hu a1)
   let p3:=fun hu=>k149 p2 hu
   let p4:=fun hu=>k142 hu a0
   let p5:=fun hu=>k393 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k284 p6 hu
   k66 p0 p3 p7
  have k422:c 2 = 1 → c 35 ≠ 2 → c 11 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k56 hu p0 a1)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k213 a0 hu
   let p4:=nn (fun hu=>k25 a3 p3 hu)
   let p5:=fun hu=>k267 hu p4
   k22 p2 a2 p5
  have k423:c 7 = 1 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k295 hu p1
   let p3:=fun hu=>k392 hu
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k98 a0 hu
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k335 p6 hu
   k55 p2 p3 p7
  have k424:c 22 = 1 → c 52 ≠ 2 → c 3 ≠ 0 → c 41 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k423 hu a1
   let p1:=fun hu=>k271 a3 hu
   let p2:=fun hu=>k149 hu a3
   let p3:=fun hu=>k344 hu a4
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k96 a0 hu
   let p7:=nn (fun hu=>k43 p5 p6 hu)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k67 hu p1 p8)
   let p10:=fun hu=>k223 hu p9
   let p11:=fun hu=>k110 hu a0
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k102 hu p12
   let p14:=nn (fun hu=>k14 hu p0 p13)
   let p15:=fun hu=>k139 p14 hu
   let p16:=fun hu=>k294 hu a4
   let p17:=nn (fun hu=>k401 a0 p15 hu a2 p13 p16)
   let p18:=fun hu=>k227 hu p17
   let p19:=fun hu=>k105 hu a4
   let p20:=nn (fun hu=>k31 hu p18 p19)
   let p21:=fun hu=>k112 hu p20
   let p22:=fun hu=>k136 p14 hu
   let p23:=nn (fun hu=>k85 p22 hu a1)
   let p24:=fun hu=>k304 hu p23
   let p25:=fun hu=>k257 p17 hu
   let p26:=nn (fun hu=>k80 p15 p25 hu)
   let p27:=fun hu=>k261 hu p26
   k30 p21 p24 p27
  have k425:c 13 = 1 → c 52 ≠ 2 → c 49 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k277 a0 hu
   let p2:=nn (fun hu=>k82 a2 p1 hu)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k64 hu p0 p3)
   let p5:=fun hu=>k164 p4 hu
   let p6:=fun hu=>k236 a0 hu
   let p7:=nn (fun hu=>k31 hu p6 a3)
   let p8:=fun hu=>k112 hu p7
   let p9:=fun hu=>k210 hu p2
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=fun hu=>k304 p10 hu
   k85 p5 p11 a1
  have k426:c 44 = 2 → c 14 ≠ 0 → c 24 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu a0
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k25 a1 hu p3)
   let p5:=fun hu=>k269 p4 hu
   k76 p2 p5 a3
  have k427:c 16 = 2 → c 44 ≠ 0 → c 36 ≠ 0 → c 9 ≠ 0 → c 10 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k303 hu a5
   let p1:=nn (fun hu=>k413 a0 a3 hu p0)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k353 hu a5
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k212 p4 hu
   let p6:=fun hu=>k234 a0 hu
   let p7:=nn (fun hu=>k58 a2 hu p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k246 hu a5
   let p10:=fun hu=>k426 hu p5 p8 p9
   let p11:=nn (fun hu=>k71 a1 hu p10)
   let p12:=fun hu=>k254 hu p11
   let p13:=nn (fun hu=>k19 hu p12 a4)
   let p14:=fun hu=>k184 p13 hu
   let p15:=fun hu=>k273 p4 hu
   let p16:=fun hu=>k375 a0 hu
   let p17:=nn (fun hu=>k56 p15 hu p16)
   let p18:=fun hu=>k307 hu p17
   let p19:=fun hu=>k188 hu p11
   let p20:=nn (fun hu=>k25 p5 p19 hu)
   let p21:=fun hu=>k267 hu p20
   k22 p14 p18 p21
  have k428:c 44 = 1 → c 16 ≠ 2 → c 36 ≠ 0 → c 50 ≠ 2 → c 27 ≠ 2 → c 10 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a5)
   let p2:=fun hu=>k184 p1 hu
   let p3:=fun hu=>k359 hu a0
   let p4:=fun hu=>k412 hu a2 p3 a3
   let p5:=nn (fun hu=>k28 hu p4 a1)
   let p6:=fun hu=>k316 p5 hu
   let p7:=nn (fun hu=>k45 p6 hu a4)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k414 p5 hu a4 a6
   let p10:=fun hu=>k188 hu a0
   let p11:=nn (fun hu=>k25 p9 p10 hu)
   let p12:=fun hu=>k267 hu p11
   k22 p2 p8 p12
  have k429:c 14 ≠ 0 → c 44 = 2 → c 44 ≠ 1 → c 16 ≠ 2 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu a5
   let p1:=nn (fun hu=>k426 a1 a0 hu p0)
   let p2:=fun hu=>k191 p1 hu
   let p3:=fun hu=>k398 hu a4 a5
   let p4:=nn (fun hu=>k83 hu p2 p3)
   let p5:=fun hu=>k161 hu p4
   let p6:=nn (fun hu=>k28 p5 hu a3)
   let p7:=fun hu=>k317 p6 hu
   let p8:=fun hu=>k347 hu a4
   let p9:=nn (fun hu=>k45 hu p7 p8)
   let p10:=fun hu=>k124 hu p9
   let p11:=fun hu=>k231 hu a4
   let p12:=fun hu=>k397 hu a2 a0 p11
   let p13:=fun hu=>k189 hu a1
   let p14:=nn (fun hu=>k25 a0 hu p13)
   let p15:=fun hu=>k213 hu p14
   let p16:=fun hu=>k353 hu a5
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k273 p17 hu
   let p19:=fun hu=>k374 p6 hu
   let p20:=nn (fun hu=>k56 p18 p19 hu)
   let p21:=fun hu=>k308 hu p20
   k22 p10 p12 p21
  have k430:c 3 ≠ 0 → c 41 = 1 → c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k420 a0 hu a2 a3 a4 a5
   let p1:=fun hu=>k424 hu p0 a0 a1 a5
   let p2:=fun hu=>k149 hu a1
   let p3:=fun hu=>k344 hu a5
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k385 hu
   let p7:=fun hu=>k280 hu a4
   let p8:=nn (fun hu=>k86 hu p6 p7)
   let p9:=fun hu=>k322 hu p8
   let p10:=fun hu=>k105 hu a5
   let p11:=fun hu=>k425 hu p0 p9 p10
   let p12:=fun hu=>k252 hu a4
   let p13:=nn (fun hu=>k24 hu p11 p12)
   let p14:=fun hu=>k178 p13 hu
   let p15:=fun hu=>k220 hu a5
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k134 hu p16
   let p18:=nn (fun hu=>k43 p5 p17 hu)
   let p19:=fun hu=>k97 hu p18
   let p20:=nn (fun hu=>k36 hu p1 p19)
   let p21:=fun hu=>k367 p20 hu
   let p22:=fun hu=>k239 p20 hu
   let p23:=fun hu=>k337 hu p16
   let p24:=fun hu=>k287 hu a4
   let p25:=nn (fun hu=>k33 hu p23 p24)
   let p26:=fun hu=>k376 hu p25
   let p27:=fun hu=>k231 hu a2
   let p28:=fun hu=>k427 hu p21 p22 p26 p27 a3
   let p29:=fun hu=>k398 hu a2 a3
   let p30:=fun hu=>k347 hu a2
   let p31:=fun hu=>k353 hu a3
   let p32:=fun hu=>k428 hu p28 p22 p29 p30 p27 p31
   let p33:=nn (fun hu=>k71 p21 p32 hu)
   let p34:=nn (fun hu=>k429 hu p33 p32 p28 a2 a3)
   let p35:=fun hu=>k414 hu p34 p30 p31
   let p36:=nn (fun hu=>k28 p35 hu p28)
   let p37:=fun hu=>k268 p34 hu
   let p38:=fun hu=>k246 hu a3
   let p39:=nn (fun hu=>k76 p37 hu p38)
   let p40:=fun hu=>k171 hu p39
   k412 p36 p22 p40 p29
  have k431:c 3 = 0 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k344 hu a1
   let p1:=fun hu=>k421 hu p0
   let p2:=fun hu=>k146 a0 hu
   let p3:=fun hu=>k294 hu a1
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k166 p4 hu
   let p6:=fun hu=>k196 a0 hu
   let p7:=fun hu=>k394 hu
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k289 p8 hu
   k84 p1 p5 p9
  have k432:c 14 = 0 → c 22 ≠ 2 → c 44 ≠ 0 → c 9 ≠ 0 → c 50 ≠ 2 → c 27 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k353 hu a6
   let p1:=fun hu=>k414 hu a0 a5 p0
   let p2:=fun hu=>k212 hu a0
   let p3:=nn (fun hu=>k5 p2 hu p0)
   let p4:=fun hu=>k299 p3 hu
   let p5:=fun hu=>k303 hu a6
   let p6:=fun hu=>k413 hu a3 p4 p5
   let p7:=nn (fun hu=>k28 p1 hu p6)
   let p8:=fun hu=>k268 a0 hu
   let p9:=fun hu=>k246 hu a6
   let p10:=nn (fun hu=>k76 p8 hu p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k417 hu p11 a2 a1
   k412 p7 p12 p11 a4
  have k433:c 7 = 2 → c 19 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k32 hu a1 p0)
   let p2:=fun hu=>k223 p1 hu
   let p3:=fun hu=>k390 hu
   let p4:=fun hu=>k99 a0 hu
   let p5:=nn (fun hu=>k23 p3 hu p4)
   let p6:=fun hu=>k242 p5 hu
   k67 p2 p6 a2
  have k434:c 22 = 1 → c 37 ≠ 1 → c 42 ≠ 2 → c 7 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k110 hu a0
   let p1:=fun hu=>k433 hu p0 a2
   let p2:=nn (fun hu=>k14 hu a3 p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k431 hu a4
   let p5:=fun hu=>k294 hu a4
   k401 a0 p3 a1 p4 p1 p5
  have k435:c 22 ≠ 2 → c 44 ≠ 0 → c 22 ≠ 1 → c 9 ≠ 0 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k398 hu a4 a5
   let p1:=fun hu=>k347 hu a4
   let p2:=fun hu=>k432 hu a0 a1 a3 p0 p1 a5
   let p3:=nn (fun hu=>k36 hu a2 a0)
   let p4:=fun hu=>k239 p3 hu
   let p5:=fun hu=>k231 hu a4
   let p6:=fun hu=>k427 hu a1 p4 a3 p5 a5
   let p7:=fun hu=>k353 hu a5
   let p8:=fun hu=>k428 hu p6 p4 p0 p1 p5 p7
   let p9:=nn (fun hu=>k71 a1 p8 hu)
   k429 p2 p9 p8 p6 a4 a5
  have k436:c 22 = 2 → c 26 ≠ 1 → c 42 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k43 hu a1 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=nn (fun hu=>k67 p2 hu a2)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k433 hu p4 a2
   let p6:=nn (fun hu=>k14 hu a3 p5)
   let p7:=fun hu=>k111 hu a0
   let p8:=nn (fun hu=>k32 hu p4 p7)
   k100 p6 p8
  have k437:c 54 = 2 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu a3
   let p1:=fun hu=>k420 p0 hu a0 a1 a2 a3
   let p2:=fun hu=>k385 hu
   let p3:=fun hu=>k280 hu a2
   let p4:=nn (fun hu=>k86 hu p2 p3)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k105 hu a3
   let p7:=fun hu=>k425 hu p1 p5 p6
   let p8:=fun hu=>k252 hu a2
   let p9:=nn (fun hu=>k24 hu p7 p8)
   let p10:=fun hu=>k178 p9 hu
   let p11:=fun hu=>k220 hu a3
   let p12:=nn (fun hu=>k54 p10 hu p11)
   let p13:=fun hu=>k134 hu p12
   let p14:=fun hu=>k386 hu
   let p15:=fun hu=>k430 p0 hu a0 a1 a2 a3
   let p16:=nn (fun hu=>k66 p14 p15 hu)
   let p17:=fun hu=>k272 p16 hu
   let p18:=fun hu=>k423 hu p1
   let p19:=fun hu=>k436 hu p13 p17 p18
   let p20:=fun hu=>k235 p9 hu
   let p21:=nn (fun hu=>k31 p20 hu p6)
   let p22:=fun hu=>k227 p21 hu
   let p23:=fun hu=>k434 hu p22 p17 p18 a3
   let p24:=nn (fun hu=>k36 hu p23 p19)
   let p25:=fun hu=>k367 p24 hu
   let p26:=fun hu=>k337 hu p12
   let p27:=fun hu=>k287 hu a2
   let p28:=nn (fun hu=>k33 hu p26 p27)
   let p29:=fun hu=>k376 hu p28
   k435 p19 p25 p23 p29 a0 a1
  have k438:c 44 = 1 → c 27 ≠ 2 → c 50 ≠ 2 → c 16 ≠ 2 → c 22 = 0 → c 54 ≠ 2 → c 2 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k215 a4 hu
   let p1:=fun hu=>k239 a4 hu
   let p2:=nn (fun hu=>k428 a0 a3 p1 a2 a1 hu a6)
   let p3:=fun hu=>k334 p2 hu
   let p4:=nn (fun hu=>k51 p0 hu p3)
   let p5:=fun hu=>k320 p4 hu
   let p6:=nn (fun hu=>k74 hu p5 a7)
   let p7:=fun hu=>k359 hu a0
   let p8:=fun hu=>k412 hu p1 p7 a2
   let p9:=nn (fun hu=>k28 hu p8 a3)
   let p10:=fun hu=>k316 p9 hu
   let p11:=nn (fun hu=>k45 p10 hu a1)
   let p12:=fun hu=>k346 p11 hu
   let p13:=nn (fun hu=>k87 hu p12 a5)
   k339 p6 p13
  have k439:c 27 ≠ 2 → c 50 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 22 = 0 → c 54 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k367 a4 hu
   let p1:=fun hu=>k438 hu a0 a1 a2 a4 a5 a6 a8
   let p2:=nn (fun hu=>k71 p0 p1 hu)
   let p3:=nn (fun hu=>k426 p2 a3 hu a7)
   let p4:=fun hu=>k191 p3 hu
   let p5:=nn (fun hu=>k83 hu p4 a1)
   let p6:=fun hu=>k161 hu p5
   let p7:=nn (fun hu=>k28 p6 hu a2)
   let p8:=fun hu=>k317 p7 hu
   let p9:=nn (fun hu=>k45 hu p8 a0)
   let p10:=fun hu=>k124 hu p9
   let p11:=fun hu=>k255 hu p2
   let p12:=fun hu=>k397 hu p1 a3 p11
   let p13:=fun hu=>k189 hu p2
   let p14:=nn (fun hu=>k25 a3 hu p13)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k5 hu p15 a6)
   let p17:=fun hu=>k273 p16 hu
   let p18:=fun hu=>k374 p7 hu
   let p19:=nn (fun hu=>k56 p17 p18 hu)
   let p20:=fun hu=>k308 hu p19
   k22 p10 p12 p20
  have k440:c 44 = 2 → c 11 ≠ 2 → c 50 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 54 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k426 a0 a4 hu a6)
   let p1:=fun hu=>k191 p0 hu
   let p2:=nn (fun hu=>k83 hu p1 a2)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k73 hu a0
   let p5:=fun hu=>k255 hu a0
   let p6:=fun hu=>k397 hu p4 a4 p5
   let p7:=nn (fun hu=>k22 hu p6 a1)
   let p8:=fun hu=>k184 hu p7
   let p9:=nn (fun hu=>k19 p8 hu p5)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k87 hu p10 a5)
   let p12:=fun hu=>k339 hu p11
   let p13:=nn (fun hu=>k74 p12 hu a7)
   let p14:=fun hu=>k329 hu p13
   let p15:=fun hu=>k361 hu p11
   let p16:=fun hu=>k161 hu p2
   let p17:=nn (fun hu=>k28 p16 hu a3)
   let p18:=fun hu=>k107 p17 hu
   let p19:=nn (fun hu=>k39 p15 p18 hu)
   let p20:=fun hu=>k153 p19 hu
   k46 p3 p14 p20
  have k441:c 54 = 1 → c 28 ≠ 1 → c 23 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k74 hu p0 a3)
   let p2:=fun hu=>k328 hu p1
   let p3:=fun hu=>k362 hu a0
   let p4:=nn (fun hu=>k39 a2 p3 hu)
   let p5:=fun hu=>k153 p4 hu
   k46 p2 a1 p5
  have k442:c 50 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 22 = 0 → c 54 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k215 a3 hu
   let p1:=fun hu=>k239 a3 hu
   let p2:=fun hu=>k367 a3 hu
   let p3:=nn (fun hu=>k439 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p4:=fun hu=>k126 hu p3
   let p5:=fun hu=>k440 hu p4 a0 a1 a2 a4 a6 a7
   let p6:=nn (fun hu=>k71 p2 hu p5)
   let p7:=fun hu=>k359 hu p6
   let p8:=fun hu=>k412 hu p1 p7 a0
   let p9:=nn (fun hu=>k28 hu p8 a1)
   let p10:=fun hu=>k161 p9 hu
   let p11:=nn (fun hu=>k83 p10 hu a0)
   let p12:=fun hu=>k119 hu p11
   let p13:=fun hu=>k106 p9 hu
   let p14:=fun hu=>k441 hu p12 p13 a7
   let p15:=nn (fun hu=>k87 hu p14 a4)
   let p16:=fun hu=>k339 hu p15
   let p17:=nn (fun hu=>k74 p16 hu a7)
   let p18:=fun hu=>k320 hu p17
   let p19:=fun hu=>k229 hu p15
   let p20:=fun hu=>k254 hu p6
   let p21:=nn (fun hu=>k19 p19 p20 hu)
   let p22:=fun hu=>k334 p21 hu
   k51 p0 p18 p22
  have k443:c 54 = 0 → c 28 ≠ 2 → c 14 ≠ 0 → c 22 = 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 a3 hu
   let p1:=fun hu=>k229 hu a0
   let p2:=fun hu=>k215 a3 hu
   let p3:=fun hu=>k339 hu a0
   let p4:=fun hu=>k123 hu a4
   let p5:=nn (fun hu=>k74 p3 hu p4)
   let p6:=fun hu=>k320 hu p5
   let p7:=nn (fun hu=>k51 p2 p6 hu)
   let p8:=fun hu=>k334 hu p7
   let p9:=nn (fun hu=>k19 p1 hu p8)
   let p10:=fun hu=>k254 p9 hu
   let p11:=fun hu=>k329 hu p5
   let p12:=nn (fun hu=>k46 hu p11 a1)
   let p13:=fun hu=>k382 p12 hu
   let p14:=fun hu=>k246 hu a4
   let p15:=nn (fun hu=>k76 p13 hu p14)
   let p16:=fun hu=>k171 hu p15
   let p17:=fun hu=>k426 hu a2 p16 p14
   k71 p0 p10 p17
  have k444:c 16 = 0 → c 54 = 1 → c 24 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k230 hu a1
   let p1:=fun hu=>k106 a0 hu
   let p2:=fun hu=>k123 hu a5
   let p3:=nn (fun hu=>k441 a1 hu p1 p2)
   let p4:=fun hu=>k383 p3 hu
   let p5:=fun hu=>k246 hu a5
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k40 p7 hu a2)
   let p9:=fun hu=>k359 p8 hu
   let p10:=nn (fun hu=>k71 a4 p9 hu)
   let p11:=fun hu=>k255 hu p10
   let p12:=nn (fun hu=>k19 hu p0 p11)
   let p13:=fun hu=>k397 hu p9 a3 p11
   let p14:=fun hu=>k316 a0 hu
   let p15:=fun hu=>k346 hu a1
   let p16:=nn (fun hu=>k45 p14 p15 hu)
   let p17:=fun hu=>k126 hu p16
   let p18:=nn (fun hu=>k22 hu p13 p17)
   k184 p12 p18
  have k445:c 16 ≠ 2 → c 14 ≠ 0 → c 22 = 0 → c 54 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 a2 hu
   let p1:=fun hu=>k353 hu a4
   let p2:=fun hu=>k246 hu a4
   let p3:=fun hu=>k123 hu a4
   let p4:=nn (fun hu=>k442 hu a0 a1 a2 a3 p1 p2 p3)
   let p5:=fun hu=>k120 hu p4
   let p6:=fun hu=>k443 hu p5 a1 a2 a4
   let p7:=nn (fun hu=>k87 p6 hu a3)
   let p8:=fun hu=>k340 hu p7
   let p9:=nn (fun hu=>k74 hu p8 p3)
   let p10:=fun hu=>k328 hu p9
   let p11:=nn (fun hu=>k46 p10 hu p5)
   let p12:=fun hu=>k383 p11 hu
   let p13:=nn (fun hu=>k76 hu p12 p2)
   let p14:=fun hu=>k170 hu p13
   let p15:=fun hu=>k192 hu p4
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k359 p16 hu
   let p18:=nn (fun hu=>k71 p0 p17 hu)
   let p19:=fun hu=>k189 hu p18
   let p20:=nn (fun hu=>k25 a1 hu p19)
   let p21:=fun hu=>k213 hu p20
   let p22:=nn (fun hu=>k5 hu p21 p1)
   let p23:=fun hu=>k273 p22 hu
   let p24:=fun hu=>k444 hu p7 p15 a1 p0 a4
   let p25:=nn (fun hu=>k28 p24 hu a0)
   let p26:=fun hu=>k374 p25 hu
   let p27:=fun hu=>k230 hu p7
   let p28:=fun hu=>k255 hu p18
   let p29:=nn (fun hu=>k19 hu p27 p28)
   let p30:=fun hu=>k184 p29 hu
   let p31:=fun hu=>k397 hu p17 a1 p28
   let p32:=nn (fun hu=>k22 p30 p31 hu)
   let p33:=fun hu=>k308 p32 hu
   k56 p23 p26 p33
  have k446:c 16 = 2 → c 9 ≠ 0 → c 22 = 0 → c 54 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 hu a4
   let p1:=nn (fun hu=>k413 a0 a1 hu p0)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k353 hu a4
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k273 p4 hu
   let p6:=fun hu=>k375 a0 hu
   let p7:=nn (fun hu=>k56 p5 hu p6)
   let p8:=fun hu=>k307 hu p7
   let p9:=fun hu=>k367 a2 hu
   let p10:=fun hu=>k239 a2 hu
   let p11:=nn (fun hu=>k427 a0 p9 p10 a1 hu a4)
   let p12:=fun hu=>k186 p11 hu
   let p13:=nn (fun hu=>k22 hu p8 p12)
   let p14:=fun hu=>k124 p13 hu
   let p15:=fun hu=>k215 a2 hu
   let p16:=fun hu=>k334 p11 hu
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k320 p17 hu
   let p19:=fun hu=>k123 hu a4
   let p20:=nn (fun hu=>k74 hu p18 p19)
   let p21:=fun hu=>k339 p20 hu
   let p22:=nn (fun hu=>k87 p21 hu a3)
   let p23:=fun hu=>k346 hu p22
   let p24:=fun hu=>k318 a0 hu
   k45 p14 p23 p24
  have k447:c 23 = 0 → c 28 ≠ 1 → c 24 ≠ 1 → c 16 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k28 p0 hu a3)
   let p2:=fun hu=>k151 a0 hu
   let p3:=nn (fun hu=>k46 p2 a1 hu)
   let p4:=fun hu=>k120 p3 hu
   k412 p1 a4 a2 p4
  have k448:c 16 ≠ 2 → c 22 = 0 → c 54 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k445 a0 hu a1 a2 a3)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k246 hu a3
   let p3:=nn (fun hu=>k76 p1 hu p2)
   let p4:=fun hu=>k383 hu p3
   let p5:=fun hu=>k171 hu p3
   let p6:=fun hu=>k239 a1 hu
   let p7:=fun hu=>k447 hu p4 p5 a0 p6
   let p8:=fun hu=>k123 hu a3
   let p9:=fun hu=>k441 hu p4 p7 p8
   let p10:=nn (fun hu=>k87 hu p9 a2)
   let p11:=fun hu=>k229 hu p10
   let p12:=fun hu=>k215 a1 hu
   let p13:=fun hu=>k339 hu p10
   let p14:=nn (fun hu=>k74 p13 hu p8)
   let p15:=fun hu=>k320 hu p14
   let p16:=nn (fun hu=>k51 p12 p15 hu)
   let p17:=fun hu=>k334 hu p16
   let p18:=nn (fun hu=>k19 p11 hu p17)
   let p19:=fun hu=>k185 p18 hu
   let p20:=fun hu=>k353 hu a3
   let p21:=nn (fun hu=>k395 p0 p19 hu p20)
   let p22:=fun hu=>k373 hu p21
   let p23:=nn (fun hu=>k28 p22 hu a0)
   let p24:=fun hu=>k345 hu p10
   let p25:=fun hu=>k265 hu p0
   let p26:=nn (fun hu=>k22 p25 p19 hu)
   let p27:=fun hu=>k126 p26 hu
   let p28:=nn (fun hu=>k45 p24 hu p27)
   k317 p23 p28
  have k449:c 22 = 0 → c 7 ≠ 1 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k437 hu a2 a3 a4
   let p1:=nn (fun hu=>k448 hu a0 p0 a2)
   let p2:=nn (fun hu=>k446 p1 hu a0 p0 a2)
   let p3:=fun hu=>k376 p2 hu
   let p4:=fun hu=>k287 hu a3
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k337 p5 hu
   let p7:=fun hu=>k220 hu a4
   let p8:=nn (fun hu=>k54 hu p6 p7)
   let p9:=fun hu=>k178 hu p8
   let p10:=fun hu=>k252 hu a3
   let p11:=nn (fun hu=>k24 p9 hu p10)
   let p12:=fun hu=>k385 hu
   let p13:=fun hu=>k280 hu a3
   let p14:=nn (fun hu=>k86 hu p12 p13)
   let p15:=fun hu=>k322 hu p14
   let p16:=fun hu=>k105 hu a4
   let p17:=nn (fun hu=>k425 p11 hu p15 p16)
   let p18:=fun hu=>k138 hu p17
   let p19:=nn (fun hu=>k14 hu a1 p18)
   let p20:=fun hu=>k370 hu a0
   let p21:=fun hu=>k389 hu
   let p22:=fun hu=>k174 hu a3
   let p23:=nn (fun hu=>k2 hu p21 p22)
   let p24:=fun hu=>k296 p23 hu
   let p25:=fun hu=>k182 p5 hu
   let p26:=nn (fun hu=>k62 p24 p25 hu)
   let p27:=fun hu=>k315 hu p26
   let p28:=nn (fun hu=>k9 p20 hu p27)
   let p29:=fun hu=>k203 p28 hu
   let p30:=fun hu=>k277 p11 hu
   let p31:=nn (fun hu=>k82 p15 p30 hu)
   let p32:=fun hu=>k210 hu p31
   let p33:=nn (fun hu=>k411 p8 p20 hu p29 p32 a3 p16)
   k139 p19 p33
  have k450:c 7 ≠ 1 → c 22 ≠ 1 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k449 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k36 p0 a1 hu)
   let p2:=fun hu=>k431 hu a4
   let p3:=fun hu=>k410 p1 p2 hu a3 a4
   let p4:=fun hu=>k385 hu
   let p5:=fun hu=>k280 hu a3
   let p6:=nn (fun hu=>k86 hu p4 p5)
   let p7:=fun hu=>k322 hu p6
   let p8:=fun hu=>k105 hu a4
   let p9:=fun hu=>k425 hu p3 p7 p8
   let p10:=fun hu=>k252 hu a3
   let p11:=nn (fun hu=>k24 hu p9 p10)
   let p12:=fun hu=>k178 p11 hu
   let p13:=fun hu=>k220 hu a4
   let p14:=nn (fun hu=>k54 p12 hu p13)
   let p15:=fun hu=>k134 hu p14
   let p16:=fun hu=>k97 p1 hu
   let p17:=nn (fun hu=>k43 hu p15 p16)
   let p18:=fun hu=>k309 p17 hu
   let p19:=fun hu=>k344 hu a4
   let p20:=nn (fun hu=>k65 p18 hu p19)
   let p21:=fun hu=>k386 hu
   let p22:=nn (fun hu=>k436 p1 p15 hu a0)
   let p23:=fun hu=>k272 hu p22
   let p24:=nn (fun hu=>k66 p21 hu p23)
   k149 p20 p24
  have k451:c 22 ≠ 1 → c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu a3
   let p1:=nn (fun hu=>k450 hu a0 a1 a2 a3)
   let p2:=nn (fun hu=>k423 p1 hu)
   let p3:=fun hu=>k410 hu p0 p2 a2 a3
   let p4:=nn (fun hu=>k36 hu a0 p3)
   let p5:=fun hu=>k370 hu p4
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k174 hu a2
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=fun hu=>k437 hu a1 a2 a3
   let p11:=nn (fun hu=>k448 hu p4 p10 a1)
   let p12:=nn (fun hu=>k446 p11 hu p4 p10 a1)
   let p13:=fun hu=>k376 p12 hu
   let p14:=fun hu=>k287 hu a2
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k182 p15 hu
   let p17:=nn (fun hu=>k62 p9 p16 hu)
   let p18:=fun hu=>k315 hu p17
   let p19:=nn (fun hu=>k9 p5 hu p18)
   let p20:=fun hu=>k203 p19 hu
   let p21:=fun hu=>k109 hu p4
   let p22:=fun hu=>k101 p1 hu
   let p23:=nn (fun hu=>k32 p21 p22 hu)
   let p24:=fun hu=>k145 p23 hu
   let p25:=nn (fun hu=>k79 hu p20 p24)
   let p26:=fun hu=>k337 p15 hu
   let p27:=fun hu=>k220 hu a3
   let p28:=nn (fun hu=>k54 hu p26 p27)
   let p29:=fun hu=>k305 hu p2
   let p30:=fun hu=>k105 hu a3
   let p31:=nn (fun hu=>k411 p28 p5 hu p20 p29 a2 p30)
   k379 p25 p31
  have k452:c 14 = 0 → c 36 = 0 → c 22 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=nn (fun hu=>k417 a1 hu p0 a2)
   let p2:=fun hu=>k268 a0 hu
   let p3:=nn (fun hu=>k76 p2 hu a3)
   k171 p1 p3
  have k453:c 16 = 2 → c 9 ≠ 1 → c 44 ≠ 1 → c 36 ≠ 1 → c 31 ≠ 1 → c 22 ≠ 2 → c 54 ≠ 2 → c 2 ≠ 2 → c 29 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k406 a0 a1 hu a8)
   let p1:=fun hu=>k298 hu p0
   let p2:=nn (fun hu=>k5 p1 hu a7)
   let p3:=fun hu=>k375 a0 hu
   let p4:=fun hu=>k234 a0 hu
   let p5:=nn (fun hu=>k58 hu a3 p4)
   let p6:=fun hu=>k452 hu p5 a5 a9
   let p7:=nn (fun hu=>k422 p2 p3 hu p6)
   let p8:=nn (fun hu=>k397 p7 a2 p6 hu)
   let p9:=fun hu=>k334 p8 hu
   let p10:=nn (fun hu=>k51 hu a4 p9)
   let p11:=fun hu=>k319 p10 hu
   let p12:=fun hu=>k125 p7 hu
   let p13:=fun hu=>k318 a0 hu
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k345 p14 hu
   let p16:=nn (fun hu=>k87 p15 hu a6)
   let p17:=fun hu=>k340 hu p16
   k74 p11 p17 a10
  have k454:c 28 = 0 → c 50 ≠ 1 → c 24 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 a0 hu
   let p1:=nn (fun hu=>k76 p0 hu a3)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k118 a0 hu
   let p4:=nn (fun hu=>k83 p3 a1 hu)
   let p5:=fun hu=>k192 hu p4
   k40 a2 p2 p5
  have k455:c 54 = 1 → c 10 ≠ 0 → c 31 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k74 hu p0 a3)
   let p2:=fun hu=>k319 hu p1
   let p3:=fun hu=>k230 hu a0
   let p4:=nn (fun hu=>k19 a1 p3 hu)
   let p5:=fun hu=>k334 p4 hu
   k51 p2 a2 p5
  have k456:c 54 = 0 → c 28 ≠ 0 → c 23 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k74 p0 hu a3)
   let p2:=fun hu=>k329 hu p1
   let p3:=fun hu=>k361 hu a0
   let p4:=nn (fun hu=>k39 p3 a2 hu)
   let p5:=fun hu=>k153 p4 hu
   k46 a1 p2 p5
  have k457:c 36 = 0 → c 16 ≠ 2 → c 44 ≠ 1 → c 31 ≠ 1 → c 22 ≠ 2 → c 54 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k28 p0 hu a1)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k454 hu p2 p3 a7
   let p5:=fun hu=>k107 p1 hu
   let p6:=fun hu=>k456 hu p4 p5 a8
   let p7:=nn (fun hu=>k87 p6 hu a5)
   let p8:=nn (fun hu=>k455 p7 hu a3 a8)
   let p9:=fun hu=>k184 p8 hu
   let p10:=fun hu=>k452 hu a0 a4 a7
   let p11:=fun hu=>k20 p8 hu
   let p12:=fun hu=>k397 hu a2 p10 p11
   let p13:=nn (fun hu=>k22 p9 p12 hu)
   let p14:=fun hu=>k308 p13 hu
   let p15:=fun hu=>k422 hu p14 p12 p10
   let p16:=nn (fun hu=>k5 hu p15 a6)
   let p17:=fun hu=>k374 p1 hu
   let p18:=nn (fun hu=>k56 hu p17 p14)
   k273 p16 p18
  have k458:c 14 ≠ 0 → c 35 ≠ 1 → c 10 = 0 → c 44 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k184 a2 hu
   let p1:=fun hu=>k20 a2 hu
   let p2:=fun hu=>k397 hu a3 a0 p1
   let p3:=nn (fun hu=>k22 p0 p2 hu)
   let p4:=fun hu=>k308 p3 hu
   let p5:=fun hu=>k422 hu p4 p2 a0
   let p6:=nn (fun hu=>k5 hu p5 a4)
   let p7:=nn (fun hu=>k56 hu a1 p4)
   k273 p6 p7
  have k459:c 46 = 1 → c 54 = 1 → c 36 ≠ 0 → c 16 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k383 hu a0
   let p1:=nn (fun hu=>k441 a1 p0 hu a4)
   let p2:=fun hu=>k171 hu a0
   k447 p1 p0 p2 a3 a2
  have k460:c 54 = 1 → c 24 ≠ 2 → c 36 ≠ 0 → c 16 ≠ 2 → c 44 ≠ 1 → c 31 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k123 hu a6
   let p1:=fun hu=>k459 hu a0 a2 a3 p0
   let p2:=fun hu=>k246 hu a6
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=nn (fun hu=>k455 a0 hu a5 p0)
   let p6:=fun hu=>k253 p5 hu
   let p7:=fun hu=>k444 hu a0 a1 p4 p6 a6
   let p8:=nn (fun hu=>k28 p7 hu a3)
   let p9:=fun hu=>k353 hu a6
   let p10:=nn (fun hu=>k458 p4 hu p5 a4 p9)
   k374 p8 p10
  have k461:c 46 = 0 → c 54 = 0 → c 24 ≠ 2 → c 16 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu a0
   let p1:=nn (fun hu=>k456 a1 p0 hu a4)
   let p2:=fun hu=>k107 hu p1
   let p3:=nn (fun hu=>k28 hu p2 a3)
   let p4:=fun hu=>k161 p3 hu
   let p5:=fun hu=>k170 hu a0
   let p6:=nn (fun hu=>k40 p5 hu a2)
   let p7:=fun hu=>k191 p6 hu
   let p8:=fun hu=>k152 p1 hu
   let p9:=nn (fun hu=>k46 p0 p8 hu)
   let p10:=fun hu=>k120 p9 hu
   k83 p4 p7 p10
  have k462:c 16 ≠ 2 → c 44 ≠ 1 → c 36 ≠ 1 → c 31 ≠ 1 → c 22 ≠ 2 → c 54 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k353 hu a6
   let p1:=fun hu=>k246 hu a6
   let p2:=fun hu=>k123 hu a6
   let p3:=fun hu=>k457 hu a0 a1 a3 a4 a5 p0 p1 p2
   let p4:=nn (fun hu=>k58 p3 a2 hu)
   let p5:=fun hu=>k207 hu p4
   let p6:=fun hu=>k460 hu p5 p3 a0 a1 a3 a6
   let p7:=nn (fun hu=>k87 hu p6 a5)
   let p8:=fun hu=>k461 hu p7 p5 a0 p2
   let p9:=nn (fun hu=>k76 p8 hu p1)
   let p10:=fun hu=>k171 hu p9
   let p11:=nn (fun hu=>k40 hu p10 p5)
   let p12:=fun hu=>k358 p11 hu
   let p13:=nn (fun hu=>k71 p12 a1 hu)
   let p14:=nn (fun hu=>k426 p13 hu p10 p1)
   let p15:=fun hu=>k229 hu p7
   let p16:=fun hu=>k255 hu p13
   let p17:=nn (fun hu=>k19 p15 hu p16)
   let p18:=fun hu=>k185 p17 hu
   let p19:=nn (fun hu=>k395 p14 p18 hu p0)
   let p20:=fun hu=>k373 hu p19
   let p21:=nn (fun hu=>k28 p20 hu a0)
   let p22:=fun hu=>k345 hu p7
   let p23:=fun hu=>k265 hu p14
   let p24:=nn (fun hu=>k22 p23 p18 hu)
   let p25:=fun hu=>k126 p24 hu
   let p26:=nn (fun hu=>k45 p22 hu p25)
   k317 p21 p26
  have k463:c 55 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k451 hu a0 a1 a2)
   let p1:=fun hu=>k368 p0 hu
   let p2:=fun hu=>k240 p0 hu
   let p3:=fun hu=>k216 p0 hu
   let p4:=fun hu=>k38 p0 hu
   let p5:=fun hu=>k437 hu a0 a1 a2
   let p6:=nn (fun hu=>k462 hu p1 p2 p3 p4 p5 a0)
   let p7:=fun hu=>k353 hu a0
   let p8:=fun hu=>k303 hu a0
   let p9:=fun hu=>k246 hu a0
   let p10:=fun hu=>k123 hu a0
   let p11:=nn (fun hu=>k453 p6 hu p1 p2 p3 p4 p5 p7 p8 p9 p10)
   let p12:=fun hu=>k377 p11 hu
   let p13:=fun hu=>k287 hu a1
   let p14:=nn (fun hu=>k33 hu p12 p13)
   let p15:=fun hu=>k336 p14 hu
   let p16:=fun hu=>k220 hu a2
   let p17:=nn (fun hu=>k54 p15 hu p16)
   let p18:=fun hu=>k179 hu p17
   let p19:=fun hu=>k252 hu a1
   let p20:=nn (fun hu=>k24 hu p18 p19)
   let p21:=fun hu=>k235 p20 hu
   let p22:=fun hu=>k105 hu a2
   let p23:=nn (fun hu=>k31 p21 hu p22)
   let p24:=fun hu=>k386 hu
   let p25:=fun hu=>k29 hu p6
   let p26:=fun hu=>k234 p6 hu
   let p27:=nn (fun hu=>k58 hu p2 p26)
   let p28:=fun hu=>k205 hu p27
   let p29:=fun hu=>k17 hu p11
   let p30:=nn (fun hu=>k413 p6 p29 hu p8)
   let p31:=fun hu=>k70 hu p30
   let p32:=fun hu=>k431 hu a2
   let p33:=fun hu=>k163 p6 hu
   let p34:=fun hu=>k365 p11 hu
   let p35:=nn (fun hu=>k49 hu p34 p8)
   let p36:=fun hu=>k281 p35 hu
   let p37:=nn (fun hu=>k51 p36 p3 hu)
   let p38:=fun hu=>k334 hu p37
   let p39:=fun hu=>k408 p25 p28 p31 p1 p32 hu p33 p38 p8 a1 a2
   let p40:=fun hu=>k424 p0 p39 p32 hu a2
   let p41:=nn (fun hu=>k66 p24 p40 hu)
   let p42:=fun hu=>k272 p41 hu
   let p43:=fun hu=>k423 hu p39
   let p44:=nn (fun hu=>k434 p0 hu p42 p43 a2)
   k227 p23 p44
  have k464:c 22 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k431 hu a2
   let p1:=fun hu=>k410 a0 p0 hu a1 a2
   let p2:=fun hu=>k385 hu
   let p3:=fun hu=>k280 hu a1
   let p4:=nn (fun hu=>k86 hu p2 p3)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k105 hu a2
   let p7:=fun hu=>k425 hu p1 p5 p6
   let p8:=fun hu=>k252 hu a1
   let p9:=nn (fun hu=>k24 hu p7 p8)
   let p10:=fun hu=>k178 p9 hu
   let p11:=fun hu=>k220 hu a2
   let p12:=nn (fun hu=>k54 p10 hu p11)
   let p13:=fun hu=>k134 hu p12
   let p14:=fun hu=>k97 a0 hu
   let p15:=nn (fun hu=>k43 hu p13 p14)
   let p16:=fun hu=>k309 p15 hu
   let p17:=fun hu=>k344 hu a2
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k386 hu
   let p20:=fun hu=>k423 hu p1
   let p21:=nn (fun hu=>k436 a0 p13 hu p20)
   let p22:=fun hu=>k272 hu p21
   let p23:=nn (fun hu=>k66 p19 hu p22)
   k149 p18 p23
  have k465:c 42 = 2 → c 26 ≠ 1 → c 52 ≠ 2 → c 22 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k43 hu a1 p0)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k431 hu a4
   let p4:=fun hu=>k386 hu
   let p5:=fun hu=>k272 hu a0
   let p6:=nn (fun hu=>k66 p4 hu p5)
   let p7:=fun hu=>k424 hu a2 p3 p6 a4
   k36 p2 p7 a3
  have k466:c 16 = 2 → c 50 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 0 → c 28 ≠ 2 → c 45 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k83 a1 hu p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k46 hu p2 a4)
   let p4:=fun hu=>k328 p3 hu
   let p5:=nn (fun hu=>k74 p4 hu a5)
   let p6:=nn (fun hu=>k413 a0 a3 hu a2)
   let p7:=fun hu=>k128 hu p6
   let p8:=nn (fun hu=>k49 hu p7 a2)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k89 p9 hu a6)
   k122 p5 p10
  have k467:c 45 = 1 → c 35 ≠ 0 → c 10 ≠ 2 → c 14 ≠ 2 → c 54 ≠ 2 → c 2 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k340 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a4)
   let p2:=fun hu=>k229 hu p1
   let p3:=nn (fun hu=>k19 p2 hu a2)
   let p4:=fun hu=>k185 p3 hu
   let p5:=fun hu=>k395 hu p4 a1 a5
   let p6:=fun hu=>k122 a0 hu
   let p7:=nn (fun hu=>k89 hu p6 a6)
   let p8:=fun hu=>k351 hu p7
   let p9:=nn (fun hu=>k5 p8 hu a5)
   let p10:=fun hu=>k213 p9 hu
   k25 p5 p10 a3
  have k468:c 16 = 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 9 ≠ 0 → c 46 = 2 → c 45 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k384 hu a4
   let p1:=nn (fun hu=>k466 a0 hu a1 a3 p0 a5 a6)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k234 a0 hu
   let p4:=nn (fun hu=>k58 a2 hu p3)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k172 hu a4
   k40 p2 p5 p6
  have k469:c 28 ≠ 0 → c 16 = 1 → c 28 ≠ 2 → c 54 ≠ 2 → c 44 ≠ 1 → c 2 ≠ 2 → c 31 ≠ 1 → c 45 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k374 a1 hu
   let p1:=fun hu=>k107 a1 hu
   let p2:=fun hu=>k456 hu a0 p1 a7
   let p3:=nn (fun hu=>k87 p2 hu a3)
   let p4:=nn (fun hu=>k455 p3 hu a6 a7)
   let p5:=nn (fun hu=>k458 hu p0 p4 a4 a5)
   let p6:=fun hu=>k212 hu p5
   let p7:=nn (fun hu=>k46 a0 hu a2)
   let p8:=fun hu=>k329 p7 hu
   let p9:=nn (fun hu=>k74 hu p8 a7)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k89 p10 hu a8)
   let p12:=fun hu=>k352 hu p11
   k5 p6 p12 a5
  have k470:c 16 = 1 → c 28 ≠ 2 → c 14 ≠ 2 → c 54 ≠ 2 → c 44 ≠ 1 → c 2 ≠ 2 → c 31 ≠ 1 → c 45 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k469 hu a0 a1 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k47 p0 hu
   let p2:=fun hu=>k151 hu p0
   let p3:=fun hu=>k441 hu p1 p2 a7
   let p4:=nn (fun hu=>k87 hu p3 a3)
   let p5:=fun hu=>k229 hu p4
   let p6:=fun hu=>k328 p0 hu
   let p7:=nn (fun hu=>k74 p6 hu a7)
   let p8:=fun hu=>k122 p7 hu
   let p9:=nn (fun hu=>k89 hu p8 a8)
   let p10:=fun hu=>k351 hu p9
   let p11:=nn (fun hu=>k5 p10 hu a5)
   let p12:=fun hu=>k213 p11 hu
   let p13:=nn (fun hu=>k25 hu p12 a2)
   let p14:=fun hu=>k265 hu p13
   let p15:=fun hu=>k345 hu p4
   let p16:=fun hu=>k317 a0 hu
   let p17:=nn (fun hu=>k45 p15 p16 hu)
   let p18:=fun hu=>k126 hu p17
   let p19:=nn (fun hu=>k22 p14 hu p18)
   let p20:=fun hu=>k185 hu p19
   let p21:=fun hu=>k187 p13 hu
   let p22:=nn (fun hu=>k71 p21 a4 hu)
   let p23:=fun hu=>k255 hu p22
   k19 p5 p20 p23
  have k471:c 14 = 1 → c 44 ≠ 1 → c 28 ≠ 1 → c 14 ≠ 0 → c 36 ≠ 0 → c 50 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → c 22 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k213 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a7)
   let p2:=fun hu=>k351 p1 hu
   let p3:=nn (fun hu=>k89 p2 hu a9)
   let p4:=fun hu=>k122 hu p3
   let p5:=nn (fun hu=>k74 hu p4 a6)
   let p6:=fun hu=>k328 hu p5
   let p7:=nn (fun hu=>k46 p6 a2 hu)
   let p8:=fun hu=>k120 p7 hu
   let p9:=nn (fun hu=>k83 a5 hu p8)
   let p10:=fun hu=>k191 hu p9
   let p11:=fun hu=>k384 p7 hu
   let p12:=fun hu=>k426 hu a3 p10 p11
   let p13:=nn (fun hu=>k71 hu a1 p12)
   let p14:=fun hu=>k367 hu p13
   let p15:=nn (fun hu=>k36 p14 hu a8)
   let p16:=fun hu=>k269 a0 hu
   let p17:=nn (fun hu=>k76 hu p16 p11)
   let p18:=fun hu=>k170 hu p17
   let p19:=nn (fun hu=>k40 p18 p10 hu)
   let p20:=fun hu=>k207 p19 hu
   let p21:=nn (fun hu=>k58 a4 hu p20)
   k240 p15 p21
  have k472:c 44 ≠ 1 → c 28 ≠ 1 → c 55 ≠ 2 → c 14 ≠ 0 → c 36 ≠ 0 → c 50 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k471 hu a0 a1 a3 a4 a5 a6 a7 a8 a2
   let p1:=nn (fun hu=>k25 a3 p0 hu)
   let p2:=fun hu=>k189 p1 hu
   let p3:=nn (fun hu=>k71 hu a0 p2)
   let p4:=fun hu=>k358 hu p3
   let p5:=fun hu=>k367 hu p3
   let p6:=nn (fun hu=>k36 p5 hu a8)
   let p7:=fun hu=>k240 p6 hu
   let p8:=nn (fun hu=>k58 a4 p7 hu)
   let p9:=fun hu=>k207 hu p8
   let p10:=nn (fun hu=>k40 p4 hu p9)
   let p11:=fun hu=>k191 p10 hu
   let p12:=fun hu=>k270 p1 hu
   let p13:=fun hu=>k454 hu p11 p4 p12
   let p14:=nn (fun hu=>k46 p13 a1 hu)
   let p15:=nn (fun hu=>k83 a5 p11 hu)
   k120 p14 p15
  have k473:c 16 = 0 → c 54 = 2 → c 2 ≠ 2 → c 22 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=fun hu=>k363 hu a1
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k152 p2 hu
   let p4:=fun hu=>k347 hu a1
   let p5:=fun hu=>k414 a0 hu p4 a2
   let p6:=fun hu=>k232 a0 hu
   let p7:=fun hu=>k161 a0 hu
   let p8:=fun hu=>k341 hu a1
   let p9:=nn (fun hu=>k472 hu p3 a4 p5 p6 p7 p8 a2 a3)
   let p10:=fun hu=>k254 hu p9
   let p11:=fun hu=>k231 hu a1
   let p12:=nn (fun hu=>k19 hu p10 p11)
   let p13:=fun hu=>k184 p12 hu
   let p14:=fun hu=>k316 a0 hu
   let p15:=nn (fun hu=>k45 p14 hu p4)
   let p16:=fun hu=>k125 hu p15
   let p17:=fun hu=>k188 hu p9
   let p18:=nn (fun hu=>k25 p5 p17 hu)
   let p19:=fun hu=>k267 hu p18
   k22 p13 p16 p19
  have k474:c 16 = 2 → c 35 ≠ 1 → c 4 ≠ 0 → c 31 ≠ 0 → c 24 ≠ 1 → c 44 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k375 a0 hu
   let p1:=nn (fun hu=>k56 hu a1 p0)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k5 p2 hu a7)
   let p4:=fun hu=>k299 p3 hu
   let p5:=fun hu=>k352 p3 hu
   let p6:=fun hu=>k463 hu a8 a9
   let p7:=nn (fun hu=>k89 hu p5 p6)
   let p8:=fun hu=>k121 hu p7
   let p9:=nn (fun hu=>k74 p8 hu a6)
   let p10:=fun hu=>k320 hu p9
   let p11:=nn (fun hu=>k51 a3 p10 hu)
   let p12:=fun hu=>k283 hu p11
   let p13:=nn (fun hu=>k413 a0 hu p4 p12)
   let p14:=fun hu=>k376 p13 hu
   let p15:=fun hu=>k287 hu a8
   let p16:=nn (fun hu=>k33 p14 hu p15)
   let p17:=fun hu=>k337 p16 hu
   let p18:=fun hu=>k220 hu a9
   let p19:=nn (fun hu=>k54 hu p17 p18)
   let p20:=fun hu=>k389 hu
   let p21:=fun hu=>k174 hu a8
   let p22:=nn (fun hu=>k2 hu p20 p21)
   let p23:=fun hu=>k296 p22 hu
   let p24:=fun hu=>k182 p16 hu
   let p25:=nn (fun hu=>k62 p23 p24 hu)
   let p26:=fun hu=>k315 hu p25
   let p27:=nn (fun hu=>k9 a2 hu p26)
   let p28:=fun hu=>k203 p27 hu
   let p29:=fun hu=>k385 hu
   let p30:=fun hu=>k280 hu a8
   let p31:=nn (fun hu=>k86 hu p29 p30)
   let p32:=fun hu=>k322 hu p31
   let p33:=fun hu=>k178 hu p19
   let p34:=fun hu=>k252 hu a8
   let p35:=nn (fun hu=>k24 p33 hu p34)
   let p36:=fun hu=>k277 p35 hu
   let p37:=nn (fun hu=>k82 p32 p36 hu)
   let p38:=fun hu=>k210 hu p37
   let p39:=fun hu=>k105 hu a9
   let p40:=nn (fun hu=>k411 p19 a2 hu p28 p38 a8 p39)
   let p41:=fun hu=>k379 hu p40
   let p42:=fun hu=>k464 hu a8 a9
   let p43:=fun hu=>k417 hu a4 a5 p42
   let p44:=fun hu=>k234 a0 hu
   let p45:=nn (fun hu=>k58 p43 hu p44)
   let p46:=fun hu=>k240 hu p45
   let p47:=nn (fun hu=>k36 hu p46 p42)
   let p48:=nn (fun hu=>k425 p35 hu p32 p39)
   let p49:=nn (fun hu=>k415 p47 p19 hu p48 a8 p39)
   let p50:=fun hu=>k145 p49 hu
   k79 p41 p28 p50
  have k475:c 14 ≠ 0 → c 2 = 1 → c 35 ≠ 2 → c 10 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k397 hu a4 a0 a3
   k422 a1 a2 p0 a0
  have k476:c 28 = 1 → c 45 ≠ 0 → c 23 ≠ 2 → c 31 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k74 a1 p0 hu)
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k51 hu a3 p2)
   let p4:=fun hu=>k332 hu p3
   let p5:=fun hu=>k152 hu a0
   let p6:=nn (fun hu=>k39 hu p5 a2)
   let p7:=fun hu=>k361 p6 hu
   let p8:=fun hu=>k341 p1 hu
   let p9:=nn (fun hu=>k87 p7 hu p8)
   let p10:=fun hu=>k230 hu p9
   k19 p4 p10 a4
  have k477:c 24 ≠ 1 → c 55 = 0 → c 11 ≠ 1 → c 36 = 0 → c 22 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k417 a3 a0 hu a4)
   let p1:=fun hu=>k187 hu p0
   let p2:=fun hu=>k244 hu a1
   let p3:=fun hu=>k205 hu a3
   let p4:=nn (fun hu=>k40 p3 a0 hu)
   let p5:=fun hu=>k172 p4 hu
   let p6:=nn (fun hu=>k76 p2 hu p5)
   let p7:=fun hu=>k269 hu p6
   let p8:=fun hu=>k351 hu a1
   let p9:=fun hu=>k422 hu a5 a2 p1
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k214 p10 hu
   k25 p1 p7 p11
  have k478:c 55 = 0 → c 11 ≠ 1 → c 28 ≠ 1 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 a3 hu
   let p1:=fun hu=>k234 a4 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k38 a3 hu
   let p4:=fun hu=>k375 a4 hu
   let p5:=nn (fun hu=>k477 hu a0 a1 p2 p3 p4)
   let p6:=fun hu=>k191 p5 hu
   let p7:=fun hu=>k163 a4 hu
   let p8:=nn (fun hu=>k83 hu p6 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=fun hu=>k244 hu a0
   let p11:=fun hu=>k171 p5 hu
   let p12:=nn (fun hu=>k76 p10 p11 hu)
   let p13:=fun hu=>k384 hu p12
   k46 p9 a2 p13
  have k479:c 31 = 0 → c 28 ≠ 1 → c 45 ≠ 2 → c 22 = 1 → c 16 = 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k281 hu a0
   let p1:=fun hu=>k332 hu a0
   let p2:=nn (fun hu=>k19 p1 hu a5)
   let p3:=fun hu=>k185 p2 hu
   let p4:=fun hu=>k478 hu p3 a1 a3 a4
   let p5:=fun hu=>k319 a0 hu
   let p6:=nn (fun hu=>k74 p5 hu a2)
   let p7:=fun hu=>k122 p6 hu
   let p8:=nn (fun hu=>k89 p4 p7 hu)
   let p9:=fun hu=>k303 hu p8
   let p10:=nn (fun hu=>k49 p0 hu p9)
   let p11:=fun hu=>k365 hu p10
   let p12:=fun hu=>k240 a3 hu
   let p13:=fun hu=>k234 a4 hu
   let p14:=nn (fun hu=>k58 hu p12 p13)
   let p15:=fun hu=>k38 a3 hu
   let p16:=fun hu=>k246 hu p8
   let p17:=fun hu=>k452 hu p14 p15 p16
   let p18:=fun hu=>k375 a4 hu
   let p19:=fun hu=>k368 a3 hu
   let p20:=fun hu=>k475 p17 hu p18 a5 p19
   let p21:=fun hu=>k353 hu p8
   let p22:=nn (fun hu=>k5 hu p20 p21)
   let p23:=fun hu=>k298 p22 hu
   k406 a4 p11 p23 p9
  have k480:c 13 = 1 → c 49 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k92 hu p0 a2)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k385 hu
   let p4:=fun hu=>k277 a0 hu
   let p5:=nn (fun hu=>k82 a1 p4 hu)
   let p6:=fun hu=>k323 p5 hu
   k86 p2 p3 p6
  have k481:c 18 = 1 → c 52 = 2 → c 57 = 2 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k305 hu a1
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k227 a0 hu
   let p5:=fun hu=>k431 hu a2
   let p6:=fun hu=>k138 hu a1
   let p7:=fun hu=>k294 hu a2
   k401 a3 p3 p4 p5 p6 p7
  have k482:c 52 = 2 → c 56 ≠ 2 → c 57 = 2 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k481 hu a0 a2 a3
   let p5:=fun hu=>k105 hu a2
   let p6:=nn (fun hu=>k31 hu p4 p5)
   let p7:=fun hu=>k112 hu p6
   let p8:=fun hu=>k305 hu a0
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k209 p9 hu
   let p11:=fun hu=>k235 hu p6
   let p12:=fun hu=>k480 hu p3 a1
   let p13:=nn (fun hu=>k24 p11 p12 hu)
   let p14:=fun hu=>k278 p13 hu
   k82 p3 p10 p14
  have k483:c 17 = 1 → c 33 ≠ 1 → c 13 ≠ 0 → c 52 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k96 a5 hu
   let p1:=fun hu=>k304 a0 hu
   let p2:=nn (fun hu=>k85 hu p1 a3)
   let p3:=fun hu=>k136 hu p2
   let p4:=fun hu=>k423 hu a3
   let p5:=nn (fun hu=>k14 p3 p4 hu)
   let p6:=fun hu=>k110 hu a5
   let p7:=nn (fun hu=>k433 p5 p6 hu)
   let p8:=fun hu=>k200 hu p7
   let p9:=nn (fun hu=>k43 hu p0 p8)
   let p10:=fun hu=>k133 p9 hu
   let p11:=nn (fun hu=>k54 p10 a1 hu)
   let p12:=fun hu=>k338 hu p11
   let p13:=nn (fun hu=>k33 hu a4 p12)
   let p14:=fun hu=>k285 p13 hu
   let p15:=fun hu=>k180 hu p11
   let p16:=nn (fun hu=>k24 a2 hu p15)
   let p17:=fun hu=>k251 p16 hu
   let p18:=fun hu=>k209 a0 hu
   let p19:=fun hu=>k164 hu p2
   let p20:=fun hu=>k391 hu
   let p21:=nn (fun hu=>k64 p19 p20 hu)
   let p22:=fun hu=>k160 p21 hu
   let p23:=nn (fun hu=>k82 hu p18 p22)
   let p24:=fun hu=>k322 p23 hu
   let p25:=fun hu=>k385 hu
   let p26:=nn (fun hu=>k86 p24 p25 hu)
   let p27:=fun hu=>k280 p26 hu
   k92 p14 p17 p27
  have k484:c 33 = 2 → c 56 ≠ 2 → c 13 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k33 hu a3 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k180 hu a0
   let p4:=nn (fun hu=>k24 a2 hu p3)
   let p5:=fun hu=>k251 p4 hu
   k92 p2 p5 a1
  have k485:c 7 ≠ 2 → c 48 ≠ 2 → c 32 ≠ 1 → c 37 ≠ 0 → c 7 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k14 hu a4 a0)
   let p1:=fun hu=>k139 p0 hu
   let p2:=nn (fun hu=>k80 p1 hu a1)
   let p3:=fun hu=>k257 hu p2
   let p4:=nn (fun hu=>k59 a3 p3 hu)
   let p5:=fun hu=>k326 hu p4
   let p6:=nn (fun hu=>k401 a5 p1 p3 hu a0 p5)
   let p7:=nn (fun hu=>k53 hu a2 p5)
   k146 p6 p7
  have k486:c 18 = 0 → c 18 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k235 hu a0
   let p1:=fun hu=>k96 a5 hu
   let p2:=fun hu=>k112 hu a0
   let p3:=fun hu=>k103 a0 hu
   let p4:=nn (fun hu=>k94 p3 hu a3)
   let p5:=fun hu=>k219 hu p4
   let p6:=fun hu=>k483 hu p5 p0 a2 a4 a5
   let p7:=nn (fun hu=>k30 p2 p6 hu)
   let p8:=fun hu=>k261 p7 hu
   let p9:=fun hu=>k293 hu p4
   let p10:=fun hu=>k226 a0 hu
   let p11:=fun hu=>k423 hu a2
   let p12:=nn (fun hu=>k485 hu p8 p9 p10 p11 a5)
   let p13:=fun hu=>k110 hu a5
   let p14:=nn (fun hu=>k433 p12 p13 hu)
   let p15:=fun hu=>k200 hu p14
   let p16:=nn (fun hu=>k43 hu p1 p15)
   let p17:=fun hu=>k133 p16 hu
   let p18:=nn (fun hu=>k54 p17 p5 hu)
   let p19:=fun hu=>k180 hu p18
   let p20:=nn (fun hu=>k24 p0 hu p19)
   let p21:=nn (fun hu=>k425 p20 a2 hu a1)
   let p22:=fun hu=>k385 hu
   let p23:=nn (fun hu=>k484 p18 hu p0 a4)
   let p24:=fun hu=>k280 hu p23
   let p25:=nn (fun hu=>k86 hu p22 p24)
   k322 p21 p25
  have k487:c 32 = 2 → c 47 ≠ 0 → c 48 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=nn (fun hu=>k59 hu a3 p0)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k256 p1 hu
   let p4:=nn (fun hu=>k80 p3 hu a2)
   let p5:=fun hu=>k380 hu p4
   let p6:=nn (fun hu=>k79 a1 p5 hu)
   let p7:=fun hu=>k195 hu p6
   let p8:=nn (fun hu=>k11 p2 hu p7)
   let p9:=fun hu=>k131 hu p8
   let p10:=fun hu=>k148 hu a0
   let p11:=nn (fun hu=>k8 hu p9 p10)
   let p12:=fun hu=>k290 p11 hu
   let p13:=fun hu=>k388 hu
   let p14:=fun hu=>k204 hu p6
   let p15:=nn (fun hu=>k9 hu a4 p14)
   let p16:=fun hu=>k175 hu p15
   let p17:=fun hu=>k356 hu p8
   let p18:=nn (fun hu=>k3 p16 p17 hu)
   let p19:=fun hu=>k222 p18 hu
   k27 p12 p13 p19
  have k488:c 47 = 2 → c 3 = 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k9 hu a2 p0)
   let p2:=fun hu=>k175 hu p1
   let p3:=fun hu=>k130 a1 hu
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k356 hu p5
   let p7:=fun hu=>k290 a1 hu
   let p8:=fun hu=>k388 hu
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k222 hu p9
   k3 p2 p6 p10
  have k489:c 7 = 2 → c 48 ≠ 2 → c 40 ≠ 0 → c 32 ≠ 0 → c 37 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 hu a5
   let p1:=fun hu=>k102 a0 hu
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k143 p2 hu
   let p4:=fun hu=>k371 hu a5
   let p5:=fun hu=>k487 hu p3 a1 a4 p4
   let p6:=nn (fun hu=>k53 a3 hu p5)
   let p7:=fun hu=>k147 hu p6
   let p8:=fun hu=>k166 p6 hu
   let p9:=fun hu=>k386 hu
   let p10:=nn (fun hu=>k433 a0 p0 hu)
   let p11:=fun hu=>k272 hu p10
   let p12:=nn (fun hu=>k66 p9 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=nn (fun hu=>k65 a2 p13 hu)
   let p15:=fun hu=>k117 p14 hu
   let p16:=nn (fun hu=>k84 hu p8 p15)
   let p17:=fun hu=>k288 hu p16
   let p18:=fun hu=>k394 hu
   let p19:=nn (fun hu=>k42 p17 p18 hu)
   let p20:=fun hu=>k197 hu p19
   let p21:=nn (fun hu=>k8 hu p7 p20)
   let p22:=fun hu=>k488 hu p21 p4
   let p23:=nn (fun hu=>k79 p3 hu p22)
   let p24:=fun hu=>k380 p23 hu
   let p25:=nn (fun hu=>k80 hu p24 a1)
   let p26:=fun hu=>k256 hu p25
   let p27:=fun hu=>k130 p21 hu
   let p28:=fun hu=>k194 hu p23
   let p29:=nn (fun hu=>k11 p27 p28 hu)
   let p30:=fun hu=>k264 p29 hu
   k59 p26 a4 p30
  have k490:c 40 = 2 → c 42 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k43 hu a2 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k150 a0 hu
   let p5:=nn (fun hu=>k66 p3 hu p4)
   let p6:=fun hu=>k271 p5 hu
   k67 p2 p6 a1
  have k491:c 7 ≠ 2 → c 40 ≠ 0 → c 37 ≠ 1 → c 7 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k14 hu a3 a0)
   let p1:=fun hu=>k139 p0 hu
   let p2:=fun hu=>k100 p0 hu
   let p3:=fun hu=>k110 hu a4
   let p4:=nn (fun hu=>k32 p2 p3 hu)
   let p5:=fun hu=>k225 p4 hu
   let p6:=fun hu=>k96 a4 hu
   let p7:=fun hu=>k490 hu p5 p6
   let p8:=fun hu=>k421 hu p7
   let p9:=nn (fun hu=>k65 a1 hu p7)
   let p10:=fun hu=>k116 p9 hu
   let p11:=nn (fun hu=>k84 p8 p10 hu)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k401 a4 p1 a2 hu a0 p12)
   let p14:=fun hu=>k394 hu
   let p15:=fun hu=>k289 hu p11
   let p16:=nn (fun hu=>k42 hu p14 p15)
   k196 p13 p16
  have k492:c 18 = 1 → c 7 ≠ 1 → c 57 ≠ 2 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k94 hu p0 a2)
   let p2:=fun hu=>k342 hu p1
   let p3:=fun hu=>k227 a0 hu
   let p4:=nn (fun hu=>k491 hu p2 p3 a1 a3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k292 hu p1
   k489 p4 p5 p2 p6 p3 a3
  have k493:c 7 = 2 → c 32 ≠ 0 → c 37 ≠ 1 → c 48 ≠ 2 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k489 a0 a3 hu a1 a2 a4)
   let p1:=fun hu=>k309 hu p0
   let p2:=fun hu=>k96 a4 hu
   let p3:=fun hu=>k110 hu a4
   let p4:=nn (fun hu=>k433 a0 p3 hu)
   let p5:=fun hu=>k200 hu p4
   k43 p1 p2 p5
  have k494:c 7 ≠ 2 → c 37 ≠ 1 → c 48 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k423 hu a3
   let p1:=nn (fun hu=>k491 a0 hu a1 p0 a6)
   let p2:=fun hu=>k342 p1 hu
   let p3:=nn (fun hu=>k94 p2 hu a4)
   let p4:=fun hu=>k219 hu p3
   let p5:=fun hu=>k309 hu p1
   let p6:=fun hu=>k96 a6 hu
   let p7:=nn (fun hu=>k43 p5 p6 hu)
   let p8:=fun hu=>k135 p7 hu
   let p9:=nn (fun hu=>k54 hu p4 p8)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k293 hu p3
   let p12:=nn (fun hu=>k485 a0 a2 p11 hu p0 a6)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k492 hu p0 a4 a6
   let p15:=nn (fun hu=>k31 p13 p14 hu)
   let p16:=fun hu=>k237 hu p15
   let p17:=nn (fun hu=>k24 p10 hu p16)
   let p18:=nn (fun hu=>k14 hu p0 a0)
   let p19:=fun hu=>k139 p18 hu
   let p20:=nn (fun hu=>k80 p19 hu a2)
   let p21:=fun hu=>k260 hu p20
   let p22:=fun hu=>k114 hu p15
   let p23:=nn (fun hu=>k30 hu p21 p22)
   let p24:=fun hu=>k208 p23 hu
   let p25:=fun hu=>k336 hu p9
   let p26:=nn (fun hu=>k33 p25 a5 hu)
   let p27:=fun hu=>k287 p26 hu
   k480 p17 p24 p27
  have k495:c 18 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k486 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k423 hu a1
   let p2:=fun hu=>k492 hu p1 a2 a4
   k31 p0 p2 a0
  have k496:c 37 ≠ 1 → c 48 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k494 hu a0 a1 a2 a3 a4 a5)
   let p1:=nn (fun hu=>k493 p0 hu a0 a1 a5)
   let p2:=nn (fun hu=>k495 hu a2 a3 a4 a5)
   let p3:=fun hu=>k228 p2 hu
   let p4:=nn (fun hu=>k59 hu a0 p3)
   k324 p1 p4
  have k497:c 17 = 1 → c 13 ≠ 2 → c 52 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=fun hu=>k304 a0 hu
   let p2:=nn (fun hu=>k85 hu p1 a2)
   let p3:=fun hu=>k164 hu p2
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k64 p3 p4 hu)
   let p6:=fun hu=>k160 p5 hu
   let p7:=nn (fun hu=>k82 hu p0 p6)
   let p8:=fun hu=>k276 hu p7
   let p9:=nn (fun hu=>k24 p8 hu a1)
   let p10:=nn (fun hu=>k483 a0 hu p8 a2 a3 a4)
   k179 p9 p10
  have k498:c 48 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k495 hu a1 a2 a3 a4)
   let p1:=fun hu=>k237 hu p0
   let p2:=fun hu=>k497 hu p1 a1 a3 a4
   let p3:=fun hu=>k114 hu p0
   let p4:=nn (fun hu=>k30 hu p2 p3)
   let p5:=nn (fun hu=>k496 hu a0 a1 a2 a3 a4)
   let p6:=fun hu=>k257 p5 hu
   let p7:=nn (fun hu=>k80 hu p6 a0)
   k259 p4 p7
  have k499:c 40 ≠ 0 → c 7 ≠ 2 → c 7 ≠ 1 → c 57 ≠ 2 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k14 hu a2 a1)
   let p1:=fun hu=>k100 p0 hu
   let p2:=fun hu=>k110 hu a4
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k225 p3 hu
   let p5:=fun hu=>k96 a4 hu
   let p6:=fun hu=>k490 hu p4 p5
   let p7:=nn (fun hu=>k65 a0 hu p6)
   let p8:=fun hu=>k343 p7 hu
   let p9:=nn (fun hu=>k94 hu p8 a3)
   let p10:=fun hu=>k292 hu p9
   let p11:=nn (fun hu=>k491 a1 a0 hu a2 a4)
   let p12:=fun hu=>k325 hu p11
   let p13:=fun hu=>k421 hu p6
   let p14:=fun hu=>k116 p7 hu
   let p15:=nn (fun hu=>k84 p13 p14 hu)
   let p16:=fun hu=>k167 hu p15
   k53 p10 p12 p16
  have k500:c 52 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k498 hu a0 a1 a2 a3)
   let p1:=fun hu=>k141 hu p0
   let p2:=fun hu=>k423 hu a0
   let p3:=nn (fun hu=>k499 hu p1 p2 a1 a3)
   let p4:=fun hu=>k342 p3 hu
   let p5:=nn (fun hu=>k94 p4 hu a1)
   let p6:=fun hu=>k219 hu p5
   let p7:=fun hu=>k309 hu p3
   let p8:=fun hu=>k96 a3 hu
   let p9:=nn (fun hu=>k43 p7 p8 hu)
   let p10:=fun hu=>k135 p9 hu
   let p11:=nn (fun hu=>k54 hu p6 p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=nn (fun hu=>k495 hu a0 a1 a2 a3)
   let p14:=fun hu=>k237 hu p13
   let p15:=nn (fun hu=>k24 p12 hu p14)
   let p16:=fun hu=>k497 hu p14 a0 a2 a3
   let p17:=fun hu=>k114 hu p13
   let p18:=nn (fun hu=>k30 hu p16 p17)
   let p19:=fun hu=>k208 p18 hu
   let p20:=fun hu=>k336 hu p11
   let p21:=nn (fun hu=>k33 p20 a2 hu)
   let p22:=fun hu=>k287 p21 hu
   k480 p15 p19 p22
  have k501:c 40 = 0 → c 49 ≠ 0 → c 17 ≠ 2 → c 57 ≠ 2 → c 21 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=nn (fun hu=>k94 p0 hu a3)
   let p2:=fun hu=>k104 hu p1
   let p3:=fun hu=>k219 hu p1
   let p4:=fun hu=>k309 hu a0
   let p5:=nn (fun hu=>k43 p4 a5 hu)
   let p6:=fun hu=>k135 p5 hu
   let p7:=nn (fun hu=>k54 hu p3 p6)
   let p8:=fun hu=>k178 hu p7
   let p9:=fun hu=>k336 hu p7
   let p10:=nn (fun hu=>k33 p9 a4 hu)
   let p11:=fun hu=>k287 p10 hu
   let p12:=fun hu=>k480 hu a1 p11
   let p13:=nn (fun hu=>k24 p8 p12 hu)
   let p14:=fun hu=>k237 p13 hu
   let p15:=nn (fun hu=>k31 hu p2 p14)
   let p16:=fun hu=>k112 hu p15
   let p17:=fun hu=>k278 p13 hu
   let p18:=nn (fun hu=>k82 a1 hu p17)
   let p19:=fun hu=>k209 hu p18
   k30 p16 p19 a2
  have k502:c 57 ≠ 2 → c 21 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k500 hu a0 a1 a2)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k64 hu p0 p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k305 hu p1
   let p6:=fun hu=>k96 a2 hu
   let p7:=fun hu=>k501 hu p4 p5 a0 a1 p6
   let p8:=fun hu=>k390 hu
   let p9:=fun hu=>k138 hu p1
   let p10:=nn (fun hu=>k499 p7 p9 hu a0 a2)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k23 p8 p11 hu)
   let p13:=fun hu=>k243 p12 hu
   let p14:=fun hu=>k490 hu p13 p6
   let p15:=nn (fun hu=>k65 p7 hu p14)
   let p16:=fun hu=>k343 p15 hu
   let p17:=nn (fun hu=>k94 hu p16 a0)
   let p18:=fun hu=>k103 hu p17
   let p19:=fun hu=>k292 hu p17
   let p20:=fun hu=>k421 hu p14
   let p21:=fun hu=>k116 p15 hu
   let p22:=nn (fun hu=>k84 p20 p21 hu)
   let p23:=fun hu=>k167 hu p22
   let p24:=nn (fun hu=>k53 p19 hu p23)
   let p25:=fun hu=>k325 p24 hu
   let p26:=fun hu=>k394 hu
   let p27:=fun hu=>k289 hu p22
   let p28:=nn (fun hu=>k42 hu p26 p27)
   let p29:=fun hu=>k196 hu p28
   let p30:=nn (fun hu=>k401 a2 hu p25 p29 p9 p23)
   let p31:=fun hu=>k259 hu p30
   let p32:=nn (fun hu=>k30 p31 hu p5)
   let p33:=fun hu=>k113 p32 hu
   let p34:=fun hu=>k256 hu p30
   let p35:=nn (fun hu=>k59 p34 p25 hu)
   let p36:=fun hu=>k228 hu p35
   k31 p18 p33 p36
  have k503:c 52 = 2 → c 29 ≠ 2 → c 43 ≠ 0 → c 10 ≠ 2 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k29 hu a5
   let p1:=fun hu=>k240 a4 hu
   let p2:=fun hu=>k234 a5 hu
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k205 hu p3
   let p5:=fun hu=>k368 a4 hu
   let p6:=nn (fun hu=>k406 a5 hu a2 a1)
   let p7:=fun hu=>k377 p6 hu
   let p8:=nn (fun hu=>k502 hu p7 a4)
   let p9:=fun hu=>k431 hu p8
   let p10:=fun hu=>k163 a5 hu
   let p11:=nn (fun hu=>k482 a0 hu p8 a4)
   k408 p0 p4 a2 p5 p9 a0 p10 a3 a1 p11 p8
  have k504:c 29 ≠ 2 → c 43 ≠ 0 → c 10 ≠ 2 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 a3 hu
   let p1:=fun hu=>k503 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k38 a3 hu
   let p3:=nn (fun hu=>k406 a4 hu a1 a0)
   let p4:=fun hu=>k377 p3 hu
   let p5:=nn (fun hu=>k502 hu p4 a3)
   let p6:=fun hu=>k465 hu p0 p1 p2 p5
   let p7:=fun hu=>k423 hu p1
   let p8:=nn (fun hu=>k434 a3 hu p6 p7 p5)
   let p9:=fun hu=>k227 hu p8
   let p10:=fun hu=>k105 hu p5
   let p11:=nn (fun hu=>k31 hu p9 p10)
   let p12:=fun hu=>k112 hu p11
   let p13:=fun hu=>k110 hu a3
   let p14:=fun hu=>k433 hu p13 p6
   let p15:=nn (fun hu=>k14 hu p7 p14)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k85 p16 hu p1)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k325 hu p8
   let p20:=fun hu=>k60 hu p8
   let p21:=nn (fun hu=>k485 p14 hu p19 p20 p7 a3)
   let p22:=fun hu=>k261 hu p21
   k30 p12 p18 p22
  have k505:c 29 = 2 → c 28 ≠ 1 → c 46 ≠ 2 → c 10 ≠ 2 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k89 a4 hu p0)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k76 hu p2 a2)
   let p4:=fun hu=>k382 hu p3
   let p5:=fun hu=>k216 a5 hu
   let p6:=fun hu=>k283 a0 hu
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=nn (fun hu=>k479 p7 a1 hu a5 a6 a3)
   let p9:=fun hu=>k330 hu p8
   k46 p4 a1 p9
  have k506:c 29 ≠ 2 → c 2 ≠ 1 → c 10 ≠ 2 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k504 a0 hu a2 a4 a5)
   let p1:=fun hu=>k127 hu p0
   let p2:=nn (fun hu=>k49 p1 hu a0)
   let p3:=fun hu=>k302 p2 hu
   let p4:=fun hu=>k298 hu p0
   let p5:=nn (fun hu=>k5 p4 a1 hu)
   let p6:=fun hu=>k353 p5 hu
   k89 a3 p3 p6
  have k507:c 46 ≠ 2 → c 10 = 1 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 a3 hu
   let p1:=fun hu=>k234 a4 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k38 a3 hu
   let p4:=fun hu=>k452 hu p2 p3 a0
   let p5:=fun hu=>k375 a4 hu
   let p6:=fun hu=>k21 a1 hu
   let p7:=fun hu=>k254 a1 hu
   let p8:=fun hu=>k475 p4 hu p5 p6 p7
   let p9:=nn (fun hu=>k506 hu p8 p6 a2 a3 a4)
   let p10:=nn (fun hu=>k505 p9 hu a0 p6 a2 a3 a4)
   let p11:=fun hu=>k216 a3 hu
   let p12:=fun hu=>k283 p9 hu
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k319 p13 hu
   let p15:=fun hu=>k108 a4 hu
   k476 p10 p14 p15 p11 p6
  have k508:c 10 = 1 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a2 hu
   let p1:=fun hu=>k234 a3 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k507 hu a0 a1 a2 a3)
   let p5:=fun hu=>k172 hu p4
   let p6:=nn (fun hu=>k40 p3 hu p5)
   let p7:=fun hu=>k191 p6 hu
   let p8:=fun hu=>k163 a3 hu
   let p9:=nn (fun hu=>k83 hu p7 p8)
   let p10:=fun hu=>k118 hu p9
   let p11:=fun hu=>k384 hu p4
   let p12:=nn (fun hu=>k46 p10 hu p11)
   let p13:=fun hu=>k216 a2 hu
   let p14:=fun hu=>k246 p4 hu
   let p15:=nn (fun hu=>k89 a1 hu p14)
   let p16:=fun hu=>k352 hu p15
   let p17:=fun hu=>k21 a0 hu
   let p18:=nn (fun hu=>k506 hu p16 p17 a1 a2 a3)
   let p19:=fun hu=>k283 p18 hu
   let p20:=nn (fun hu=>k51 hu p13 p19)
   let p21:=fun hu=>k319 p20 hu
   let p22:=fun hu=>k108 a3 hu
   k476 p12 p21 p22 p13 p17
  have k509:c 10 ≠ 2 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k508 hu a1 a2 a3
   let p1:=nn (fun hu=>k19 hu p0 a0)
   let p2:=fun hu=>k332 p1 hu
   let p3:=fun hu=>k216 a2 hu
   let p4:=nn (fun hu=>k51 p2 p3 hu)
   let p5:=fun hu=>k283 hu p4
   let p6:=nn (fun hu=>k506 p5 hu a0 a1 a2 a3)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k368 a2 hu
   let p9:=fun hu=>k7 p6 hu
   let p10:=nn (fun hu=>k458 hu p7 p1 p8 p9)
   let p11:=fun hu=>k240 a2 hu
   let p12:=fun hu=>k234 a3 hu
   let p13:=nn (fun hu=>k58 hu p11 p12)
   let p14:=fun hu=>k38 a2 hu
   let p15:=fun hu=>k352 p6 hu
   let p16:=nn (fun hu=>k89 a1 p15 hu)
   let p17:=fun hu=>k246 hu p16
   k452 p10 p13 p14 p17
  have k510:c 29 ≠ 2 → c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 a2 hu
   let p1:=nn (fun hu=>k509 hu a1 a2 a3)
   let p2:=fun hu=>k334 p1 hu
   let p3:=nn (fun hu=>k51 hu p0 p2)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k49 p4 hu a0)
   let p6:=fun hu=>k365 hu p5
   let p7:=fun hu=>k368 a2 hu
   let p8:=fun hu=>k240 a2 hu
   let p9:=fun hu=>k38 a2 hu
   let p10:=fun hu=>k231 p1 hu
   let p11:=fun hu=>k302 p5 hu
   let p12:=nn (fun hu=>k89 a1 p11 hu)
   let p13:=fun hu=>k353 hu p12
   let p14:=fun hu=>k246 hu p12
   let p15:=fun hu=>k123 hu p12
   k453 a3 p6 p7 p8 p0 p9 p10 p13 a0 p14 p15
  have k511:c 11 = 1 → c 2 ≠ 1 → c 14 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=nn (fun hu=>k56 hu p0 a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k266 a0 hu
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k214 hu p4
   k5 p2 a1 p5
  have k512:c 55 ≠ 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k240 a1 hu
   let p1:=fun hu=>k234 a2 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k510 hu a0 a1 a2)
   let p5:=fun hu=>k303 p4 hu
   let p6:=nn (fun hu=>k89 a0 hu p5)
   let p7:=fun hu=>k352 hu p6
   let p8:=fun hu=>k368 a1 hu
   let p9:=nn (fun hu=>k509 hu a0 a1 a2)
   let p10:=fun hu=>k255 p9 hu
   let p11:=nn (fun hu=>k71 hu p8 p10)
   let p12:=fun hu=>k187 hu p11
   let p13:=fun hu=>k375 a2 hu
   let p14:=fun hu=>k511 hu p7 p12 p13
   let p15:=fun hu=>k186 p9 hu
   let p16:=nn (fun hu=>k22 hu p14 p15)
   let p17:=fun hu=>k124 p16 hu
   let p18:=fun hu=>k318 a2 hu
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k346 p19 hu
   let p21:=fun hu=>k231 p9 hu
   let p22:=nn (fun hu=>k87 hu p20 p21)
   let p23:=fun hu=>k361 hu p22
   let p24:=fun hu=>k108 a2 hu
   let p25:=nn (fun hu=>k39 p23 hu p24)
   let p26:=fun hu=>k152 p25 hu
   let p27:=fun hu=>k216 a1 hu
   let p28:=fun hu=>k283 p4 hu
   let p29:=nn (fun hu=>k51 hu p27 p28)
   let p30:=fun hu=>k319 p29 hu
   let p31:=fun hu=>k122 hu p6
   let p32:=nn (fun hu=>k74 p30 p31 hu)
   let p33:=fun hu=>k330 hu p32
   let p34:=nn (fun hu=>k46 hu p26 p33)
   let p35:=fun hu=>k118 p34 hu
   let p36:=fun hu=>k163 a2 hu
   let p37:=nn (fun hu=>k83 p35 hu p36)
   let p38:=fun hu=>k191 hu p37
   let p39:=fun hu=>k382 p34 hu
   let p40:=fun hu=>k245 hu p6
   let p41:=nn (fun hu=>k76 p39 p40 hu)
   let p42:=fun hu=>k172 hu p41
   k40 p3 p38 p42
  have k513:c 11 ≠ 1 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a1 a2)
   let p1:=nn (fun hu=>k478 p0 a0 hu a1 a2)
   let p2:=fun hu=>k121 hu p0
   let p3:=fun hu=>k108 a2 hu
   let p4:=fun hu=>k216 a1 hu
   let p5:=nn (fun hu=>k476 p1 p2 p3 p4 hu)
   let p6:=fun hu=>k186 p5 hu
   let p7:=nn (fun hu=>k22 hu a0 p6)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k152 hu p1
   let p10:=nn (fun hu=>k39 hu p9 p3)
   let p11:=fun hu=>k361 p10 hu
   let p12:=fun hu=>k231 p5 hu
   let p13:=nn (fun hu=>k87 p11 hu p12)
   let p14:=fun hu=>k346 hu p13
   let p15:=fun hu=>k318 a2 hu
   k45 p8 p14 p15
  have k514:c 14 = 0 → c 22 = 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a1 a2)
   let p1:=fun hu=>k121 hu p0
   let p2:=fun hu=>k108 a2 hu
   let p3:=fun hu=>k216 a1 hu
   let p4:=fun hu=>k187 a0 hu
   let p5:=fun hu=>k368 a1 hu
   let p6:=nn (fun hu=>k71 p4 p5 hu)
   let p7:=fun hu=>k255 hu p6
   let p8:=fun hu=>k476 hu p1 p2 p3 p7
   let p9:=fun hu=>k240 a1 hu
   let p10:=fun hu=>k234 a2 hu
   let p11:=nn (fun hu=>k58 hu p9 p10)
   let p12:=fun hu=>k38 a1 hu
   let p13:=nn (fun hu=>k452 a0 p11 p12 hu)
   let p14:=fun hu=>k384 hu p13
   let p15:=nn (fun hu=>k46 hu p8 p14)
   let p16:=nn (fun hu=>k417 p11 hu p4 p12)
   let p17:=fun hu=>k191 p16 hu
   let p18:=fun hu=>k163 a2 hu
   let p19:=nn (fun hu=>k83 hu p17 p18)
   k118 p15 p19
  have k515:c 22 = 1 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k513 hu a0 a1)
   let p1:=fun hu=>k125 p0 hu
   let p2:=fun hu=>k318 a1 hu
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k345 p3 hu
   let p5:=fun hu=>k368 a0 hu
   let p6:=fun hu=>k514 hu a0 a1
   let p7:=nn (fun hu=>k397 p0 p5 p6 hu)
   let p8:=fun hu=>k231 p7 hu
   let p9:=nn (fun hu=>k87 p4 hu p8)
   let p10:=fun hu=>k362 hu p9
   let p11:=fun hu=>k108 a1 hu
   let p12:=nn (fun hu=>k39 hu p10 p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=nn (fun hu=>k512 hu a0 a1)
   let p15:=fun hu=>k244 hu p14
   let p16:=fun hu=>k266 p0 hu
   let p17:=nn (fun hu=>k25 p6 p16 hu)
   let p18:=fun hu=>k270 p17 hu
   let p19:=nn (fun hu=>k76 p15 hu p18)
   let p20:=fun hu=>k383 hu p19
   let p21:=fun hu=>k20 hu p7
   let p22:=fun hu=>k216 a0 hu
   let p23:=nn (fun hu=>k455 p9 p21 p22 hu)
   let p24:=fun hu=>k330 hu p23
   k46 p13 p20 p24
  have k516:c 10 = 2 → c 31 ≠ 1 → c 46 ≠ 2 → c 54 ≠ 0 → c 55 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k87 a3 hu p0)
   let p2:=fun hu=>k20 hu a0
   let p3:=nn (fun hu=>k455 p1 p2 a1 hu)
   let p4:=fun hu=>k123 p3 hu
   let p5:=nn (fun hu=>k89 hu a4 p4)
   let p6:=fun hu=>k244 hu p5
   let p7:=fun hu=>k362 hu p1
   let p8:=nn (fun hu=>k39 hu p7 a5)
   let p9:=fun hu=>k151 p8 hu
   let p10:=fun hu=>k330 hu p3
   let p11:=nn (fun hu=>k46 p9 hu p10)
   let p12:=fun hu=>k383 p11 hu
   k76 p6 p12 a2
  have k517:c 17 = 1 → c 18 ≠ 2 → c 38 ≠ 2 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k370 hu a5
   let p1:=fun hu=>k260 a0 hu
   let p2:=fun hu=>k304 a0 hu
   let p3:=nn (fun hu=>k85 hu p2 a4)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k423 hu a4
   let p6:=nn (fun hu=>k14 p4 p5 hu)
   let p7:=fun hu=>k141 p6 hu
   let p8:=nn (fun hu=>k80 hu p1 p7)
   let p9:=fun hu=>k379 hu p8
   let p10:=fun hu=>k109 hu a5
   let p11:=fun hu=>k102 p6 hu
   let p12:=nn (fun hu=>k32 p10 hu p11)
   let p13:=fun hu=>k144 p12 hu
   let p14:=nn (fun hu=>k79 p9 p13 hu)
   let p15:=fun hu=>k204 hu p14
   let p16:=nn (fun hu=>k9 p0 hu p15)
   let p17:=fun hu=>k176 hu p16
   let p18:=fun hu=>k314 p16 hu
   let p19:=nn (fun hu=>k62 hu p18 a2)
   let p20:=fun hu=>k248 hu p19
   let p21:=fun hu=>k387 hu
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k158 hu p22
   let p24:=nn (fun hu=>k3 hu p17 p23)
   let p25:=fun hu=>k355 p24 hu
   let p26:=fun hu=>k195 hu p14
   let p27:=nn (fun hu=>k11 p25 hu p26)
   let p28:=fun hu=>k131 hu p27
   let p29:=fun hu=>k400 hu p23 p25
   let p30:=nn (fun hu=>k8 hu p28 p29)
   let p31:=fun hu=>k146 p30 hu
   let p32:=fun hu=>k113 a0 hu
   let p33:=nn (fun hu=>k31 hu p32 a1)
   let p34:=fun hu=>k103 p33 hu
   let p35:=nn (fun hu=>k94 p34 hu a3)
   let p36:=fun hu=>k293 hu p35
   let p37:=fun hu=>k226 p33 hu
   let p38:=fun hu=>k263 p27 hu
   let p39:=nn (fun hu=>k59 p37 p38 hu)
   let p40:=fun hu=>k326 hu p39
   k53 p31 p36 p40
  have k518:c 4 = 1 → c 1 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k387 hu
   let p4:=fun hu=>k176 hu a0
   let p5:=nn (fun hu=>k3 a1 p4 hu)
   let p6:=fun hu=>k158 p5 hu
   k10 p2 p3 p6
  have k519:c 17 = 0 → c 18 ≠ 2 → c 21 = 2 → c 57 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k95 a4 hu
   let p2:=fun hu=>k112 a0 hu
   let p3:=nn (fun hu=>k31 p2 hu a1)
   let p4:=fun hu=>k104 p3 hu
   let p5:=nn (fun hu=>k94 hu p4 a3)
   let p6:=fun hu=>k218 hu p5
   let p7:=fun hu=>k338 a2 hu
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k134 hu p8
   let p10:=nn (fun hu=>k43 p1 p9 hu)
   let p11:=fun hu=>k311 p10 hu
   let p12:=fun hu=>k421 hu p11
   let p13:=fun hu=>k342 hu p5
   let p14:=nn (fun hu=>k65 p13 hu p11)
   let p15:=fun hu=>k116 p14 hu
   let p16:=nn (fun hu=>k84 p12 p15 hu)
   let p17:=fun hu=>k289 hu p16
   let p18:=nn (fun hu=>k42 hu p0 p17)
   let p19:=fun hu=>k196 hu p18
   let p20:=fun hu=>k292 hu p5
   let p21:=fun hu=>k167 hu p16
   let p22:=nn (fun hu=>k53 p20 hu p21)
   let p23:=fun hu=>k147 hu p22
   let p24:=nn (fun hu=>k8 p19 p23 hu)
   let p25:=fun hu=>k370 hu a4
   let p26:=fun hu=>k388 hu
   let p27:=fun hu=>k291 p24 hu
   let p28:=nn (fun hu=>k27 hu p26 p27)
   let p29:=fun hu=>k221 hu p28
   let p30:=fun hu=>k183 a2 hu
   let p31:=fun hu=>k518 hu p29 p30
   let p32:=nn (fun hu=>k9 p25 p31 hu)
   let p33:=fun hu=>k177 hu p32
   let p34:=nn (fun hu=>k400 p24 p33 hu)
   let p35:=fun hu=>k193 p34 hu
   let p36:=fun hu=>k259 a0 hu
   let p37:=fun hu=>k227 p3 hu
   let p38:=fun hu=>k399 hu p31 p37 p19 p21
   let p39:=nn (fun hu=>k80 p36 hu p38)
   let p40:=fun hu=>k380 hu p39
   let p41:=fun hu=>k204 p32 hu
   k79 p35 p40 p41
  have k520:c 57 = 0 → c 3 ≠ 0 → c 4 = 2 → c 48 ≠ 2 → c 33 ≠ 2 → c 7 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k218 hu a0
   let p2:=nn (fun hu=>k54 p1 hu a4)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k43 a6 p3 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=fun hu=>k421 hu p5
   let p7:=fun hu=>k342 hu a0
   let p8:=nn (fun hu=>k65 p7 hu p5)
   let p9:=fun hu=>k116 p8 hu
   let p10:=nn (fun hu=>k84 p6 p9 hu)
   let p11:=fun hu=>k167 hu p10
   let p12:=nn (fun hu=>k53 p0 hu p11)
   let p13:=fun hu=>k147 hu p12
   let p14:=nn (fun hu=>k8 a1 p13 hu)
   let p15:=fun hu=>k177 hu a2
   let p16:=nn (fun hu=>k400 p14 p15 hu)
   let p17:=fun hu=>k193 p16 hu
   let p18:=fun hu=>k204 a2 hu
   let p19:=nn (fun hu=>k79 p17 hu p18)
   let p20:=fun hu=>k144 hu p19
   let p21:=fun hu=>k200 p4 hu
   let p22:=fun hu=>k433 hu p20 p21
   let p23:=nn (fun hu=>k14 hu a5 p22)
   let p24:=fun hu=>k380 p19 hu
   let p25:=nn (fun hu=>k80 hu p24 a3)
   k139 p23 p25
  have k521:c 48 = 0 → c 47 ≠ 2 → c 7 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k379 hu a0
   let p1:=nn (fun hu=>k79 p0 hu a1)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k14 p3 a2 hu)
   let p5:=fun hu=>k102 p4 hu
   k32 a3 p2 p5
  have k522:c 57 = 0 → c 4 = 2 → c 48 ≠ 2 → c 33 ≠ 2 → c 7 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 hu a0
   let p1:=fun hu=>k218 hu a0
   let p2:=nn (fun hu=>k54 p1 hu a3)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k43 a5 p3 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=nn (fun hu=>k65 p0 hu p5)
   let p7:=fun hu=>k421 hu p5
   let p8:=nn (fun hu=>k520 a0 hu a1 a2 a3 a4 a5)
   let p9:=fun hu=>k196 p8 hu
   let p10:=fun hu=>k394 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k289 p11 hu
   let p13:=nn (fun hu=>k84 p7 hu p12)
   k116 p6 p13
  have k523:c 4 = 2 → c 48 ≠ 2 → c 18 ≠ 2 → c 33 ≠ 2 → c 57 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k95 a6 hu
   let p1:=fun hu=>k522 hu a0 a1 a3 a5 p0
   let p2:=nn (fun hu=>k94 p1 hu a4)
   let p3:=fun hu=>k293 hu p2
   let p4:=fun hu=>k104 hu p2
   let p5:=nn (fun hu=>k31 hu p4 a2)
   let p6:=fun hu=>k226 p5 hu
   let p7:=fun hu=>k204 a0 hu
   let p8:=fun hu=>k109 hu a6
   let p9:=fun hu=>k521 hu p7 a5 p8
   let p10:=nn (fun hu=>k80 p9 hu a1)
   let p11:=fun hu=>k257 hu p10
   let p12:=nn (fun hu=>k59 p6 p11 hu)
   let p13:=fun hu=>k326 hu p12
   let p14:=nn (fun hu=>k53 hu p3 p13)
   let p15:=fun hu=>k146 hu p14
   let p16:=fun hu=>k380 hu p10
   let p17:=nn (fun hu=>k79 hu p16 p7)
   let p18:=fun hu=>k193 hu p17
   let p19:=fun hu=>k264 hu p12
   let p20:=nn (fun hu=>k11 p18 hu p19)
   let p21:=fun hu=>k131 hu p20
   let p22:=fun hu=>k177 hu a0
   let p23:=fun hu=>k400 hu p22 p18
   k8 p15 p21 p23
  have k524:c 3 = 1 → c 6 ≠ 0 → c 48 ≠ 2 → c 18 ≠ 2 → c 33 ≠ 2 → c 57 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=nn (fun hu=>k11 a1 p0 hu)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k109 hu a7
   let p4:=fun hu=>k521 hu p2 a6 p3
   let p5:=nn (fun hu=>k80 p4 hu a2)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k264 p1 hu
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k226 hu p8
   let p10:=nn (fun hu=>k31 p9 hu a3)
   let p11:=fun hu=>k104 p10 hu
   let p12:=nn (fun hu=>k94 hu p11 a5)
   let p13:=fun hu=>k342 hu p12
   let p14:=fun hu=>k95 a7 hu
   let p15:=fun hu=>k218 hu p12
   let p16:=nn (fun hu=>k54 p15 hu a4)
   let p17:=fun hu=>k134 hu p16
   let p18:=nn (fun hu=>k43 p14 p17 hu)
   let p19:=fun hu=>k311 p18 hu
   let p20:=nn (fun hu=>k65 p13 hu p19)
   let p21:=fun hu=>k421 hu p19
   let p22:=fun hu=>k324 hu p8
   let p23:=fun hu=>k147 a0 hu
   let p24:=nn (fun hu=>k53 p22 p23 hu)
   let p25:=fun hu=>k167 p24 hu
   let p26:=nn (fun hu=>k84 p21 hu p25)
   k116 p20 p26
  have k525:c 57 = 0 → c 51 ≠ 2 → c 33 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu a0
   let p1:=fun hu=>k218 hu a0
   let p2:=nn (fun hu=>k54 p1 hu a2)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k43 a3 p3 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=nn (fun hu=>k65 p0 hu p5)
   let p7:=fun hu=>k421 hu p5
   let p8:=nn (fun hu=>k84 p7 hu a1)
   k116 p6 p8
  have k526:c 18 ≠ 2 → c 21 = 2 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k370 hu a4
   let p1:=fun hu=>k519 hu a0 a1 a2 a4
   let p2:=fun hu=>k183 a1 hu
   let p3:=fun hu=>k517 hu a0 p2 a2 a3 a4
   let p4:=nn (fun hu=>k30 p1 p3 hu)
   let p5:=fun hu=>k261 p4 hu
   let p6:=fun hu=>k338 a1 hu
   let p7:=fun hu=>k423 hu a3
   let p8:=fun hu=>k523 hu p5 a0 p6 a2 p7 a4
   let p9:=nn (fun hu=>k9 p0 hu p8)
   let p10:=nn (fun hu=>k518 p9 hu p2)
   let p11:=fun hu=>k355 p10 hu
   let p12:=fun hu=>k524 hu p11 p5 a0 p6 a2 p7 a4
   let p13:=fun hu=>k4 p10 hu
   let p14:=fun hu=>k400 hu p13 p11
   let p15:=nn (fun hu=>k8 hu p12 p14)
   let p16:=fun hu=>k196 p15 hu
   let p17:=fun hu=>k394 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k289 p18 hu
   let p20:=fun hu=>k95 a4 hu
   let p21:=fun hu=>k525 hu p19 p6 p20
   let p22:=nn (fun hu=>k94 p21 hu a2)
   let p23:=fun hu=>k104 hu p22
   let p24:=nn (fun hu=>k31 hu p23 a0)
   let p25:=fun hu=>k226 p24 hu
   let p26:=fun hu=>k146 p15 hu
   let p27:=fun hu=>k293 hu p22
   let p28:=nn (fun hu=>k53 p26 p27 hu)
   let p29:=fun hu=>k326 p28 hu
   let p30:=nn (fun hu=>k59 p25 hu p29)
   let p31:=fun hu=>k257 p30 hu
   let p32:=nn (fun hu=>k80 hu p31 p5)
   let p33:=fun hu=>k263 hu p30
   let p34:=nn (fun hu=>k11 p11 p33 hu)
   let p35:=fun hu=>k195 p34 hu
   let p36:=fun hu=>k109 hu a4
   k521 p32 p35 p7 p36
  have k527:c 48 = 0 → c 37 ≠ 2 → c 38 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k370 hu a4
   let p1:=fun hu=>k109 hu a4
   let p2:=nn (fun hu=>k521 a0 hu a3 p1)
   let p3:=fun hu=>k204 hu p2
   let p4:=nn (fun hu=>k9 p0 hu p3)
   let p5:=fun hu=>k256 hu a0
   let p6:=nn (fun hu=>k59 p5 hu a1)
   let p7:=fun hu=>k263 hu p6
   let p8:=fun hu=>k195 hu p2
   let p9:=nn (fun hu=>k11 hu p7 p8)
   let p10:=fun hu=>k355 hu p9
   k518 p4 p10 a2
  have k528:c 48 ≠ 2 → c 13 ≠ 2 → c 37 ≠ 2 → c 17 ≠ 2 → c 33 ≠ 2 → c 56 ≠ 2 → c 38 ≠ 2 → c 57 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k527 hu a2 a6 a8 a9
   let p2:=nn (fun hu=>k80 p1 hu a0)
   let p3:=fun hu=>k260 hu p2
   let p4:=nn (fun hu=>k30 hu p3 a3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k480 hu p5 a5
   let p7:=nn (fun hu=>k24 hu p6 a1)
   let p8:=fun hu=>k178 p7 hu
   let p9:=nn (fun hu=>k54 p8 hu a4)
   let p10:=fun hu=>k219 p9 hu
   let p11:=nn (fun hu=>k94 hu p10 a7)
   let p12:=fun hu=>k95 a9 hu
   let p13:=nn (fun hu=>k525 p11 hu a4 p12)
   let p14:=fun hu=>k289 hu p13
   let p15:=nn (fun hu=>k42 hu p0 p14)
   let p16:=fun hu=>k196 hu p15
   let p17:=fun hu=>k257 hu p2
   let p18:=nn (fun hu=>k59 hu p17 a2)
   let p19:=fun hu=>k324 hu p18
   let p20:=fun hu=>k167 hu p13
   let p21:=nn (fun hu=>k53 p19 hu p20)
   let p22:=fun hu=>k147 hu p21
   let p23:=fun hu=>k370 hu a9
   let p24:=fun hu=>k522 p11 hu a0 a4 a8 p12
   let p25:=nn (fun hu=>k9 p23 hu p24)
   let p26:=nn (fun hu=>k518 p25 hu a6)
   let p27:=fun hu=>k4 p26 hu
   let p28:=fun hu=>k262 hu p18
   let p29:=fun hu=>k400 hu p27 p28
   k8 p16 p22 p29
  have k529:c 21 = 2 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k423 hu a2
   let p2:=nn (fun hu=>k526 hu a0 a1 a2 a3)
   let p3:=fun hu=>k237 hu p2
   let p4:=fun hu=>k228 p2 hu
   let p5:=fun hu=>k114 hu p2
   let p6:=fun hu=>k338 a0 hu
   let p7:=fun hu=>k287 a0 hu
   let p8:=fun hu=>k183 a0 hu
   let p9:=nn (fun hu=>k528 hu p3 p4 p5 p6 p7 p8 a1 p1 a3)
   let p10:=fun hu=>k141 hu p9
   let p11:=nn (fun hu=>k14 hu p1 p10)
   let p12:=fun hu=>k136 p11 hu
   let p13:=nn (fun hu=>k85 p12 hu a2)
   let p14:=fun hu=>k304 hu p13
   let p15:=nn (fun hu=>k30 hu p14 p5)
   let p16:=fun hu=>k208 p15 hu
   let p17:=fun hu=>k480 hu p16 p7
   let p18:=nn (fun hu=>k24 hu p17 p3)
   let p19:=fun hu=>k178 p18 hu
   let p20:=nn (fun hu=>k54 p19 hu p6)
   let p21:=fun hu=>k219 p20 hu
   let p22:=nn (fun hu=>k94 hu p21 a1)
   let p23:=fun hu=>k95 a3 hu
   let p24:=nn (fun hu=>k525 p22 hu p6 p23)
   let p25:=fun hu=>k289 hu p24
   let p26:=nn (fun hu=>k42 hu p0 p25)
   let p27:=fun hu=>k196 hu p26
   let p28:=fun hu=>k292 hu p22
   let p29:=fun hu=>k167 hu p24
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k147 hu p30
   let p32:=nn (fun hu=>k8 p27 p31 hu)
   let p33:=fun hu=>k325 p30 hu
   let p34:=nn (fun hu=>k399 p9 hu p33 p27 p29)
   let p35:=nn (fun hu=>k518 p34 hu p8)
   let p36:=fun hu=>k4 p35 hu
   let p37:=nn (fun hu=>k59 hu p33 p4)
   let p38:=fun hu=>k262 hu p37
   k400 p32 p36 p38
  have k530:c 56 ≠ 2 → c 13 ≠ 2 → c 49 ≠ 0 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k92 hu a3 a0)
   let p1:=fun hu=>k250 hu p0
   let p2:=fun hu=>k480 hu a2 a0
   k24 p1 p2 a1
  have k531:c 32 = 1 → c 51 ≠ 0 → c 33 ≠ 1 → c 57 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k94 hu p0 a3)
   let p2:=fun hu=>k342 hu p1
   let p3:=fun hu=>k166 a0 hu
   let p4:=nn (fun hu=>k84 a1 p3 hu)
   let p5:=fun hu=>k117 hu p4
   let p6:=nn (fun hu=>k65 p2 hu p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k218 hu p1
   let p9:=nn (fun hu=>k54 p8 a2 hu)
   let p10:=fun hu=>k135 hu p9
   k43 a4 p7 p10
  have k532:c 1 = 2 → c 6 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → c 57 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=nn (fun hu=>k11 a1 hu p0)
   let p2:=fun hu=>k263 p1 hu
   let p3:=nn (fun hu=>k59 hu p2 a2)
   let p4:=fun hu=>k324 hu p3
   let p5:=fun hu=>k388 hu
   let p6:=fun hu=>k222 a0 hu
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k290 hu p7
   let p9:=fun hu=>k131 hu p1
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k53 p4 hu p11)
   let p13:=fun hu=>k394 hu
   let p14:=fun hu=>k197 p10 hu
   let p15:=nn (fun hu=>k42 hu p13 p14)
   let p16:=fun hu=>k288 p15 hu
   k531 p12 p16 a3 a4 a5
  have k533:c 38 = 2 → c 1 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k249 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k315 hu a0
   let p5:=nn (fun hu=>k9 a2 hu p4)
   let p6:=fun hu=>k176 hu p5
   k3 p3 p6 a1
  have k534:c 13 = 2 → c 18 ≠ 0 → c 33 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k54 hu a2 p0)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k237 a0 hu
   let p4:=nn (fun hu=>k31 a1 hu p3)
   let p5:=fun hu=>k104 p4 hu
   k94 p2 p5 a3
  have k535:c 48 = 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 38 ≠ 1 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k423 hu a5
   let p2:=fun hu=>k141 hu a0
   let p3:=nn (fun hu=>k14 hu p1 p2)
   let p4:=fun hu=>k136 p3 hu
   let p5:=nn (fun hu=>k85 p4 hu a5)
   let p6:=fun hu=>k304 hu p5
   let p7:=fun hu=>k261 hu a0
   let p8:=nn (fun hu=>k30 hu p6 p7)
   let p9:=fun hu=>k112 p8 hu
   let p10:=fun hu=>k534 hu p9 a1 a4
   let p11:=fun hu=>k208 p8 hu
   let p12:=nn (fun hu=>k530 hu p10 p11 a2)
   let p13:=fun hu=>k174 hu p12
   let p14:=nn (fun hu=>k2 hu p0 p13)
   let p15:=fun hu=>k296 p14 hu
   let p16:=nn (fun hu=>k62 p15 a3 hu)
   let p17:=fun hu=>k370 hu a6
   let p18:=nn (fun hu=>k533 p16 hu p17)
   let p19:=fun hu=>k258 hu a0
   let p20:=fun hu=>k95 a6 hu
   let p21:=nn (fun hu=>k532 p18 hu p19 a1 a4 p20)
   let p22:=fun hu=>k315 hu p16
   let p23:=nn (fun hu=>k9 p17 hu p22)
   let p24:=fun hu=>k203 p23 hu
   let p25:=fun hu=>k381 hu a0
   let p26:=nn (fun hu=>k79 hu p24 p25)
   k193 p21 p26
  have k536:c 32 = 1 → c 3 ≠ 0 → c 33 ≠ 1 → c 57 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k531 a0 hu a2 a3 a4)
   let p1:=fun hu=>k288 hu p0
   let p2:=fun hu=>k394 hu
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k8 a1 p3 hu)
   let p5:=fun hu=>k197 p4 hu
   k42 p1 p2 p5
  have k537:c 37 ≠ 2 → c 1 = 2 → c 37 ≠ 1 → c 33 ≠ 1 → c 57 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k59 hu a2 a0)
   let p1:=fun hu=>k262 hu p0
   k532 a1 p1 a0 a3 a4 a5
  have k538:c 17 = 0 → c 48 ≠ 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 38 ≠ 1 → c 57 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k112 a0 hu
   let p3:=fun hu=>k534 hu p2 a2 a5
   let p4:=fun hu=>k208 a0 hu
   let p5:=nn (fun hu=>k530 hu p3 p4 a3)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k2 hu p1 p6)
   let p8:=fun hu=>k296 p7 hu
   let p9:=nn (fun hu=>k62 p8 a4 hu)
   let p10:=fun hu=>k370 hu a6
   let p11:=nn (fun hu=>k533 p9 hu p10)
   let p12:=fun hu=>k222 p11 hu
   let p13:=nn (fun hu=>k27 hu p0 p12)
   let p14:=fun hu=>k290 hu p13
   let p15:=fun hu=>k95 a6 hu
   let p16:=fun hu=>k536 hu p14 a2 a5 p15
   let p17:=fun hu=>k259 a0 hu
   let p18:=nn (fun hu=>k80 p17 hu a1)
   let p19:=fun hu=>k257 hu p18
   let p20:=nn (fun hu=>k537 hu p11 p19 a2 a5 p15)
   let p21:=fun hu=>k326 hu p20
   let p22:=nn (fun hu=>k53 hu p16 p21)
   let p23:=fun hu=>k228 hu p20
   let p24:=nn (fun hu=>k31 p2 hu p23)
   let p25:=fun hu=>k104 p24 hu
   let p26:=nn (fun hu=>k94 hu p25 a5)
   k292 p22 p26
  have k539:c 1 = 2 → c 18 ≠ 2 → c 32 ≠ 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k222 a0 hu
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k290 hu p2
   let p4:=fun hu=>k95 a7 hu
   let p5:=fun hu=>k536 hu p3 a3 a5 p4
   let p6:=nn (fun hu=>k53 hu p5 a2)
   let p7:=fun hu=>k292 p6 hu
   let p8:=nn (fun hu=>k94 p7 hu a5)
   let p9:=fun hu=>k104 hu p8
   let p10:=nn (fun hu=>k31 hu p9 a1)
   let p11:=fun hu=>k235 hu p10
   let p12:=fun hu=>k389 hu
   let p13:=fun hu=>k370 hu a7
   let p14:=fun hu=>k177 a0 hu
   let p15:=nn (fun hu=>k9 p13 hu p14)
   let p16:=fun hu=>k4 hu a0
   let p17:=nn (fun hu=>k518 p15 p16 hu)
   let p18:=fun hu=>k297 hu p17
   let p19:=nn (fun hu=>k2 hu p12 p18)
   let p20:=fun hu=>k173 p19 hu
   let p21:=nn (fun hu=>k92 p20 a4 hu)
   let p22:=fun hu=>k252 hu p21
   let p23:=nn (fun hu=>k24 p11 hu p22)
   let p24:=fun hu=>k385 hu
   let p25:=fun hu=>k280 hu p21
   let p26:=nn (fun hu=>k86 hu p24 p25)
   let p27:=fun hu=>k322 hu p26
   k425 p23 a6 p27 a1
  have k540:c 1 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 2 → c 48 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k3 a0 hu a1)
   let p1:=fun hu=>k356 p0 hu
   let p2:=nn (fun hu=>k11 hu p1 a2)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k370 hu a5
   let p5:=fun hu=>k176 p0 hu
   let p6:=nn (fun hu=>k9 p4 p5 hu)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k79 p3 hu p7)
   let p9:=fun hu=>k109 hu a5
   let p10:=fun hu=>k521 hu p7 a4 p9
   let p11:=nn (fun hu=>k80 p10 hu a3)
   k380 p8 p11
  have k541:c 37 = 2 → c 32 ≠ 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 38 ≠ 1 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k228 hu a0
   let p1:=fun hu=>k539 hu p0 a1 a2 a3 a5 a6 a7
   let p2:=fun hu=>k370 hu a7
   let p3:=fun hu=>k533 hu p1 p2
   let p4:=nn (fun hu=>k62 hu a4 p3)
   let p5:=fun hu=>k296 hu p4
   let p6:=fun hu=>k389 hu
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k92 hu a3 p8)
   let p10:=fun hu=>k250 hu p9
   let p11:=fun hu=>k264 hu a0
   let p12:=fun hu=>k258 a0 hu
   let p13:=fun hu=>k423 hu a6
   let p14:=nn (fun hu=>k540 hu p1 p11 p12 p13 a7)
   let p15:=fun hu=>k355 p14 hu
   let p16:=nn (fun hu=>k11 p15 hu p11)
   let p17:=fun hu=>k131 hu p16
   let p18:=fun hu=>k400 hu p1 p15
   let p19:=nn (fun hu=>k8 hu p17 p18)
   let p20:=fun hu=>k146 p19 hu
   let p21:=nn (fun hu=>k53 p20 hu a1)
   let p22:=fun hu=>k293 p21 hu
   let p23:=nn (fun hu=>k94 hu p22 a5)
   let p24:=fun hu=>k103 hu p23
   let p25:=fun hu=>k534 hu p24 a2 a5
   let p26:=nn (fun hu=>k24 p10 hu p25)
   let p27:=nn (fun hu=>k31 p24 hu p0)
   k236 p26 p27
  have k542:c 38 ≠ 2 → c 37 ≠ 2 → c 48 ≠ 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 38 ≠ 1 → c 57 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k62 hu a5 a0)
   let p1:=fun hu=>k296 hu p0
   let p2:=fun hu=>k389 hu
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k92 hu a4 p4)
   let p6:=fun hu=>k250 hu p5
   let p7:=fun hu=>k527 hu a1 a0 a7 a8
   let p8:=nn (fun hu=>k80 p7 hu a2)
   let p9:=fun hu=>k257 hu p8
   let p10:=nn (fun hu=>k59 hu p9 a1)
   let p11:=fun hu=>k226 hu p10
   let p12:=fun hu=>k534 hu p11 a3 a6
   let p13:=nn (fun hu=>k24 p6 hu p12)
   let p14:=fun hu=>k538 hu a2 a3 a4 a5 a6 a8
   let p15:=fun hu=>k260 hu p8
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k114 p16 hu
   let p18:=nn (fun hu=>k31 p11 hu p17)
   k236 p13 p18
  have k543:c 32 ≠ 2 → c 33 ≠ 1 → c 56 ≠ 1 → c 38 ≠ 1 → c 57 ≠ 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k535 hu a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k538 hu p0 a1 a2 a3 a4 a6
   let p2:=fun hu=>k541 hu a0 a1 a2 a3 a4 a5 a6
   let p3:=fun hu=>k423 hu a5
   let p4:=nn (fun hu=>k542 hu p2 p0 a1 a2 a3 a4 p3 a6)
   let p5:=fun hu=>k370 hu a6
   let p6:=nn (fun hu=>k533 p4 hu p5)
   let p7:=nn (fun hu=>k539 p6 hu a0 a1 a2 a4 a5 a6)
   let p8:=fun hu=>k114 hu p7
   let p9:=nn (fun hu=>k30 p1 hu p8)
   let p10:=fun hu=>k304 p9 hu
   let p11:=nn (fun hu=>k85 hu p10 a5)
   let p12:=fun hu=>k164 hu p11
   let p13:=fun hu=>k391 hu
   let p14:=nn (fun hu=>k64 p12 p13 hu)
   let p15:=fun hu=>k385 hu
   let p16:=fun hu=>k389 hu
   let p17:=fun hu=>k297 hu p4
   let p18:=nn (fun hu=>k2 hu p16 p17)
   let p19:=fun hu=>k173 p18 hu
   let p20:=nn (fun hu=>k92 p19 a2 hu)
   let p21:=fun hu=>k280 hu p20
   let p22:=nn (fun hu=>k86 hu p15 p21)
   let p23:=fun hu=>k322 hu p22
   let p24:=fun hu=>k209 p9 hu
   let p25:=nn (fun hu=>k82 p23 p24 hu)
   k160 p14 p25
  have k544:c 17 = 1 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a2)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k391 hu
   let p4:=fun hu=>k209 a0 hu
   let p5:=nn (fun hu=>k82 a1 p4 hu)
   let p6:=fun hu=>k160 hu p5
   k64 p2 p3 p6
  have k545:c 57 ≠ 2 → c 52 ≠ 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k529 hu a0 a1 a3
   let p3:=nn (fun hu=>k33 a2 hu p2)
   let p4:=fun hu=>k337 p3 hu
   let p5:=fun hu=>k286 p3 hu
   let p6:=fun hu=>k182 p3 hu
   let p7:=nn (fun hu=>k543 hu p4 p5 p6 a0 a1 a3)
   let p8:=fun hu=>k326 p7 hu
   let p9:=fun hu=>k535 hu p4 p5 p6 a0 a1 a3
   let p10:=fun hu=>k423 hu a1
   let p11:=nn (fun hu=>k542 hu p8 p9 p4 p5 p6 a0 p10 a3)
   let p12:=fun hu=>k297 hu p11
   let p13:=nn (fun hu=>k2 hu p1 p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=nn (fun hu=>k92 p14 p5 hu)
   let p16:=fun hu=>k280 hu p15
   let p17:=nn (fun hu=>k86 hu p0 p16)
   let p18:=fun hu=>k322 hu p17
   let p19:=fun hu=>k538 hu p9 p4 p5 p6 a0 a3
   let p20:=fun hu=>k544 hu p18 a1
   let p21:=nn (fun hu=>k30 p19 p20 hu)
   let p22:=fun hu=>k114 p21 hu
   let p23:=fun hu=>k425 hu a1 p18 p22
   let p24:=fun hu=>k252 hu p15
   let p25:=nn (fun hu=>k24 hu p23 p24)
   let p26:=fun hu=>k370 hu a3
   let p27:=nn (fun hu=>k533 p11 hu p26)
   let p28:=fun hu=>k95 a3 hu
   let p29:=nn (fun hu=>k537 p8 p27 hu p4 a0 p28)
   let p30:=fun hu=>k227 hu p29
   let p31:=nn (fun hu=>k31 hu p30 p22)
   k235 p25 p31
  have k546:c 1 = 2 → c 38 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k4 hu a0
   let p1:=fun hu=>k518 hu p0 a1
   let p2:=fun hu=>k177 a0 hu
   k9 a2 p1 p2
  have k547:c 6 = 2 → c 48 ≠ 2 → c 3 ≠ 0 → c 32 ≠ 2 → c 7 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k8 a2 hu p0)
   let p2:=fun hu=>k147 p1 hu
   let p3:=nn (fun hu=>k53 hu p2 a3)
   let p4:=fun hu=>k195 a0 hu
   let p5:=fun hu=>k521 hu p4 a4 a5
   let p6:=nn (fun hu=>k80 p5 hu a1)
   let p7:=fun hu=>k257 hu p6
   let p8:=fun hu=>k264 a0 hu
   let p9:=nn (fun hu=>k59 hu p7 p8)
   k324 p3 p9
  have k548:c 1 ≠ 2 → c 6 ≠ 2 → c 48 ≠ 2 → c 3 ≠ 0 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k540 hu a0 a1 a2 a4 a5)
   let p1:=fun hu=>k355 p0 hu
   let p2:=fun hu=>k400 hu a0 p1
   let p3:=nn (fun hu=>k8 a3 hu p2)
   let p4:=nn (fun hu=>k11 p1 hu a1)
   k131 p3 p4
  have k549:c 38 = 2 → c 56 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k173 p2 hu
   let p4:=fun hu=>k183 hu a0
   let p5:=nn (fun hu=>k33 a2 hu p4)
   let p6:=fun hu=>k286 p5 hu
   k92 p3 p6 a1
  have k550:c 48 ≠ 2 → c 1 ≠ 2 → c 3 ≠ 0 → c 32 ≠ 2 → c 7 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k109 hu a5
   let p1:=fun hu=>k547 hu a0 a2 a3 a4 p0
   k548 a1 p1 a0 a2 a4 a5
  have k551:c 52 ≠ 2 → c 21 ≠ 0 → c 22 = 0 → c 45 ≠ 2 → c 24 ≠ 1 → c 31 ≠ 0 → c 44 ≠ 0 → c 2 ≠ 2 → c 35 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k545 hu a0 a1 a2)
   let p1:=fun hu=>k431 hu p0
   let p2:=fun hu=>k370 hu a2
   let p3:=fun hu=>k474 a9 a8 p2 a5 a4 a6 a3 a7 hu p0
   let p4:=fun hu=>k549 hu p3 a1
   let p5:=fun hu=>k546 hu p4 p2
   let p6:=fun hu=>k423 hu a0
   let p7:=fun hu=>k294 hu p0
   let p8:=nn (fun hu=>k550 hu p5 p1 p7 p6 a2)
   let p9:=fun hu=>k141 hu p8
   let p10:=nn (fun hu=>k14 hu p6 p9)
   let p11:=fun hu=>k136 p10 hu
   let p12:=nn (fun hu=>k85 p11 hu a0)
   let p13:=fun hu=>k304 hu p12
   let p14:=fun hu=>k261 hu p8
   let p15:=nn (fun hu=>k30 hu p13 p14)
   let p16:=fun hu=>k112 p15 hu
   let p17:=fun hu=>k105 hu p0
   let p18:=nn (fun hu=>k31 p16 hu p17)
   let p19:=fun hu=>k227 p18 hu
   let p20:=fun hu=>k258 hu p8
   let p21:=nn (fun hu=>k59 hu p19 p20)
   let p22:=fun hu=>k262 hu p21
   let p23:=fun hu=>k400 hu p5 p22
   let p24:=nn (fun hu=>k8 p1 hu p23)
   let p25:=fun hu=>k324 hu p21
   let p26:=nn (fun hu=>k53 p25 hu p7)
   k147 p24 p26
  have k552:c 18 = 0 → c 13 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a2
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k112 hu a0
   let p5:=fun hu=>k305 hu a2
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=fun hu=>k235 hu a0
   let p9:=nn (fun hu=>k24 p8 a1 hu)
   let p10:=fun hu=>k278 p9 hu
   k82 p3 p7 p10
  have k553:c 37 = 0 → c 57 = 2 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k431 hu a1
   let p1:=fun hu=>k262 hu a0
   let p2:=fun hu=>k400 hu a2 p1
   let p3:=nn (fun hu=>k8 p0 hu p2)
   let p4:=fun hu=>k324 hu a0
   let p5:=fun hu=>k294 hu a1
   let p6:=nn (fun hu=>k53 p4 hu p5)
   k147 p3 p6
  have k554:c 57 = 2 → c 1 ≠ 2 → c 52 = 2 → c 22 = 0 → c 45 ≠ 2 → c 24 ≠ 1 → c 31 ≠ 0 → c 44 ≠ 0 → c 2 ≠ 2 → c 35 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k553 hu a0 a1
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k165 hu a2
   let p3:=nn (fun hu=>k64 hu p1 p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k370 hu a3
   let p6:=fun hu=>k474 a10 a9 p5 a6 a5 a7 a4 a8 hu a0
   let p7:=fun hu=>k480 hu p4 p6
   let p8:=fun hu=>k552 hu p7 a2
   let p9:=fun hu=>k105 hu a0
   let p10:=nn (fun hu=>k31 p8 hu p9)
   let p11:=fun hu=>k227 p10 hu
   let p12:=nn (fun hu=>k59 p0 p11 hu)
   let p13:=fun hu=>k264 hu p12
   let p14:=fun hu=>k258 p12 hu
   let p15:=fun hu=>k431 hu a0
   let p16:=nn (fun hu=>k548 a1 p13 p14 p15 hu a3)
   let p17:=fun hu=>k113 hu p10
   let p18:=fun hu=>k305 hu a2
   let p19:=nn (fun hu=>k30 hu p17 p18)
   let p20:=fun hu=>k259 p19 hu
   let p21:=nn (fun hu=>k80 p20 hu p14)
   k140 p16 p21
  have k555:c 56 = 2 → c 38 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k174 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k296 p2 hu
   let p4:=fun hu=>k287 hu a0
   let p5:=nn (fun hu=>k33 a2 hu p4)
   let p6:=fun hu=>k182 p5 hu
   k62 p3 p6 a1
  have k556:c 21 = 1 → c 18 ≠ 0 → c 56 ≠ 2 → c 57 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k530 a2 hu a4 p0)
   let p2:=fun hu=>k337 a0 hu
   k534 p1 a1 p2 a3
  have k557:c 18 ≠ 2 → c 21 = 2 → c 18 ≠ 0 → c 57 ≠ 2 → c 17 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k519 hu a0 a1 a3 a5
   let p1:=nn (fun hu=>k31 a2 hu a0)
   let p2:=fun hu=>k113 hu p1
   k30 p0 p2 a4
  have k558:c 32 = 1 → c 3 ≠ 0 → c 37 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 hu a0
   let p1:=nn (fun hu=>k8 a1 p0 hu)
   let p2:=fun hu=>k325 a0 hu
   let p3:=nn (fun hu=>k59 hu p2 a2)
   let p4:=fun hu=>k262 hu p3
   k400 p1 a3 p4
  have k559:c 1 ≠ 2 → c 21 ≠ 0 → c 22 = 0 → c 45 ≠ 2 → c 24 ≠ 1 → c 31 ≠ 0 → c 44 ≠ 0 → c 2 ≠ 2 → c 35 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k551 hu a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k64 hu p0 p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k370 hu a2
   let p6:=fun hu=>k533 hu a0 p5
   let p7:=fun hu=>k555 hu p6 a1
   let p8:=fun hu=>k480 hu p4 p7
   let p9:=fun hu=>k552 hu p8 p1
   let p10:=fun hu=>k554 hu a0 p1 a2 a3 a4 a5 a6 a7 a8 a9
   let p11:=fun hu=>k556 hu p9 p7 p10 p4
   let p12:=nn (fun hu=>k33 a1 p11 hu)
   let p13:=fun hu=>k305 hu p1
   let p14:=nn (fun hu=>k557 hu p12 p9 p10 p13 a2)
   let p15:=fun hu=>k237 hu p14
   let p16:=nn (fun hu=>k24 hu p8 p15)
   let p17:=fun hu=>k178 p16 hu
   let p18:=fun hu=>k338 p12 hu
   let p19:=nn (fun hu=>k54 p17 hu p18)
   let p20:=fun hu=>k219 p19 hu
   let p21:=nn (fun hu=>k94 hu p20 p10)
   let p22:=fun hu=>k292 hu p21
   let p23:=fun hu=>k95 a2 hu
   let p24:=nn (fun hu=>k525 p21 hu p18 p23)
   let p25:=fun hu=>k167 hu p24
   let p26:=nn (fun hu=>k53 p22 hu p25)
   let p27:=fun hu=>k394 hu
   let p28:=fun hu=>k289 hu p24
   let p29:=nn (fun hu=>k42 hu p27 p28)
   let p30:=fun hu=>k196 hu p29
   let p31:=fun hu=>k228 p14 hu
   k558 p26 p30 p31 a0
  have k560:c 37 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 47 ≠ 1 → c 1 = 2 → c 7 ≠ 2 → c 19 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k537 a0 a4 hu a2 a1 a7)
   let p1:=fun hu=>k257 p0 hu
   let p2:=nn (fun hu=>k532 a4 hu a0 a2 a1 a7)
   let p3:=fun hu=>k193 p2 hu
   let p4:=nn (fun hu=>k79 p3 a3 hu)
   let p5:=fun hu=>k381 p4 hu
   let p6:=nn (fun hu=>k80 hu p1 p5)
   let p7:=fun hu=>k139 hu p6
   let p8:=fun hu=>k145 hu p4
   let p9:=nn (fun hu=>k32 a6 hu p8)
   let p10:=fun hu=>k101 hu p9
   k14 p7 p10 a5
  have k561:c 48 = 0 → c 47 ≠ 1 → c 7 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a2)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k379 hu a0
   let p4:=nn (fun hu=>k79 p3 a1 hu)
   let p5:=fun hu=>k145 hu p4
   k32 a3 p2 p5
  have k562:c 31 ≠ 1 → c 11 = 1 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 a1 hu
   let p1:=fun hu=>k515 hu a3
   let p2:=fun hu=>k185 hu a1
   let p3:=fun hu=>k266 a1 hu
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k270 p4 hu
   let p6:=fun hu=>k125 a1 hu
   let p7:=fun hu=>k318 a3 hu
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k345 p8 hu
   let p10:=fun hu=>k375 a3 hu
   let p11:=nn (fun hu=>k511 a1 hu a2 p10)
   let p12:=fun hu=>k352 p11 hu
   let p13:=fun hu=>k108 a3 hu
   let p14:=fun hu=>k516 hu a0 p5 p9 p12 p13
   let p15:=nn (fun hu=>k19 hu p2 p14)
   let p16:=fun hu=>k332 p15 hu
   let p17:=nn (fun hu=>k51 p16 a0 hu)
   let p18:=fun hu=>k217 hu p17
   let p19:=nn (fun hu=>k36 hu p1 p18)
   let p20:=fun hu=>k370 hu p19
   let p21:=nn (fun hu=>k397 a1 hu a2 p14)
   let p22:=fun hu=>k359 hu p21
   let p23:=fun hu=>k253 p15 hu
   let p24:=fun hu=>k321 p17 hu
   let p25:=fun hu=>k7 p11 hu
   let p26:=fun hu=>k299 p11 hu
   let p27:=fun hu=>k283 hu p17
   let p28:=nn (fun hu=>k413 a3 hu p26 p27)
   let p29:=fun hu=>k376 p28 hu
   let p30:=nn (fun hu=>k559 hu p29 p19 p24 p22 p16 p23 p25 p0 a3)
   let p31:=nn (fun hu=>k546 p30 hu p20)
   let p32:=nn (fun hu=>k549 p31 hu p29)
   let p33:=fun hu=>k474 a3 p0 p20 p16 p22 p23 p24 p25 p32 hu
   let p34:=fun hu=>k183 hu p31
   let p35:=nn (fun hu=>k33 p29 hu p34)
   let p36:=fun hu=>k337 p35 hu
   let p37:=fun hu=>k177 p30 hu
   let p38:=nn (fun hu=>k9 p20 hu p37)
   let p39:=fun hu=>k203 p38 hu
   let p40:=nn (fun hu=>k551 hu p29 p19 p24 p22 p16 p23 p25 p0 a3)
   let p41:=fun hu=>k138 hu p40
   let p42:=fun hu=>k109 hu p19
   let p43:=fun hu=>k95 p19 hu
   let p44:=nn (fun hu=>k560 hu p33 p36 p39 p30 p41 p42 p43)
   let p45:=fun hu=>k258 p44 hu
   let p46:=fun hu=>k93 hu p32
   let p47:=fun hu=>k63 hu p31
   let p48:=fun hu=>k538 hu p45 p36 p46 p47 p33 p19
   let p49:=fun hu=>k305 hu p40
   let p50:=nn (fun hu=>k30 p48 hu p49)
   let p51:=fun hu=>k561 hu p39 p41 p42
   let p52:=nn (fun hu=>k80 p51 hu p45)
   k260 p50 p52
  have k563:c 11 = 1 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k375 a2 hu
   let p1:=nn (fun hu=>k511 a0 hu a1 p0)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k299 p1 hu
   let p4:=fun hu=>k350 a2 hu
   let p5:=nn (fun hu=>k69 hu p3 p4)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k562 hu a0 a1 a2)
   let p8:=fun hu=>k282 hu p7
   let p9:=nn (fun hu=>k49 p6 p8 hu)
   let p10:=fun hu=>k303 p9 hu
   let p11:=nn (fun hu=>k89 hu p2 p10)
   let p12:=fun hu=>k244 hu p11
   let p13:=fun hu=>k266 a0 hu
   let p14:=nn (fun hu=>k25 a1 p13 hu)
   let p15:=fun hu=>k270 p14 hu
   let p16:=nn (fun hu=>k76 p12 hu p15)
   let p17:=fun hu=>k383 hu p16
   let p18:=fun hu=>k121 hu p11
   let p19:=fun hu=>k320 p7 hu
   let p20:=nn (fun hu=>k74 p18 p19 hu)
   let p21:=fun hu=>k330 hu p20
   let p22:=nn (fun hu=>k46 hu p17 p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=fun hu=>k125 a0 hu
   let p25:=fun hu=>k318 a2 hu
   let p26:=nn (fun hu=>k45 hu p24 p25)
   let p27:=fun hu=>k345 p26 hu
   let p28:=fun hu=>k341 p20 hu
   let p29:=nn (fun hu=>k87 p27 hu p28)
   let p30:=fun hu=>k362 hu p29
   let p31:=fun hu=>k108 a2 hu
   k39 p23 p30 p31
  have k564:c 44 = 2 → c 46 ≠ 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k515 hu a3
   let p1:=fun hu=>k369 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k239 p2 hu
   let p4:=nn (fun hu=>k426 a0 a2 hu a1)
   let p5:=fun hu=>k206 p4 hu
   let p6:=fun hu=>k234 a3 hu
   k58 p3 p5 p6
  have k565:c 14 = 2 → c 46 ≠ 2 → c 45 = 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k375 a4 hu
   let p1:=fun hu=>k563 hu a3 a4
   let p2:=fun hu=>k422 hu p0 p1 a3
   let p3:=fun hu=>k214 hu a0
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k351 p4 hu
   let p6:=fun hu=>k123 a2 hu
   let p7:=nn (fun hu=>k89 p5 hu p6)
   let p8:=fun hu=>k245 hu p7
   let p9:=nn (fun hu=>k76 hu p8 a1)
   let p10:=fun hu=>k382 hu p9
   let p11:=fun hu=>k267 hu a0
   let p12:=nn (fun hu=>k22 hu p1 p11)
   let p13:=fun hu=>k124 p12 hu
   let p14:=fun hu=>k318 a4 hu
   let p15:=nn (fun hu=>k45 p13 hu p14)
   let p16:=fun hu=>k346 p15 hu
   let p17:=fun hu=>k341 a2 hu
   let p18:=nn (fun hu=>k87 hu p16 p17)
   let p19:=fun hu=>k361 hu p18
   let p20:=fun hu=>k108 a4 hu
   let p21:=nn (fun hu=>k39 p19 hu p20)
   let p22:=fun hu=>k152 p21 hu
   let p23:=fun hu=>k330 hu a2
   k46 p10 p22 p23
  have k566:c 46 ≠ 2 → c 10 ≠ 1 → c 45 = 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k563 hu a3 a4
   let p1:=fun hu=>k565 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k25 a3 hu p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k564 hu a0 a3 a4
   let p5:=nn (fun hu=>k71 hu p3 p4)
   let p6:=fun hu=>k253 hu p5
   let p7:=nn (fun hu=>k19 p6 a1 hu)
   let p8:=fun hu=>k186 p7 hu
   let p9:=nn (fun hu=>k22 hu p0 p8)
   let p10:=fun hu=>k124 p9 hu
   let p11:=fun hu=>k318 a4 hu
   let p12:=nn (fun hu=>k45 p10 hu p11)
   let p13:=fun hu=>k269 p2 hu
   let p14:=nn (fun hu=>k76 hu p13 a0)
   let p15:=fun hu=>k382 hu p14
   let p16:=fun hu=>k330 hu a2
   let p17:=nn (fun hu=>k46 p15 hu p16)
   let p18:=fun hu=>k152 hu p17
   let p19:=fun hu=>k108 a4 hu
   let p20:=nn (fun hu=>k39 hu p18 p19)
   let p21:=fun hu=>k361 p20 hu
   let p22:=fun hu=>k341 a2 hu
   let p23:=nn (fun hu=>k87 p21 hu p22)
   k346 p12 p23
  have k567:c 54 = 1 → c 44 ≠ 1 → c 24 ≠ 2 → c 10 ≠ 1 → c 28 ≠ 2 → c 11 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k515 hu a6
   let p1:=fun hu=>k346 hu a0
   let p2:=fun hu=>k318 a6 hu
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k22 p4 a5 hu)
   let p6:=fun hu=>k186 hu p5
   let p7:=nn (fun hu=>k19 hu a3 p6)
   let p8:=fun hu=>k253 p7 hu
   let p9:=nn (fun hu=>k71 p8 a1 hu)
   let p10:=fun hu=>k369 hu p9
   let p11:=nn (fun hu=>k36 hu p0 p10)
   let p12:=fun hu=>k362 hu a0
   let p13:=fun hu=>k108 a6 hu
   let p14:=nn (fun hu=>k39 hu p12 p13)
   let p15:=fun hu=>k151 p14 hu
   let p16:=nn (fun hu=>k46 p15 hu a4)
   let p17:=fun hu=>k119 p16 hu
   let p18:=fun hu=>k163 a6 hu
   let p19:=nn (fun hu=>k83 hu p17 p18)
   let p20:=fun hu=>k190 hu p19
   let p21:=nn (fun hu=>k40 p20 hu a2)
   let p22:=fun hu=>k206 p21 hu
   let p23:=fun hu=>k234 a6 hu
   let p24:=nn (fun hu=>k58 hu p22 p23)
   k239 p11 p24
  have k568:c 10 ≠ 1 → c 45 = 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k566 hu a0 a1 a2 a3)
   let p1:=fun hu=>k270 hu p0
   let p2:=nn (fun hu=>k25 a2 hu p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k172 hu p0
   let p5:=fun hu=>k330 hu a1
   let p6:=fun hu=>k563 hu a2 a3
   let p7:=fun hu=>k567 hu p3 p4 a0 p5 p6 a3
   let p8:=fun hu=>k341 a1 hu
   let p9:=nn (fun hu=>k87 hu p7 p8)
   let p10:=fun hu=>k229 hu p9
   let p11:=nn (fun hu=>k19 p10 a0 hu)
   let p12:=fun hu=>k255 p11 hu
   let p13:=nn (fun hu=>k71 hu p3 p12)
   let p14:=fun hu=>k358 hu p13
   let p15:=nn (fun hu=>k40 p14 hu p4)
   let p16:=fun hu=>k361 hu p9
   let p17:=fun hu=>k108 a3 hu
   let p18:=nn (fun hu=>k39 p16 hu p17)
   let p19:=fun hu=>k152 p18 hu
   let p20:=nn (fun hu=>k46 hu p19 p5)
   let p21:=fun hu=>k118 p20 hu
   let p22:=fun hu=>k163 a3 hu
   let p23:=nn (fun hu=>k83 p21 hu p22)
   k191 p15 p23
  have k569:c 45 = 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k568 hu a0 a1 a2)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k333 p0 hu
   let p3:=fun hu=>k321 hu a0
   let p4:=nn (fun hu=>k51 hu p2 p3)
   let p5:=fun hu=>k215 hu p4
   let p6:=fun hu=>k515 hu a2
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k369 p7 hu
   let p9:=nn (fun hu=>k71 hu p1 p8)
   let p10:=fun hu=>k358 hu p9
   let p11:=fun hu=>k75 hu a0
   let p12:=fun hu=>k108 a2 hu
   let p13:=fun hu=>k21 p0 hu
   let p14:=fun hu=>k476 hu p11 p12 p2 p13
   let p15:=fun hu=>k330 hu a0
   let p16:=nn (fun hu=>k46 hu p14 p15)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k163 a2 hu
   let p19:=nn (fun hu=>k83 p17 hu p18)
   let p20:=fun hu=>k191 hu p19
   let p21:=nn (fun hu=>k40 p10 p20 hu)
   let p22:=fun hu=>k172 p21 hu
   let p23:=fun hu=>k565 hu p22 a0 a1 a2
   let p24:=nn (fun hu=>k25 a1 hu p23)
   let p25:=fun hu=>k382 p16 hu
   let p26:=nn (fun hu=>k76 p25 hu p22)
   k269 p24 p26
  have k570:c 10 = 2 → c 54 ≠ 1 → c 29 ≠ 1 → c 55 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k87 hu a1 p0)
   let p2:=fun hu=>k339 hu p1
   let p3:=nn (fun hu=>k74 p2 hu a4)
   let p4:=fun hu=>k320 hu p3
   let p5:=fun hu=>k334 a0 hu
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k281 hu p6
   let p8:=fun hu=>k122 p3 hu
   let p9:=nn (fun hu=>k89 a3 p8 hu)
   let p10:=fun hu=>k303 hu p9
   k49 p7 a2 p10
  have k571:c 14 = 2 → c 44 ≠ 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 a3 hu
   let p1:=fun hu=>k563 hu a2 a3
   let p2:=fun hu=>k422 hu p0 p1 a2
   let p3:=fun hu=>k214 hu a0
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k351 p4 hu
   let p6:=fun hu=>k267 hu a0
   let p7:=nn (fun hu=>k22 hu p1 p6)
   let p8:=fun hu=>k184 hu p7
   let p9:=fun hu=>k124 p7 hu
   let p10:=fun hu=>k318 a3 hu
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k346 p11 hu
   let p13:=fun hu=>k298 p4 hu
   let p14:=fun hu=>k350 a3 hu
   let p15:=nn (fun hu=>k69 p13 hu p14)
   let p16:=fun hu=>k128 hu p15
   let p17:=fun hu=>k569 hu a2 a3
   let p18:=fun hu=>k570 hu p12 p16 p5 p17
   let p19:=nn (fun hu=>k19 p8 hu p18)
   let p20:=fun hu=>k333 p19 hu
   let p21:=fun hu=>k254 p19 hu
   let p22:=nn (fun hu=>k71 hu p21 a1)
   let p23:=fun hu=>k367 hu p22
   let p24:=fun hu=>k515 hu a3
   let p25:=nn (fun hu=>k36 p23 p24 hu)
   let p26:=fun hu=>k217 p25 hu
   let p27:=nn (fun hu=>k51 hu p20 p26)
   let p28:=fun hu=>k319 p27 hu
   let p29:=nn (fun hu=>k74 p28 hu p17)
   let p30:=fun hu=>k122 p29 hu
   let p31:=fun hu=>k281 hu p27
   let p32:=nn (fun hu=>k49 p31 p16 hu)
   let p33:=fun hu=>k303 p32 hu
   k89 p5 p30 p33
  have k572:c 31 = 0 → c 55 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a2)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k89 a1 p2 hu)
   let p4:=fun hu=>k353 hu p3
   let p5:=nn (fun hu=>k5 hu a3 p4)
   let p6:=fun hu=>k298 p5 hu
   let p7:=fun hu=>k281 hu a0
   let p8:=fun hu=>k303 hu p3
   let p9:=nn (fun hu=>k49 p7 hu p8)
   let p10:=fun hu=>k128 p9 hu
   k69 p6 p10 a4
  have k573:c 46 ≠ 2 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k563 hu a1 a2
   let p1:=fun hu=>k564 hu a0 a1 a2
   let p2:=fun hu=>k571 hu p1 a1 a2
   let p3:=nn (fun hu=>k25 a1 hu p2)
   let p4:=fun hu=>k188 p3 hu
   let p5:=nn (fun hu=>k71 hu p4 p1)
   let p6:=fun hu=>k253 hu p5
   let p7:=fun hu=>k269 p3 hu
   let p8:=nn (fun hu=>k76 hu p7 a0)
   let p9:=fun hu=>k244 p8 hu
   let p10:=fun hu=>k569 hu a1 a2
   let p11:=fun hu=>k213 hu p3
   let p12:=fun hu=>k350 a2 hu
   let p13:=fun hu=>k572 hu p9 p10 p11 p12
   let p14:=fun hu=>k367 hu p5
   let p15:=fun hu=>k515 hu a2
   let p16:=nn (fun hu=>k36 p14 p15 hu)
   let p17:=fun hu=>k217 p16 hu
   let p18:=nn (fun hu=>k51 p13 hu p17)
   let p19:=fun hu=>k333 hu p18
   let p20:=nn (fun hu=>k19 p6 p19 hu)
   let p21:=fun hu=>k186 p20 hu
   let p22:=nn (fun hu=>k22 hu p0 p21)
   let p23:=fun hu=>k124 p22 hu
   let p24:=fun hu=>k282 hu p18
   let p25:=nn (fun hu=>k570 p20 hu p24 p9 p10)
   let p26:=fun hu=>k346 hu p25
   let p27:=fun hu=>k318 a2 hu
   k45 p23 p26 p27
  have k574:c 31 = 1 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k333 hu a0
   let p2:=nn (fun hu=>k573 hu a1 a2)
   let p3:=fun hu=>k270 hu p2
   let p4:=nn (fun hu=>k25 a1 hu p3)
   let p5:=fun hu=>k188 p4 hu
   let p6:=fun hu=>k172 hu p2
   let p7:=fun hu=>k384 hu p2
   let p8:=fun hu=>k563 hu a1 a2
   let p9:=fun hu=>k567 hu p5 p6 p1 p7 p8 a2
   let p10:=fun hu=>k282 hu a0
   let p11:=fun hu=>k320 a0 hu
   let p12:=fun hu=>k569 hu a1 a2
   let p13:=nn (fun hu=>k74 hu p11 p12)
   let p14:=fun hu=>k121 p13 hu
   let p15:=fun hu=>k570 hu p9 p10 p14 p12
   let p16:=nn (fun hu=>k19 hu p1 p15)
   let p17:=fun hu=>k253 p16 hu
   let p18:=nn (fun hu=>k71 p17 p5 hu)
   let p19:=fun hu=>k369 hu p18
   let p20:=nn (fun hu=>k36 hu p0 p19)
   let p21:=fun hu=>k328 hu p13
   let p22:=nn (fun hu=>k46 p21 hu p7)
   let p23:=fun hu=>k119 p22 hu
   let p24:=fun hu=>k163 a2 hu
   let p25:=nn (fun hu=>k83 hu p23 p24)
   let p26:=fun hu=>k190 hu p25
   let p27:=nn (fun hu=>k40 p26 hu p6)
   let p28:=fun hu=>k206 p27 hu
   let p29:=fun hu=>k234 a2 hu
   let p30:=nn (fun hu=>k58 hu p28 p29)
   k239 p20 p30
  have k575:c 55 ≠ 0 → c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k569 hu a1 a2
   let p1:=fun hu=>k375 a2 hu
   let p2:=fun hu=>k563 hu a1 a2
   let p3:=fun hu=>k422 hu p1 p2 a1
   let p4:=fun hu=>k350 a2 hu
   let p5:=fun hu=>k572 hu a0 p0 p3 p4
   let p6:=fun hu=>k574 hu a1 a2
   let p7:=nn (fun hu=>k51 p5 p6 hu)
   let p8:=fun hu=>k283 hu p7
   let p9:=fun hu=>k515 hu a2
   let p10:=fun hu=>k217 hu p7
   let p11:=nn (fun hu=>k36 hu p9 p10)
   let p12:=fun hu=>k239 p11 hu
   let p13:=nn (fun hu=>k573 hu a1 a2)
   let p14:=fun hu=>k246 p13 hu
   let p15:=nn (fun hu=>k89 a0 hu p14)
   let p16:=fun hu=>k302 hu p15
   let p17:=nn (fun hu=>k49 hu p16 p8)
   let p18:=fun hu=>k364 hu p17
   k468 a2 p8 p12 p18 p13 p0 p14
  have k576:c 38 = 2 → c 38 ≠ 1 → c 48 = 1 → c 48 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k370 hu a6
   let p1:=fun hu=>k81 hu a2
   let p2:=fun hu=>k380 hu a2
   let p3:=nn (fun hu=>k549 a0 hu a5)
   let p4:=fun hu=>k260 hu a2
   let p5:=nn (fun hu=>k30 hu p4 a4)
   let p6:=fun hu=>k183 hu a0
   let p7:=nn (fun hu=>k33 a5 hu p6)
   let p8:=fun hu=>k337 p7 hu
   let p9:=fun hu=>k93 hu p3
   let p10:=nn (fun hu=>k538 p5 a3 p8 p9 a1 hu a6)
   let p11:=fun hu=>k105 hu p10
   let p12:=fun hu=>k411 hu p0 p1 p2 a4 p3 p11
   let p13:=fun hu=>k220 hu p10
   k54 p12 p8 p13
  have k577:c 57 = 2 → c 1 ≠ 2 → c 7 ≠ 1 → c 48 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k431 hu a0
   let p1:=fun hu=>k294 hu a0
   let p2:=fun hu=>k109 hu a4
   let p3:=fun hu=>k547 hu a3 p0 p1 a2 p2
   k548 a1 p3 a3 p0 a2 a4
  have k578:c 38 ≠ 2 → c 48 = 1 → c 48 ≠ 2 → c 52 = 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k260 hu a1
   let p1:=fun hu=>k305 hu a3
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k555 hu a0 a4
   let p5:=fun hu=>k370 hu a5
   let p6:=fun hu=>k546 hu a0 p5
   let p7:=fun hu=>k140 hu a1
   let p8:=fun hu=>k577 hu p6 p7 a2 a5
   let p9:=fun hu=>k391 hu
   let p10:=fun hu=>k165 hu a3
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k556 hu p3 p4 p8 p12
   let p14:=nn (fun hu=>k33 a4 p13 hu)
   let p15:=nn (fun hu=>k519 p2 hu p14 p8 a5)
   let p16:=fun hu=>k237 hu p15
   let p17:=fun hu=>k228 p15 hu
   let p18:=fun hu=>k338 p14 hu
   k528 a2 p16 p17 p1 p18 p4 a0 p8 p7 a5
  have k579:c 48 = 1 → c 48 ≠ 2 → c 52 = 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k578 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k63 hu p0
   let p2:=fun hu=>k305 hu a2
   k576 p0 p1 a0 a1 p2 a3 a4
  have k580:c 48 = 0 → c 52 = 2 → c 21 ≠ 0 → c 4 ≠ 0 → c 19 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a1
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k138 hu a1
   let p5:=nn (fun hu=>k561 a0 hu p4 a4)
   let p6:=fun hu=>k203 hu p5
   let p7:=nn (fun hu=>k9 a3 p6 hu)
   let p8:=fun hu=>k315 p7 hu
   let p9:=fun hu=>k555 hu p8 a2
   let p10:=fun hu=>k480 hu p3 p9
   let p11:=fun hu=>k259 hu a0
   let p12:=fun hu=>k305 hu a1
   let p13:=nn (fun hu=>k30 p11 hu p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k82 p3 p14 hu)
   let p16:=fun hu=>k278 hu p15
   let p17:=nn (fun hu=>k24 hu p10 p16)
   let p18:=fun hu=>k178 p17 hu
   let p19:=nn (fun hu=>k530 p9 p16 p3 hu)
   let p20:=fun hu=>k286 hu p19
   let p21:=nn (fun hu=>k33 a2 p20 hu)
   let p22:=fun hu=>k338 p21 hu
   let p23:=nn (fun hu=>k54 p18 hu p22)
   let p24:=fun hu=>k219 p23 hu
   let p25:=fun hu=>k552 hu p10 a1
   let p26:=fun hu=>k113 p13 hu
   let p27:=nn (fun hu=>k31 p25 p26 hu)
   let p28:=fun hu=>k105 p27 hu
   let p29:=nn (fun hu=>k94 hu p24 p28)
   let p30:=fun hu=>k292 hu p29
   let p31:=fun hu=>k256 hu a0
   let p32:=fun hu=>k228 p27 hu
   let p33:=nn (fun hu=>k59 p31 hu p32)
   let p34:=fun hu=>k325 hu p33
   let p35:=nn (fun hu=>k53 p30 p34 hu)
   let p36:=nn (fun hu=>k525 p29 hu p22 a5)
   k167 p35 p36
  have k581:c 48 ≠ 2 → c 52 = 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 hu a3
   let p1:=fun hu=>k109 hu a3
   let p2:=fun hu=>k95 a3 hu
   let p3:=fun hu=>k580 hu a1 a2 p0 p1 p2
   let p4:=fun hu=>k579 hu a0 a1 a2 a3
   k80 p3 p4 a0
  have k582:c 57 = 0 → c 33 ≠ 2 → c 1 ≠ 2 → c 37 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k525 a0 hu a1 a4)
   let p2:=fun hu=>k167 hu p1
   let p3:=nn (fun hu=>k53 p0 hu p2)
   let p4:=fun hu=>k394 hu
   let p5:=fun hu=>k289 hu p1
   let p6:=nn (fun hu=>k42 hu p4 p5)
   let p7:=fun hu=>k196 hu p6
   k558 p3 p7 a3 a2
  have k583:c 57 ≠ 2 → c 57 ≠ 0 → c 21 = 2 → c 18 ≠ 0 → c 13 ≠ 1 → c 17 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k94 a1 hu a0)
   let p1:=fun hu=>k219 hu p0
   let p2:=fun hu=>k534 hu a3 p1 a0
   let p3:=nn (fun hu=>k24 hu a4 p2)
   let p4:=fun hu=>k338 a2 hu
   let p5:=nn (fun hu=>k54 hu p1 p4)
   k178 p3 p5
  have k584:c 57 = 2 → c 18 ≠ 0 → c 1 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k31 a1 hu p0)
   let p2:=fun hu=>k553 hu a0 a2
   let p3:=nn (fun hu=>k59 p2 hu a3)
   k227 p1 p3
  have k585:c 38 ≠ 2 → c 52 = 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a1
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k555 hu a0 a2
   let p5:=fun hu=>k480 hu p3 p4
   let p6:=fun hu=>k552 hu p5 a1
   let p7:=fun hu=>k370 hu a3
   let p8:=fun hu=>k546 hu a0 p7
   let p9:=nn (fun hu=>k581 hu a1 a2 a3)
   let p10:=fun hu=>k258 hu p9
   let p11:=fun hu=>k584 hu p6 p8 p10
   let p12:=fun hu=>k556 hu p6 p4 p11 p3
   let p13:=nn (fun hu=>k33 a2 p12 hu)
   let p14:=fun hu=>k338 p13 hu
   let p15:=fun hu=>k95 a3 hu
   let p16:=fun hu=>k582 hu p14 p8 p10 p15
   let p17:=fun hu=>k305 hu a1
   k583 p11 p16 p13 p6 p5 p17 a3
  have k586:c 52 = 2 → c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 hu a2
   let p1:=fun hu=>k109 hu a2
   let p2:=fun hu=>k95 a2 hu
   let p3:=fun hu=>k580 hu a0 a1 p0 p1 p2
   let p4:=nn (fun hu=>k585 hu a0 a1 a2)
   let p5:=fun hu=>k315 hu p4
   let p6:=nn (fun hu=>k9 p0 hu p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k305 hu a0
   let p9:=nn (fun hu=>k549 p4 hu a1)
   let p10:=nn (fun hu=>k581 hu a0 a1 a2)
   let p11:=fun hu=>k258 hu p10
   let p12:=fun hu=>k183 hu p4
   let p13:=nn (fun hu=>k33 a1 hu p12)
   let p14:=fun hu=>k337 p13 hu
   let p15:=nn (fun hu=>k533 p4 hu p0)
   let p16:=fun hu=>k138 hu a0
   let p17:=nn (fun hu=>k560 p11 hu p14 p7 p15 p16 p1 p2)
   let p18:=fun hu=>k105 hu p17
   let p19:=fun hu=>k411 hu p0 p3 p7 p8 p9 p18
   let p20:=fun hu=>k220 hu p17
   k54 p19 p14 p20
  have k587:c 56 = 2 → c 13 ≠ 0 → c 18 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k24 a1 hu p0)
   let p2:=fun hu=>k385 hu
   let p3:=fun hu=>k280 hu a0
   let p4:=nn (fun hu=>k86 hu p2 p3)
   let p5:=fun hu=>k322 hu p4
   k425 p1 a3 p5 a2
  have k588:c 1 ≠ 2 → c 57 = 2 → c 52 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu a1
   let p1:=fun hu=>k294 hu a1
   let p2:=fun hu=>k423 hu a2
   let p3:=nn (fun hu=>k550 hu a0 p0 p1 p2 a3)
   let p4:=fun hu=>k258 hu p3
   let p5:=nn (fun hu=>k584 a1 hu a0 p4)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k261 hu p3
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k141 hu p3
   let p10:=nn (fun hu=>k14 hu p2 p9)
   let p11:=fun hu=>k136 p10 hu
   let p12:=nn (fun hu=>k85 p11 hu a2)
   k304 p8 p12
  have k589:c 14 ≠ 0 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k575 hu a0 a1)
   let p1:=fun hu=>k121 hu p0
   let p2:=fun hu=>k569 hu a0 a1
   let p3:=nn (fun hu=>k74 p1 hu p2)
   let p4:=fun hu=>k329 hu p3
   let p5:=nn (fun hu=>k573 hu a0 a1)
   let p6:=fun hu=>k384 hu p5
   let p7:=nn (fun hu=>k46 hu p4 p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k515 hu a1
   let p10:=fun hu=>k163 a1 hu
   let p11:=nn (fun hu=>k83 p8 hu p10)
   let p12:=fun hu=>k191 hu p11
   let p13:=fun hu=>k172 hu p5
   let p14:=nn (fun hu=>k40 hu p12 p13)
   let p15:=fun hu=>k358 p14 hu
   let p16:=fun hu=>k270 hu p5
   let p17:=nn (fun hu=>k25 a0 hu p16)
   let p18:=fun hu=>k188 p17 hu
   let p19:=nn (fun hu=>k71 p15 p18 hu)
   let p20:=fun hu=>k369 hu p19
   let p21:=nn (fun hu=>k36 hu p9 p20)
   let p22:=fun hu=>k215 p21 hu
   let p23:=fun hu=>k574 hu a0 a1
   let p24:=nn (fun hu=>k51 p22 p23 hu)
   let p25:=fun hu=>k283 hu p24
   let p26:=fun hu=>k90 p0 hu
   let p27:=nn (fun hu=>k466 a1 p8 p25 hu p6 p2 p26)
   let p28:=fun hu=>k376 p27 hu
   let p29:=fun hu=>k586 hu p28 p21
   let p30:=nn (fun hu=>k545 hu p29 p28 p21)
   let p31:=nn (fun hu=>k588 hu p30 p29 p21)
   let p32:=fun hu=>k370 hu p21
   let p33:=nn (fun hu=>k546 p31 hu p32)
   let p34:=fun hu=>k183 hu p33
   let p35:=nn (fun hu=>k33 p28 hu p34)
   let p36:=nn (fun hu=>k549 p33 hu p28)
   let p37:=fun hu=>k105 hu p30
   let p38:=nn (fun hu=>k587 p36 hu p37 p29)
   let p39:=fun hu=>k178 p38 hu
   let p40:=fun hu=>k220 hu p30
   let p41:=nn (fun hu=>k54 p39 hu p40)
   k337 p35 p41
  have k590:c 21 ≠ 0 → c 38 = 2 → c 52 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k549 a1 hu a0)
   let p1:=fun hu=>k105 hu a3
   let p2:=nn (fun hu=>k587 p0 hu p1 a2)
   let p3:=fun hu=>k178 p2 hu
   let p4:=fun hu=>k183 hu a1
   let p5:=nn (fun hu=>k33 a0 hu p4)
   let p6:=fun hu=>k337 p5 hu
   let p7:=fun hu=>k220 hu a3
   k54 p3 p6 p7
  have k591:c 29 ≠ 2 → c 45 ≠ 2 → c 55 ≠ 2 → c 9 ≠ 0 → c 36 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k413 a5 a3 hu a0)
   let p1:=fun hu=>k128 hu p0
   let p2:=nn (fun hu=>k49 hu p1 a0)
   let p3:=fun hu=>k301 p2 hu
   let p4:=nn (fun hu=>k589 hu a5)
   let p5:=fun hu=>k268 p4 hu
   let p6:=fun hu=>k468 a5 a0 a4 a3 hu a1 a2
   let p7:=nn (fun hu=>k76 p5 hu p6)
   let p8:=fun hu=>k245 p7 hu
   k89 p3 p8 a2
  have k592:c 45 = 0 → c 55 ≠ 2 → c 24 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k589 hu a3)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k121 a0 hu
   let p3:=nn (fun hu=>k89 p2 hu a1)
   let p4:=fun hu=>k245 hu p3
   let p5:=nn (fun hu=>k76 p1 p4 hu)
   let p6:=fun hu=>k172 hu p5
   let p7:=nn (fun hu=>k40 hu a2 p6)
   let p8:=fun hu=>k190 p7 hu
   let p9:=fun hu=>k328 hu a0
   let p10:=fun hu=>k384 hu p5
   let p11:=nn (fun hu=>k46 p9 hu p10)
   let p12:=fun hu=>k119 p11 hu
   let p13:=fun hu=>k163 a3 hu
   k83 p8 p12 p13
  have k593:c 45 ≠ 2 → c 9 ≠ 0 → c 22 = 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 a2 hu
   let p1:=nn (fun hu=>k589 hu a3)
   let p2:=fun hu=>k37 a2 hu
   let p3:=fun hu=>k367 a2 hu
   let p4:=fun hu=>k163 a3 hu
   let p5:=fun hu=>k318 a3 hu
   let p6:=fun hu=>k432 p1 p2 p3 a1 p4 p5 hu
   let p7:=fun hu=>k239 a2 hu
   let p8:=fun hu=>k234 a3 hu
   let p9:=nn (fun hu=>k58 p7 hu p8)
   let p10:=fun hu=>k206 hu p9
   let p11:=fun hu=>k592 hu p6 p10 a3
   let p12:=nn (fun hu=>k74 p11 hu a0)
   let p13:=fun hu=>k320 hu p12
   let p14:=nn (fun hu=>k591 hu a0 p6 a1 p7 a3)
   let p15:=fun hu=>k283 p14 hu
   k51 p0 p13 p15
  have k594:c 54 = 0 → c 10 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k589 hu a2)
   let p1:=fun hu=>k265 hu p0
   let p2:=fun hu=>k345 hu a0
   let p3:=fun hu=>k318 a2 hu
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k125 hu p4
   let p6:=fun hu=>k229 hu a0
   let p7:=nn (fun hu=>k19 p6 a1 hu)
   let p8:=fun hu=>k186 p7 hu
   k22 p1 p5 p8
  have k595:c 28 = 1 → c 24 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k163 a2 hu
   let p2:=nn (fun hu=>k83 hu p0 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=nn (fun hu=>k40 p3 a1 hu)
   let p5:=nn (fun hu=>k589 hu a2)
   let p6:=fun hu=>k268 p5 hu
   let p7:=fun hu=>k383 a0 hu
   let p8:=nn (fun hu=>k76 p6 p7 hu)
   k172 p4 p8
  have k596:c 31 = 1 → c 54 ≠ 1 → c 45 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=nn (fun hu=>k74 a2 p0 hu)
   let p2:=fun hu=>k333 hu a0
   let p3:=fun hu=>k594 hu p2 a3
   let p4:=nn (fun hu=>k87 p3 a1 hu)
   k341 p1 p4
  have k597:c 21 ≠ 0 → c 57 = 2 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k586 hu a0 a2
   let p1:=nn (fun hu=>k588 hu a1 p0 a2)
   let p2:=fun hu=>k590 a0 hu p0 a1
   let p3:=fun hu=>k370 hu a2
   k546 p1 p2 p3
  have k598:c 9 ≠ 0 → c 22 = 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 a1 hu
   let p1:=fun hu=>k234 a2 hu
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k595 hu p3 a2
   let p5:=nn (fun hu=>k593 hu a0 a1 a2)
   let p6:=fun hu=>k330 hu p5
   let p7:=nn (fun hu=>k46 hu p4 p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k108 a2 hu
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k215 a1 hu
   let p12:=fun hu=>k321 hu p5
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k75 hu p5
   let p15:=nn (fun hu=>k596 p13 hu p14 a2)
   k362 p10 p15
  have k599:c 21 ≠ 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k597 a0 hu a1
   let p1:=fun hu=>k586 hu a0 a1
   k545 p0 p1 a0 a1
  have k600:c 22 = 0 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k598 hu a0 a1)
   let p1:=nn (fun hu=>k599 hu a0)
   k376 p0 p1
  have k601:c 31 = 1 → c 29 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k282 hu a0
   let p1:=nn (fun hu=>k49 a1 p0 hu)
   let p2:=fun hu=>k303 p1 hu
   let p3:=nn (fun hu=>k589 hu a2)
   let p4:=fun hu=>k187 p3 hu
   let p5:=fun hu=>k600 hu a2
   let p6:=fun hu=>k216 hu a0
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k369 p7 hu
   let p9:=nn (fun hu=>k71 p4 hu p8)
   let p10:=fun hu=>k359 hu p9
   let p11:=fun hu=>k592 hu p2 p10 a2
   let p12:=nn (fun hu=>k596 a0 hu p11 a2)
   let p13:=fun hu=>k362 hu p12
   let p14:=fun hu=>k108 a2 hu
   let p15:=nn (fun hu=>k39 hu p13 p14)
   let p16:=fun hu=>k595 hu p10 a2
   let p17:=fun hu=>k320 a0 hu
   let p18:=nn (fun hu=>k74 p11 p17 hu)
   let p19:=fun hu=>k330 hu p18
   let p20:=nn (fun hu=>k46 hu p16 p19)
   k151 p15 p20
  have k602:c 31 ≠ 1 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k589 hu a1)
   let p1:=fun hu=>k187 p0 hu
   let p2:=fun hu=>k600 hu a1
   let p3:=fun hu=>k515 hu a1
   let p4:=nn (fun hu=>k36 p2 p3 hu)
   let p5:=fun hu=>k369 p4 hu
   let p6:=nn (fun hu=>k71 p1 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k594 hu p7 a1
   let p9:=fun hu=>k217 p4 hu
   let p10:=nn (fun hu=>k51 hu a0 p9)
   let p11:=fun hu=>k332 hu p10
   let p12:=nn (fun hu=>k19 p11 p7 hu)
   let p13:=fun hu=>k231 p12 hu
   let p14:=nn (fun hu=>k87 p8 hu p13)
   let p15:=fun hu=>k362 hu p14
   let p16:=fun hu=>k108 a1 hu
   let p17:=nn (fun hu=>k39 hu p15 p16)
   let p18:=fun hu=>k151 p17 hu
   let p19:=fun hu=>k359 hu p6
   let p20:=fun hu=>k595 hu p19 a1
   let p21:=nn (fun hu=>k455 p14 p11 a0 hu)
   let p22:=fun hu=>k330 hu p21
   k46 p18 p20 p22
  have k603:c 16 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k602 hu a0)
   let p1:=nn (fun hu=>k589 hu a0)
   let p2:=fun hu=>k212 hu p1
   let p3:=nn (fun hu=>k601 p0 hu a0)
   let p4:=fun hu=>k364 hu p3
   let p5:=fun hu=>k50 p3 hu
   let p6:=nn (fun hu=>k413 a0 p4 hu p5)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k5 p2 p7 hu)
   let p9:=fun hu=>k353 p8 hu
   let p10:=fun hu=>k187 p1 hu
   let p11:=fun hu=>k600 hu a0
   let p12:=fun hu=>k515 hu a0
   let p13:=nn (fun hu=>k36 p11 p12 hu)
   let p14:=fun hu=>k369 p13 hu
   let p15:=nn (fun hu=>k71 p10 hu p14)
   let p16:=fun hu=>k359 hu p15
   let p17:=fun hu=>k592 hu p9 p16 a0
   let p18:=nn (fun hu=>k596 p0 hu p17 a0)
   let p19:=fun hu=>k362 hu p18
   let p20:=fun hu=>k108 a0 hu
   let p21:=nn (fun hu=>k39 hu p19 p20)
   let p22:=fun hu=>k595 hu p16 a0
   let p23:=fun hu=>k320 p0 hu
   let p24:=nn (fun hu=>k74 p17 p23 hu)
   let p25:=fun hu=>k330 hu p24
   let p26:=nn (fun hu=>k46 hu p22 p25)
   k151 p21 p26
  have k604:c 14 = 0 → c 11 ≠ 2 → c 2 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k307 p1 hu
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k5 p3 a2 hu)
   let p5:=fun hu=>k275 p4 hu
   let p6:=nn (fun hu=>k56 hu p2 p5)
   let p7:=fun hu=>k373 hu p6
   let p8:=fun hu=>k300 p4 hu
   let p9:=nn (fun hu=>k69 a3 hu p8)
   let p10:=fun hu=>k349 hu p9
   let p11:=fun hu=>k603 hu
   k28 p7 p10 p11
  have k605:c 48 = 2 → c 17 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k423 hu a2
   let p1:=fun hu=>k141 hu a0
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k136 p2 hu
   let p4:=fun hu=>k261 hu a0
   let p5:=nn (fun hu=>k30 a1 hu p4)
   let p6:=fun hu=>k304 p5 hu
   k85 p3 p6 a2
  have k606:c 6 = 1 → c 32 ≠ 1 → c 37 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a3)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k59 a2 p3 hu)
   let p5:=fun hu=>k326 hu p4
   k53 p2 a1 p5
  have k607:c 13 ≠ 2 → c 18 ≠ 2 → c 3 ≠ 2 → c 6 ≠ 0 → c 47 ≠ 1 → c 56 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k92 hu a8 a5)
   let p1:=fun hu=>k250 hu p0
   let p2:=nn (fun hu=>k24 p1 hu a0)
   let p3:=fun hu=>k236 p2 hu
   let p4:=nn (fun hu=>k31 hu p3 a1)
   let p5:=fun hu=>k103 p4 hu
   let p6:=nn (fun hu=>k94 p5 hu a7)
   let p7:=fun hu=>k293 hu p6
   let p8:=fun hu=>k226 p4 hu
   let p9:=fun hu=>k606 hu p7 p8 a2
   let p10:=nn (fun hu=>k11 a3 p9 hu)
   let p11:=fun hu=>k195 p10 hu
   let p12:=nn (fun hu=>k79 hu a4 p11)
   let p13:=fun hu=>k379 p12 hu
   let p14:=fun hu=>k264 p10 hu
   let p15:=nn (fun hu=>k59 p8 hu p14)
   let p16:=fun hu=>k257 p15 hu
   let p17:=nn (fun hu=>k530 a5 a0 hu a8)
   let p18:=fun hu=>k208 hu p17
   let p19:=fun hu=>k605 hu p18 a6
   k80 p13 p16 p19
  have k608:c 18 = 0 → c 3 ≠ 2 → c 6 ≠ 0 → c 47 ≠ 1 → c 52 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k103 a0 hu
   let p1:=nn (fun hu=>k94 p0 hu a5)
   let p2:=fun hu=>k293 hu p1
   let p3:=fun hu=>k226 a0 hu
   let p4:=fun hu=>k606 hu p2 p3 a1
   let p5:=nn (fun hu=>k11 a2 p4 hu)
   let p6:=fun hu=>k195 p5 hu
   let p7:=nn (fun hu=>k79 hu a3 p6)
   let p8:=fun hu=>k379 p7 hu
   let p9:=fun hu=>k264 p5 hu
   let p10:=nn (fun hu=>k59 p3 hu p9)
   let p11:=fun hu=>k257 p10 hu
   let p12:=fun hu=>k112 hu a0
   let p13:=fun hu=>k605 hu p12 a4
   k80 p8 p11 p13
  have k609:c 38 ≠ 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 21 = 1 → c 21 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k182 a3 hu
   let p1:=nn (fun hu=>k62 hu p0 a0)
   let p2:=fun hu=>k313 hu p1
   let p3:=nn (fun hu=>k9 p2 hu a5)
   let p4:=nn (fun hu=>k518 p3 hu a0)
   let p5:=fun hu=>k355 p4 hu
   let p6:=fun hu=>k546 hu a0 p2
   let p7:=fun hu=>k400 hu p6 p5
   let p8:=fun hu=>k203 p3 hu
   let p9:=fun hu=>k608 hu p7 p5 p8 a1 a2
   let p10:=fun hu=>k555 hu a0 a4
   let p11:=nn (fun hu=>k556 a3 p9 p10 a2 hu)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k337 a3 hu
   let p14:=fun hu=>k534 hu p9 p13 a2
   let p15:=fun hu=>k286 a3 hu
   let p16:=nn (fun hu=>k607 p14 hu p7 p5 p8 p10 a1 a2 p15)
   let p17:=fun hu=>k114 hu p16
   let p18:=nn (fun hu=>k30 p12 hu p17)
   let p19:=fun hu=>k260 p18 hu
   let p20:=fun hu=>k605 hu p12 a1
   let p21:=nn (fun hu=>k80 hu p19 p20)
   let p22:=fun hu=>k256 hu p21
   let p23:=fun hu=>k228 p16 hu
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k263 hu p24
   let p26:=fun hu=>k379 hu p21
   let p27:=nn (fun hu=>k79 p26 p8 hu)
   let p28:=fun hu=>k195 hu p27
   k11 p5 p25 p28
  have k610:c 48 = 2 → c 47 ≠ 0 → c 7 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 hu a0
   let p1:=nn (fun hu=>k14 hu a2 p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k381 hu a0
   let p4:=nn (fun hu=>k79 a1 hu p3)
   let p5:=fun hu=>k144 hu p4
   k32 p2 p5 a3
  have k611:c 48 = 1 → c 37 ≠ 2 → c 6 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k59 hu p0 a1)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k380 hu a0
   let p4:=nn (fun hu=>k79 a3 p3 hu)
   let p5:=fun hu=>k195 hu p4
   k11 p2 a2 p5
  have k612:c 37 ≠ 2 → c 48 ≠ 2 → c 6 ≠ 1 → c 47 ≠ 0 → c 56 = 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k611 hu a0 a2 a3
   let p1:=nn (fun hu=>k80 hu p0 a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k385 hu
   let p4:=fun hu=>k280 hu a4
   let p5:=nn (fun hu=>k86 hu p3 p4)
   let p6:=fun hu=>k322 hu p5
   let p7:=fun hu=>k544 hu p6 a5
   let p8:=nn (fun hu=>k30 p2 p7 hu)
   let p9:=fun hu=>k114 p8 hu
   let p10:=nn (fun hu=>k587 a4 hu p9 a5)
   let p11:=fun hu=>k256 hu p1
   let p12:=nn (fun hu=>k59 p11 hu a0)
   let p13:=fun hu=>k227 hu p12
   let p14:=nn (fun hu=>k31 hu p13 p9)
   k235 p10 p14
  have k613:c 1 ≠ 2 → c 56 = 2 → c 38 = 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k533 a2 a0 hu)
   let p1:=fun hu=>k202 p0 hu
   let p2:=fun hu=>k423 hu a3
   let p3:=fun hu=>k111 hu a6
   let p4:=fun hu=>k610 hu p1 p2 p3
   let p5:=fun hu=>k387 hu
   let p6:=fun hu=>k249 hu a2
   let p7:=nn (fun hu=>k10 hu p5 p6)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k3 p8 hu a0)
   let p10:=fun hu=>k356 p9 hu
   let p11:=nn (fun hu=>k612 hu p4 p10 p1 a1 a3)
   let p12:=fun hu=>k228 hu p11
   let p13:=nn (fun hu=>k587 a1 hu p12 a3)
   let p14:=fun hu=>k235 p13 hu
   let p15:=nn (fun hu=>k31 p14 hu p12)
   let p16:=fun hu=>k104 p15 hu
   let p17:=nn (fun hu=>k94 hu p16 a4)
   let p18:=fun hu=>k342 hu p17
   let p19:=fun hu=>k386 hu
   let p20:=fun hu=>k292 hu p17
   let p21:=fun hu=>k326 hu p11
   let p22:=nn (fun hu=>k53 p20 hu p21)
   let p23:=fun hu=>k264 hu p11
   let p24:=nn (fun hu=>k11 hu p10 p23)
   let p25:=fun hu=>k130 hu p24
   let p26:=nn (fun hu=>k536 p22 p25 a5 a4 hu)
   let p27:=fun hu=>k44 p26 hu
   let p28:=nn (fun hu=>k436 a6 p27 hu p2)
   let p29:=fun hu=>k272 hu p28
   let p30:=nn (fun hu=>k66 p19 hu p29)
   let p31:=fun hu=>k149 hu p30
   let p32:=fun hu=>k394 hu
   let p33:=fun hu=>k147 hu p22
   let p34:=nn (fun hu=>k8 p25 p33 hu)
   let p35:=fun hu=>k197 p34 hu
   let p36:=nn (fun hu=>k42 hu p32 p35)
   let p37:=fun hu=>k288 p36 hu
   let p38:=fun hu=>k166 p22 hu
   let p39:=nn (fun hu=>k84 p37 p38 hu)
   let p40:=fun hu=>k117 hu p39
   k65 p18 p31 p40
  have k614:c 37 = 2 → c 3 ≠ 0 → c 56 = 2 → c 52 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k587 a2 hu p0 a3)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k31 p2 hu p0)
   let p4:=fun hu=>k104 p3 hu
   let p5:=nn (fun hu=>k94 hu p4 a4)
   let p6:=fun hu=>k342 hu p5
   let p7:=fun hu=>k386 hu
   let p8:=fun hu=>k292 hu p5
   let p9:=fun hu=>k326 hu a0
   let p10:=nn (fun hu=>k53 p8 hu p9)
   let p11:=nn (fun hu=>k536 p10 a1 a5 a4 hu)
   let p12:=fun hu=>k44 p11 hu
   let p13:=fun hu=>k423 hu a3
   let p14:=nn (fun hu=>k436 a6 p12 hu p13)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k66 p7 hu p15)
   let p17:=fun hu=>k149 hu p16
   let p18:=fun hu=>k394 hu
   let p19:=fun hu=>k147 hu p10
   let p20:=nn (fun hu=>k8 a1 p19 hu)
   let p21:=fun hu=>k197 p20 hu
   let p22:=nn (fun hu=>k42 hu p18 p21)
   let p23:=fun hu=>k288 p22 hu
   let p24:=fun hu=>k166 p10 hu
   let p25:=nn (fun hu=>k84 p23 p24 hu)
   let p26:=fun hu=>k117 hu p25
   k65 p6 p17 p26
  have k615:c 6 = 1 → c 37 ≠ 2 → c 1 = 2 → c 7 ≠ 1 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k12 hu a0
   let p1:=nn (fun hu=>k532 a2 p0 a1 a5 a4 hu)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k44 p1 hu
   let p5:=nn (fun hu=>k436 a6 p4 hu a3)
   let p6:=fun hu=>k272 hu p5
   let p7:=nn (fun hu=>k66 p3 hu p6)
   let p8:=fun hu=>k149 hu p7
   let p9:=nn (fun hu=>k65 p2 p8 hu)
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k388 hu
   let p12:=fun hu=>k222 a2 hu
   let p13:=nn (fun hu=>k27 hu p11 p12)
   let p14:=fun hu=>k290 hu p13
   let p15:=fun hu=>k131 hu a0
   let p16:=nn (fun hu=>k8 p14 p15 hu)
   let p17:=fun hu=>k197 p16 hu
   let p18:=nn (fun hu=>k42 hu p10 p17)
   let p19:=fun hu=>k288 p18 hu
   let p20:=fun hu=>k263 a0 hu
   let p21:=nn (fun hu=>k59 hu p20 a1)
   let p22:=fun hu=>k324 hu p21
   let p23:=fun hu=>k148 p16 hu
   let p24:=nn (fun hu=>k53 p22 hu p23)
   let p25:=fun hu=>k166 p24 hu
   let p26:=nn (fun hu=>k84 p19 p25 hu)
   k117 p9 p26
  have k616:c 52 ≠ 2 → c 57 ≠ 2 → c 21 = 1 → c 21 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k372 hu a4
   let p2:=nn (fun hu=>k609 hu a0 a1 a2 a3 p1)
   let p3:=nn (fun hu=>k549 p2 hu a3)
   let p4:=fun hu=>k337 a2 hu
   let p5:=nn (fun hu=>k613 hu p3 p2 a0 a1 p4 a4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k27 hu p0 p6)
   let p8:=fun hu=>k290 hu p7
   let p9:=fun hu=>k614 hu p8 p3 a0 a1 p4 a4
   let p10:=fun hu=>k423 hu a0
   let p11:=fun hu=>k615 hu p9 p5 p10 a1 p4 a4
   let p12:=fun hu=>k357 p5 hu
   let p13:=nn (fun hu=>k11 hu p11 p12)
   let p14:=fun hu=>k193 p13 hu
   let p15:=fun hu=>k111 hu a4
   let p16:=fun hu=>k610 hu p14 p10 p15
   k612 p9 p16 p11 p14 p3 a0
  have k617:c 6 = 1 → c 1 ≠ 0 → c 7 ≠ 1 → c 37 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k356 hu a0
   let p1:=fun hu=>k615 a0 a3 hu a2 a4 a5 a6
   k3 a1 p0 p1
  have k618:c 48 = 1 → c 6 ≠ 1 → c 38 = 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k611 a0 a3 a1 hu)
   let p1:=fun hu=>k202 hu p0
   let p2:=nn (fun hu=>k533 a2 hu p1)
   let p3:=fun hu=>k193 hu p0
   let p4:=nn (fun hu=>k11 p3 a1 hu)
   k357 p2 p4
  have k619:c 38 = 2 → c 48 ≠ 0 → c 7 ≠ 1 → c 37 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k249 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k617 hu p3 a2 a3 a4 a5 a6
   let p5:=fun hu=>k618 hu p4 a0 a3
   let p6:=nn (fun hu=>k80 a1 p5 hu)
   let p7:=fun hu=>k111 hu a6
   let p8:=nn (fun hu=>k610 p6 hu a2 p7)
   let p9:=fun hu=>k202 hu p8
   let p10:=nn (fun hu=>k533 a0 hu p9)
   let p11:=fun hu=>k193 hu p8
   let p12:=nn (fun hu=>k11 p11 p4 hu)
   k357 p10 p12
  have k620:c 56 ≠ 2 → c 52 = 2 → c 57 ≠ 2 → c 21 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a1
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k286 a3 hu
   let p5:=nn (fun hu=>k530 a0 hu p3 p4)
   let p6:=fun hu=>k337 a3 hu
   let p7:=nn (fun hu=>k534 p5 hu p6 a2)
   let p8:=fun hu=>k480 hu p3 a0
   k552 p7 p8 a1
  have k621:c 7 ≠ 1 → c 37 ≠ 2 → c 38 = 2 → c 7 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k14 hu a0 a3)
   let p1:=fun hu=>k139 p0 hu
   k619 a2 p1 a0 a1 a4 a5 a6
  have k622:c 37 ≠ 2 → c 38 = 2 → c 7 ≠ 2 → c 57 ≠ 2 → c 33 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k621 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k101 p0 hu
   let p2:=fun hu=>k111 hu a5
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k143 p3 hu
   let p5:=nn (fun hu=>k407 p0 hu p2)
   let p6:=fun hu=>k199 hu p5
   let p7:=fun hu=>k97 a5 hu
   let p8:=nn (fun hu=>k43 hu p6 p7)
   let p9:=fun hu=>k309 p8 hu
   let p10:=fun hu=>k68 p5 hu
   let p11:=fun hu=>k490 hu p10 p6
   let p12:=nn (fun hu=>k65 p9 hu p11)
   let p13:=fun hu=>k343 p12 hu
   let p14:=nn (fun hu=>k94 hu p13 a3)
   let p15:=fun hu=>k292 hu p14
   let p16:=fun hu=>k421 hu p11
   let p17:=fun hu=>k116 p12 hu
   let p18:=nn (fun hu=>k84 p16 p17 hu)
   let p19:=fun hu=>k167 hu p18
   let p20:=nn (fun hu=>k53 p15 hu p19)
   let p21:=fun hu=>k325 p20 hu
   let p22:=nn (fun hu=>k59 hu p21 a0)
   let p23:=fun hu=>k262 hu p22
   let p24:=fun hu=>k394 hu
   let p25:=fun hu=>k289 hu p18
   let p26:=nn (fun hu=>k42 hu p24 p25)
   let p27:=fun hu=>k196 hu p26
   let p28:=fun hu=>k147 hu p20
   let p29:=nn (fun hu=>k8 p27 p28 hu)
   let p30:=fun hu=>k132 p29 hu
   let p31:=nn (fun hu=>k11 p23 hu p30)
   let p32:=fun hu=>k194 p31 hu
   let p33:=fun hu=>k256 p22 hu
   let p34:=fun hu=>k140 p0 hu
   let p35:=nn (fun hu=>k80 p33 p34 hu)
   let p36:=fun hu=>k381 hu p35
   k79 p4 p32 p36
  have k623:c 7 = 1 → c 48 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 57 ≠ 2 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=nn (fun hu=>k80 hu p0 a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=nn (fun hu=>k30 p2 hu a3)
   let p4:=fun hu=>k113 p3 hu
   let p5:=nn (fun hu=>k31 hu p4 a2)
   let p6:=fun hu=>k103 p5 hu
   let p7:=fun hu=>k111 hu a5
   let p8:=nn (fun hu=>k407 a0 hu p7)
   let p9:=fun hu=>k199 hu p8
   let p10:=fun hu=>k97 a5 hu
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k309 p11 hu
   let p13:=fun hu=>k68 p8 hu
   let p14:=fun hu=>k490 hu p13 p9
   let p15:=nn (fun hu=>k65 p12 hu p14)
   let p16:=fun hu=>k343 p15 hu
   k94 p6 p16 a4
  have k624:c 3 = 0 → c 6 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k11 p0 hu a1)
   let p2:=fun hu=>k356 hu p1
   let p3:=fun hu=>k290 a0 hu
   let p4:=fun hu=>k388 hu
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k222 hu p5
   k3 a2 p2 p6
  have k625:c 57 ≠ 2 → c 21 = 1 → c 21 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k616 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k620 hu p0 a0 a1)
   let p2:=nn (fun hu=>k555 p1 hu a2)
   let p3:=fun hu=>k138 hu p0
   let p4:=fun hu=>k337 a1 hu
   let p5:=nn (fun hu=>k622 hu p2 p3 a0 p4 a3)
   let p6:=fun hu=>k258 p5 hu
   let p7:=fun hu=>k228 hu p5
   let p8:=fun hu=>k305 hu p0
   let p9:=fun hu=>k623 hu p6 p7 p8 a0 a3
   let p10:=nn (fun hu=>k14 hu p9 p3)
   let p11:=fun hu=>k139 p10 hu
   let p12:=nn (fun hu=>k80 p11 hu p6)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k30 hu p13 p8)
   let p15:=fun hu=>k112 p14 hu
   let p16:=nn (fun hu=>k31 p15 hu p7)
   let p17:=fun hu=>k104 p16 hu
   let p18:=nn (fun hu=>k94 hu p17 a0)
   let p19:=fun hu=>k342 hu p18
   let p20:=fun hu=>k386 hu
   let p21:=fun hu=>k292 hu p18
   let p22:=fun hu=>k326 hu p5
   let p23:=nn (fun hu=>k53 p21 hu p22)
   let p24:=fun hu=>k264 hu p5
   let p25:=fun hu=>k387 hu
   let p26:=fun hu=>k249 hu p2
   let p27:=nn (fun hu=>k10 hu p25 p26)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k624 hu p24 p28
   let p30:=nn (fun hu=>k536 p23 p29 p4 a0 hu)
   let p31:=fun hu=>k44 p30 hu
   let p32:=nn (fun hu=>k436 a3 p31 hu p9)
   let p33:=fun hu=>k272 hu p32
   let p34:=nn (fun hu=>k66 p20 hu p33)
   let p35:=fun hu=>k149 hu p34
   let p36:=fun hu=>k394 hu
   let p37:=fun hu=>k147 hu p23
   let p38:=nn (fun hu=>k8 p29 p37 hu)
   let p39:=fun hu=>k197 p38 hu
   let p40:=nn (fun hu=>k42 hu p36 p39)
   let p41:=fun hu=>k288 p40 hu
   let p42:=fun hu=>k166 p23 hu
   let p43:=nn (fun hu=>k84 p41 p42 hu)
   let p44:=fun hu=>k117 hu p43
   k65 p19 p35 p44
  have k626:c 21 ≠ 0 → c 21 ≠ 2 → c 22 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k33 a0 hu a1)
   let p1:=nn (fun hu=>k625 hu p0 a0 a2)
   let p2:=fun hu=>k464 a2 hu p1
   let p3:=fun hu=>k549 hu p2 a0
   let p4:=fun hu=>k182 p0 hu
   let p5:=nn (fun hu=>k62 hu p4 p3)
   let p6:=fun hu=>k313 hu p5
   let p7:=fun hu=>k546 hu p3 p6
   let p8:=fun hu=>k372 hu a2
   let p9:=nn (fun hu=>k9 p6 hu p8)
   let p10:=nn (fun hu=>k518 p9 hu p3)
   let p11:=fun hu=>k355 p10 hu
   let p12:=fun hu=>k431 hu p1
   let p13:=fun hu=>k400 hu p7 p11
   let p14:=nn (fun hu=>k8 p12 hu p13)
   let p15:=fun hu=>k131 p14 hu
   let p16:=nn (fun hu=>k11 p11 p15 hu)
   let p17:=fun hu=>k264 p16 hu
   let p18:=nn (fun hu=>k584 p1 hu p7 p17)
   let p19:=fun hu=>k294 hu p1
   let p20:=fun hu=>k337 p0 hu
   let p21:=fun hu=>k220 hu p1
   let p22:=nn (fun hu=>k54 hu p20 p21)
   let p23:=fun hu=>k133 hu p22
   let p24:=fun hu=>k97 a2 hu
   let p25:=nn (fun hu=>k43 p23 hu p24)
   let p26:=fun hu=>k199 p25 hu
   let p27:=fun hu=>k111 hu a2
   let p28:=fun hu=>k407 hu p26 p27
   let p29:=fun hu=>k203 p9 hu
   let p30:=fun hu=>k195 p16 hu
   let p31:=nn (fun hu=>k79 hu p29 p30)
   let p32:=fun hu=>k143 hu p31
   let p33:=nn (fun hu=>k547 p16 hu p12 p19 p28 p32)
   let p34:=fun hu=>k112 hu p18
   let p35:=nn (fun hu=>k605 p33 p34 hu)
   let p36:=nn (fun hu=>k552 p18 hu p35)
   let p37:=fun hu=>k391 hu
   let p38:=fun hu=>k165 hu p35
   let p39:=nn (fun hu=>k64 hu p37 p38)
   let p40:=fun hu=>k159 p39 hu
   k480 p36 p40 p2
  have k627:c 4 ≠ 0 → c 1 ≠ 2 → c 38 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k9 a0 hu a3)
   let p1:=fun hu=>k314 p0 hu
   let p2:=fun hu=>k533 hu a1 a0
   k62 a2 p1 p2
  have k628:c 57 = 2 → c 1 ≠ 2 → c 37 ≠ 2 → c 33 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k54 a3 hu p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=fun hu=>k97 a4 hu
   let p5:=nn (fun hu=>k43 hu p3 p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k344 hu a0
   let p8:=nn (fun hu=>k65 p6 hu p7)
   let p9:=fun hu=>k149 p8 hu
   let p10:=nn (fun hu=>k584 a0 hu a1 a2)
   let p11:=fun hu=>k179 hu p2
   let p12:=fun hu=>k552 p10 p11 hu
   let p13:=fun hu=>k423 hu p12
   let p14:=nn (fun hu=>k436 a4 p3 hu p13)
   let p15:=fun hu=>k272 hu p14
   k66 p0 p9 p15
  have k629:c 18 = 0 → c 56 ≠ 2 → c 57 ≠ 2 → c 21 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 a3 hu
   let p1:=fun hu=>k235 hu a0
   let p2:=fun hu=>k34 a3 hu
   let p3:=fun hu=>k484 hu a1 p1 p2
   let p4:=nn (fun hu=>k54 p0 hu p3)
   let p5:=fun hu=>k103 a0 hu
   let p6:=nn (fun hu=>k94 p5 hu a2)
   k219 p4 p6
  have k630:c 52 ≠ 2 → c 57 ≠ 2 → c 47 ≠ 0 → c 6 ≠ 1 → c 37 ≠ 2 → c 21 = 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k611 hu a4 a3 a2
   let p1:=fun hu=>k423 hu a0
   let p2:=fun hu=>k610 hu a2 p1 a6
   let p3:=nn (fun hu=>k80 hu p0 p2)
   let p4:=fun hu=>k259 hu p3
   let p5:=fun hu=>k612 a4 p2 a3 a2 hu a0
   let p6:=fun hu=>k629 hu p5 a1 a5
   let p7:=fun hu=>k256 hu p3
   let p8:=nn (fun hu=>k59 p7 hu a4)
   let p9:=fun hu=>k227 hu p8
   let p10:=nn (fun hu=>k31 p6 p9 hu)
   let p11:=fun hu=>k114 hu p10
   let p12:=nn (fun hu=>k30 p4 hu p11)
   let p13:=fun hu=>k285 a5 hu
   let p14:=nn (fun hu=>k92 p13 hu p5)
   let p15:=fun hu=>k251 hu p14
   let p16:=fun hu=>k237 hu p10
   let p17:=nn (fun hu=>k24 hu p15 p16)
   let p18:=fun hu=>k276 p17 hu
   k544 p12 p18 a0
  have k631:c 6 = 2 → c 37 ≠ 2 → c 21 = 0 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k357 hu a0
   let p2:=fun hu=>k336 a2 hu
   let p3:=fun hu=>k628 hu p1 a1 p2 a3
   let p4:=fun hu=>k181 a2 hu
   let p5:=fun hu=>k372 hu a3
   let p6:=nn (fun hu=>k627 hu p1 p4 p5)
   let p7:=fun hu=>k202 p6 hu
   let p8:=fun hu=>k13 hu a0
   let p9:=fun hu=>k111 hu a3
   let p10:=nn (fun hu=>k630 hu p3 p7 p8 a1 a2 p9)
   let p11:=fun hu=>k165 hu p10
   let p12:=nn (fun hu=>k64 hu p0 p11)
   let p13:=fun hu=>k159 p12 hu
   let p14:=fun hu=>k305 hu p10
   let p15:=fun hu=>k34 a2 hu
   let p16:=fun hu=>k195 a0 hu
   let p17:=nn (fun hu=>k79 p7 hu p16)
   let p18:=fun hu=>k144 hu p17
   let p19:=nn (fun hu=>k32 hu p18 p9)
   let p20:=fun hu=>k100 hu p19
   let p21:=fun hu=>k138 hu p10
   let p22:=nn (fun hu=>k14 p20 hu p21)
   let p23:=nn (fun hu=>k407 p22 hu p9)
   let p24:=fun hu=>k199 hu p23
   let p25:=fun hu=>k501 hu p13 p14 p3 p15 p24
   let p26:=fun hu=>k68 p23 hu
   let p27:=fun hu=>k490 hu p26 p24
   let p28:=nn (fun hu=>k65 p25 hu p27)
   let p29:=fun hu=>k343 p28 hu
   let p30:=nn (fun hu=>k94 hu p29 p3)
   let p31:=fun hu=>k292 hu p30
   let p32:=fun hu=>k421 hu p27
   let p33:=fun hu=>k116 p28 hu
   let p34:=nn (fun hu=>k84 p32 p33 hu)
   let p35:=fun hu=>k167 hu p34
   let p36:=nn (fun hu=>k53 p31 hu p35)
   let p37:=fun hu=>k394 hu
   let p38:=fun hu=>k289 hu p34
   let p39:=nn (fun hu=>k42 hu p37 p38)
   let p40:=fun hu=>k196 hu p39
   k558 p36 p40 a1 p1
  have k632:c 42 = 1 → c 49 ≠ 0 → c 17 ≠ 2 → c 32 ≠ 1 → c 57 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 hu a0
   let p1:=fun hu=>k501 hu a1 a2 a4 a5 p0
   let p2:=fun hu=>k68 a0 hu
   let p3:=fun hu=>k490 hu p2 p0
   let p4:=nn (fun hu=>k65 p1 hu p3)
   let p5:=fun hu=>k343 p4 hu
   let p6:=nn (fun hu=>k94 hu p5 a4)
   let p7:=fun hu=>k292 hu p6
   let p8:=fun hu=>k421 hu p3
   let p9:=fun hu=>k116 p4 hu
   let p10:=nn (fun hu=>k84 p8 p9 hu)
   let p11:=fun hu=>k167 hu p10
   k53 p7 a3 p11
  have k633:c 1 ≠ 2 → c 37 ≠ 2 → c 21 = 0 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k336 a2 hu
   let p2:=fun hu=>k628 hu a0 a1 p1 a3
   let p3:=fun hu=>k181 a2 hu
   let p4:=fun hu=>k372 hu a3
   let p5:=nn (fun hu=>k627 hu a0 p3 p4)
   let p6:=fun hu=>k202 p5 hu
   let p7:=fun hu=>k175 hu p5
   let p8:=nn (fun hu=>k3 p7 hu a0)
   let p9:=fun hu=>k356 p8 hu
   let p10:=fun hu=>k111 hu a3
   let p11:=nn (fun hu=>k630 hu p2 p6 p9 a1 a2 p10)
   let p12:=fun hu=>k165 hu p11
   let p13:=nn (fun hu=>k64 hu p0 p12)
   let p14:=fun hu=>k159 p13 hu
   let p15:=fun hu=>k305 hu p11
   let p16:=fun hu=>k631 hu a1 a2 a3
   let p17:=fun hu=>k624 hu p16 p7
   let p18:=fun hu=>k558 hu p17 a1 a0
   let p19:=fun hu=>k34 a2 hu
   let p20:=fun hu=>k632 hu p14 p15 p18 p2 p19
   let p21:=fun hu=>k407 hu p20 p10
   let p22:=fun hu=>k138 hu p11
   let p23:=nn (fun hu=>k14 hu p21 p22)
   let p24:=fun hu=>k611 hu a1 p9 p6
   let p25:=fun hu=>k610 hu p6 p21 p10
   let p26:=nn (fun hu=>k80 hu p24 p25)
   k139 p23 p26
  have k634:c 6 ≠ 1 → c 48 ≠ 0 → c 7 ≠ 1 → c 6 ≠ 2 → c 37 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k11 hu a0 a3)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k611 hu a4 a0 p1
   let p3:=fun hu=>k610 hu p1 a2 a5
   k80 a1 p2 p3
  have k635:c 7 ≠ 1 → c 52 = 2 → c 57 ≠ 2 → c 1 = 2 → c 6 ≠ 2 → c 37 ≠ 2 → c 21 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k165 hu a1
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k305 hu a1
   let p5:=fun hu=>k138 hu a1
   let p6:=nn (fun hu=>k14 hu a0 p5)
   let p7:=fun hu=>k139 p6 hu
   let p8:=fun hu=>k111 hu a7
   let p9:=nn (fun hu=>k634 hu p7 a0 a4 a5 p8)
   let p10:=nn (fun hu=>k615 p9 a5 a3 a0 a2 hu a7)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k501 hu p3 p4 a2 a6 p11
   let p13:=fun hu=>k386 hu
   let p14:=nn (fun hu=>k436 a7 p11 hu a0)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k66 p13 hu p15)
   let p17:=fun hu=>k149 hu p16
   let p18:=fun hu=>k394 hu
   let p19:=fun hu=>k4 hu a3
   let p20:=fun hu=>k624 hu a4 p19
   let p21:=fun hu=>k131 hu p9
   let p22:=nn (fun hu=>k8 p20 p21 hu)
   let p23:=fun hu=>k197 p22 hu
   let p24:=nn (fun hu=>k42 hu p18 p23)
   let p25:=fun hu=>k288 p24 hu
   let p26:=fun hu=>k263 p9 hu
   let p27:=nn (fun hu=>k59 hu p26 a5)
   let p28:=fun hu=>k324 hu p27
   let p29:=fun hu=>k148 p22 hu
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k166 p30 hu
   let p32:=nn (fun hu=>k84 p25 p31 hu)
   let p33:=fun hu=>k117 hu p32
   k65 p12 p17 p33
  have k636:c 52 = 2 → c 57 ≠ 2 → c 1 = 2 → c 6 ≠ 2 → c 37 ≠ 2 → c 21 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k635 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k101 p0 hu
   let p2:=fun hu=>k111 hu a6
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k143 p3 hu
   let p5:=nn (fun hu=>k407 p0 hu p2)
   let p6:=fun hu=>k391 hu
   let p7:=fun hu=>k165 hu a0
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k159 p8 hu
   let p10:=fun hu=>k305 hu a0
   let p11:=nn (fun hu=>k632 p5 p9 p10 hu a1 a5)
   let p12:=fun hu=>k325 p11 hu
   let p13:=nn (fun hu=>k59 hu p12 a4)
   let p14:=fun hu=>k262 hu p13
   let p15:=nn (fun hu=>k11 p14 hu a3)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k256 p13 hu
   let p18:=fun hu=>k140 p0 hu
   let p19:=nn (fun hu=>k80 p17 p18 hu)
   let p20:=fun hu=>k381 hu p19
   k79 p4 p16 p20
  have k637:c 6 = 1 → c 7 ≠ 1 → c 57 ≠ 2 → c 3 ≠ 0 → c 1 = 2 → c 37 ≠ 2 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k615 a0 a5 a4 a1 a2 hu a6)
   let p1:=fun hu=>k134 hu p0
   let p2:=fun hu=>k97 a6 hu
   let p3:=nn (fun hu=>k43 hu p1 p2)
   let p4:=fun hu=>k309 p3 hu
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k436 a6 p1 hu a1)
   let p7:=fun hu=>k272 hu p6
   let p8:=nn (fun hu=>k66 p5 hu p7)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k131 hu a0
   let p12:=nn (fun hu=>k8 a3 p11 hu)
   let p13:=fun hu=>k197 p12 hu
   let p14:=nn (fun hu=>k42 hu p10 p13)
   let p15:=fun hu=>k288 p14 hu
   let p16:=fun hu=>k263 a0 hu
   let p17:=nn (fun hu=>k59 hu p16 a5)
   let p18:=fun hu=>k324 hu p17
   let p19:=fun hu=>k148 p12 hu
   let p20:=nn (fun hu=>k53 p18 hu p19)
   let p21:=fun hu=>k166 p20 hu
   let p22:=nn (fun hu=>k84 p15 p21 hu)
   let p23:=fun hu=>k117 hu p22
   k65 p4 p9 p23
  have k638:c 57 ≠ 2 → c 37 ≠ 2 → c 21 = 0 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k633 hu a1 a2 a3)
   let p1:=fun hu=>k631 hu a1 a2 a3
   let p2:=fun hu=>k34 a2 hu
   let p3:=fun hu=>k636 hu a0 p0 p1 a1 p2 a3
   let p4:=fun hu=>k423 hu p3
   let p5:=fun hu=>k4 hu p0
   let p6:=fun hu=>k624 hu p1 p5
   let p7:=fun hu=>k637 hu p4 a0 p6 p0 a1 a3
   let p8:=nn (fun hu=>k11 hu p7 p1)
   let p9:=fun hu=>k193 p8 hu
   let p10:=fun hu=>k111 hu a3
   k630 p3 a0 p9 p7 a1 a2 p10
  have k639:c 37 ≠ 2 → c 21 = 0 → c 22 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 a1 hu
   let p1:=nn (fun hu=>k638 hu a0 a1 a2)
   let p2:=fun hu=>k220 hu p1
   let p3:=nn (fun hu=>k54 p0 hu p2)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k386 hu
   let p6:=fun hu=>k97 a2 hu
   let p7:=nn (fun hu=>k43 hu p4 p6)
   let p8:=fun hu=>k309 p7 hu
   let p9:=fun hu=>k344 hu p1
   let p10:=nn (fun hu=>k65 p8 hu p9)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k66 p5 p11 hu)
   let p13:=fun hu=>k272 p12 hu
   let p14:=nn (fun hu=>k436 a2 p4 p13 hu)
   let p15:=fun hu=>k101 p14 hu
   let p16:=fun hu=>k111 hu a2
   let p17:=nn (fun hu=>k32 hu p15 p16)
   let p18:=fun hu=>k143 p17 hu
   let p19:=fun hu=>k179 hu p3
   let p20:=nn (fun hu=>k423 p14 hu)
   let p21:=fun hu=>k552 hu p19 p20
   let p22:=fun hu=>k105 hu p1
   let p23:=nn (fun hu=>k31 p21 hu p22)
   let p24:=fun hu=>k227 p23 hu
   let p25:=nn (fun hu=>k59 hu p24 a0)
   let p26:=fun hu=>k262 hu p25
   let p27:=fun hu=>k631 hu a0 a1 a2
   let p28:=nn (fun hu=>k11 p26 hu p27)
   let p29:=fun hu=>k194 p28 hu
   let p30:=fun hu=>k256 p25 hu
   let p31:=fun hu=>k140 p14 hu
   let p32:=nn (fun hu=>k80 p30 p31 hu)
   let p33:=fun hu=>k381 hu p32
   k79 p18 p29 p33
  have k640:c 7 = 1 → c 48 ≠ 2 → c 18 ≠ 2 → c 37 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k423 a0 hu)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k64 hu p0 p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k305 hu p1
   let p6:=nn (fun hu=>k623 a0 a1 a2 p5 hu a4)
   let p7:=fun hu=>k464 a4 hu p6
   let p8:=fun hu=>k480 hu p4 p7
   let p9:=fun hu=>k552 hu p8 p1
   let p10:=fun hu=>k140 a0 hu
   let p11:=nn (fun hu=>k80 hu p10 a1)
   let p12:=fun hu=>k259 hu p11
   let p13:=nn (fun hu=>k30 p12 hu p5)
   let p14:=fun hu=>k113 p13 hu
   k31 p9 p14 a2
  have k641:c 57 = 2 → c 7 ≠ 1 → c 33 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k54 a2 hu p0)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k97 a3 hu
   let p4:=nn (fun hu=>k43 hu p2 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k344 hu a0
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k386 hu
   let p9:=nn (fun hu=>k436 a3 p2 hu a1)
   let p10:=fun hu=>k272 hu p9
   let p11:=nn (fun hu=>k66 p8 hu p10)
   k149 p7 p11
  have k642:c 1 = 0 → c 38 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=fun hu=>k4 a0 hu
   k627 p0 p1 a1 a2
  have k643:c 32 = 1 → c 51 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k147 hu a0
   let p5:=nn (fun hu=>k8 a2 p4 hu)
   let p6:=fun hu=>k197 p5 hu
   k42 p2 p3 p6
  have k644:c 18 = 0 → c 57 ≠ 2 → c 7 ≠ 1 → c 48 ≠ 2 → c 18 ≠ 2 → c 21 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k629 a0 hu a1 a5)
   let p1:=fun hu=>k235 hu a0
   let p2:=nn (fun hu=>k587 p0 p1 a4 hu)
   let p3:=fun hu=>k138 hu p2
   let p4:=nn (fun hu=>k14 hu a2 p3)
   let p5:=fun hu=>k139 p4 hu
   let p6:=fun hu=>k112 hu a0
   let p7:=fun hu=>k305 hu p2
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k260 p8 hu
   k80 p5 p9 a3
  have k645:c 44 = 0 → c 24 ≠ 2 → c 9 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k358 hu a0
   let p2:=nn (fun hu=>k40 p1 hu a1)
   let p3:=fun hu=>k206 p2 hu
   let p4:=fun hu=>k367 hu a0
   let p5:=nn (fun hu=>k36 p4 a3 hu)
   let p6:=fun hu=>k241 p5 hu
   let p7:=nn (fun hu=>k58 hu p3 p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=fun hu=>k187 hu a0
   let p10:=fun hu=>k589 p9 hu
   let p11:=nn (fun hu=>k28 p8 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=nn (fun hu=>k16 a2 p12 hu)
   let p14:=fun hu=>k378 p13 hu
   let p15:=nn (fun hu=>k626 hu p14 p5)
   let p16:=nn (fun hu=>k639 hu p15 p5)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k228 hu p16
   let p19:=fun hu=>k61 hu p16
   let p20:=fun hu=>k640 hu p17 p18 p19 p5
   let p21:=fun hu=>k336 p15 hu
   let p22:=fun hu=>k641 hu p20 p21 p5
   let p23:=fun hu=>k644 hu p22 p20 p17 p18 p15
   let p24:=nn (fun hu=>k31 p23 hu p18)
   let p25:=fun hu=>k104 p24 hu
   let p26:=nn (fun hu=>k94 hu p25 p22)
   let p27:=fun hu=>k342 hu p26
   let p28:=fun hu=>k292 hu p26
   let p29:=fun hu=>k326 hu p16
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k264 hu p16
   let p32:=fun hu=>k181 p15 hu
   let p33:=fun hu=>k372 hu p5
   let p34:=fun hu=>k642 hu p32 p33
   let p35:=fun hu=>k624 hu p31 p34
   let p36:=nn (fun hu=>k643 p30 hu p35)
   let p37:=fun hu=>k117 hu p36
   let p38:=nn (fun hu=>k65 p27 hu p37)
   let p39:=fun hu=>k149 p38 hu
   let p40:=nn (fun hu=>k66 p0 p39 hu)
   let p41:=fun hu=>k310 hu p38
   let p42:=nn (fun hu=>k436 p5 p41 hu p20)
   k272 p40 p42
  have k646:c 11 ≠ 2 → c 44 ≠ 0 → c 14 ≠ 2 → c 2 ≠ 1 → c 43 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k604 hu a0 a3 a4
   let p1:=nn (fun hu=>k25 p0 hu a2)
   let p2:=fun hu=>k266 hu p1
   let p3:=nn (fun hu=>k22 hu p2 a0)
   let p4:=fun hu=>k184 hu p3
   let p5:=fun hu=>k188 p1 hu
   let p6:=nn (fun hu=>k71 a1 p5 hu)
   let p7:=fun hu=>k255 hu p6
   k19 p4 a5 p7
  have k647:c 29 = 0 → c 46 ≠ 0 → c 55 ≠ 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=nn (fun hu=>k89 p0 hu a2)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k76 a1 p2 hu)
   let p4:=fun hu=>k172 hu p3
   let p5:=fun hu=>k364 hu a0
   let p6:=fun hu=>k216 hu a4
   let p7:=fun hu=>k645 hu p4 p5 p6
   let p8:=fun hu=>k270 hu p3
   let p9:=fun hu=>k352 hu p1
   let p10:=fun hu=>k127 a0 hu
   let p11:=fun hu=>k333 hu a4
   let p12:=nn (fun hu=>k646 hu p7 p8 p9 p10 p11)
   let p13:=fun hu=>k126 p12 hu
   let p14:=nn (fun hu=>k45 hu a3 p13)
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k603 hu
   let p17:=nn (fun hu=>k28 p15 hu p16)
   let p18:=fun hu=>k374 p17 hu
   let p19:=fun hu=>k308 p12 hu
   let p20:=nn (fun hu=>k56 hu p18 p19)
   let p21:=fun hu=>k273 hu p20
   let p22:=fun hu=>k349 p17 hu
   let p23:=nn (fun hu=>k69 p10 p22 hu)
   let p24:=fun hu=>k300 hu p23
   k5 p21 p9 p24
  have k648:c 14 = 2 → c 2 ≠ 1 → c 46 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k76 a2 hu p3)
   let p5:=fun hu=>k245 p4 hu
   k89 p2 p5 a3
  have k649:c 9 ≠ 0 → c 46 ≠ 0 → c 55 ≠ 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k647 hu a1 a2 a3 a4
   let p1:=fun hu=>k282 hu a4
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k366 hu p2
   let p4:=nn (fun hu=>k16 a0 hu p3)
   let p5:=fun hu=>k155 p4 hu
   let p6:=fun hu=>k603 hu
   let p7:=nn (fun hu=>k28 hu p5 p6)
   let p8:=fun hu=>k316 p7 hu
   let p9:=nn (fun hu=>k45 p8 a3 hu)
   let p10:=fun hu=>k126 hu p9
   let p11:=fun hu=>k348 p7 hu
   let p12:=fun hu=>k129 p2 hu
   let p13:=nn (fun hu=>k69 p11 hu p12)
   let p14:=fun hu=>k299 hu p13
   let p15:=fun hu=>k648 hu p14 a1 a2
   let p16:=fun hu=>k333 hu a4
   let p17:=nn (fun hu=>k646 p10 hu p15 p14 p11 p16)
   let p18:=fun hu=>k604 hu p10 p14 p11
   let p19:=nn (fun hu=>k25 p18 hu p15)
   let p20:=fun hu=>k269 p19 hu
   let p21:=nn (fun hu=>k76 a1 p20 hu)
   let p22:=fun hu=>k172 hu p21
   let p23:=fun hu=>k216 hu a4
   k645 p17 p22 a0 p23
  have k650:c 28 = 0 → c 55 ≠ 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 a0 hu
   let p1:=nn (fun hu=>k649 hu p0 a1 a2 a3)
   let p2:=fun hu=>k154 p1 hu
   let p3:=fun hu=>k603 hu
   let p4:=nn (fun hu=>k28 p2 hu p3)
   let p5:=fun hu=>k233 p4 hu
   let p6:=fun hu=>k376 p1 hu
   let p7:=fun hu=>k599 p6 hu
   let p8:=fun hu=>k216 hu a3
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k241 p9 hu
   let p11:=nn (fun hu=>k58 hu p5 p10)
   let p12:=fun hu=>k205 hu p11
   let p13:=fun hu=>k118 a0 hu
   let p14:=fun hu=>k162 p4 hu
   let p15:=nn (fun hu=>k83 p13 p14 hu)
   let p16:=fun hu=>k192 hu p15
   let p17:=nn (fun hu=>k40 p12 hu p16)
   let p18:=fun hu=>k359 p17 hu
   let p19:=fun hu=>k369 p9 hu
   let p20:=nn (fun hu=>k71 hu p18 p19)
   let p21:=fun hu=>k187 hu p20
   let p22:=nn (fun hu=>k454 a0 p14 p12 hu)
   let p23:=fun hu=>k270 hu p22
   let p24:=nn (fun hu=>k25 p21 hu p23)
   let p25:=fun hu=>k266 hu p24
   let p26:=fun hu=>k253 hu p20
   let p27:=fun hu=>k333 hu a3
   let p28:=nn (fun hu=>k19 p26 p27 hu)
   let p29:=fun hu=>k186 p28 hu
   let p30:=nn (fun hu=>k22 hu p25 p29)
   let p31:=fun hu=>k306 p30 hu
   let p32:=fun hu=>k374 p4 hu
   let p33:=fun hu=>k349 p4 hu
   let p34:=fun hu=>k647 hu p0 a1 a2 a3
   let p35:=fun hu=>k282 hu a3
   let p36:=nn (fun hu=>k49 p34 p35 hu)
   let p37:=fun hu=>k129 p36 hu
   let p38:=nn (fun hu=>k69 hu p33 p37)
   let p39:=fun hu=>k298 hu p38
   let p40:=fun hu=>k213 hu p24
   let p41:=nn (fun hu=>k5 p39 p40 hu)
   let p42:=fun hu=>k275 p41 hu
   k56 p31 p32 p42
  have k651:c 46 = 2 → c 44 = 0 → c 55 ≠ 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k216 hu a4
   let p2:=nn (fun hu=>k645 a1 p0 hu p1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k187 hu a1
   let p5:=fun hu=>k589 p4 hu
   let p6:=nn (fun hu=>k28 p3 hu p5)
   let p7:=fun hu=>k349 p6 hu
   let p8:=fun hu=>k77 hu a0
   let p9:=fun hu=>k647 hu p8 a2 a3 a4
   let p10:=fun hu=>k282 hu a4
   let p11:=nn (fun hu=>k49 p9 p10 hu)
   let p12:=fun hu=>k129 p11 hu
   let p13:=nn (fun hu=>k69 hu p7 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=fun hu=>k270 hu a0
   let p16:=nn (fun hu=>k25 p4 hu p15)
   let p17:=fun hu=>k213 hu p16
   let p18:=fun hu=>k266 hu p16
   let p19:=fun hu=>k253 hu a1
   let p20:=fun hu=>k333 hu a4
   let p21:=nn (fun hu=>k19 p19 p20 hu)
   let p22:=fun hu=>k186 p21 hu
   let p23:=nn (fun hu=>k22 hu p18 p22)
   let p24:=fun hu=>k306 p23 hu
   let p25:=fun hu=>k374 p6 hu
   let p26:=nn (fun hu=>k56 p24 p25 hu)
   let p27:=fun hu=>k275 hu p26
   k5 p14 p17 p27
  have k652:c 43 = 0 → c 35 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu a0
   let p1:=fun hu=>k603 hu
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k374 p2 hu
   let p4:=fun hu=>k298 hu a0
   let p5:=nn (fun hu=>k5 p4 a2 hu)
   let p6:=fun hu=>k275 p5 hu
   k56 a1 p3 p6
  have k653:c 21 = 0 → c 22 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=nn (fun hu=>k639 hu a0 a1)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k228 hu p1
   let p4:=fun hu=>k61 hu p1
   let p5:=fun hu=>k640 hu p2 p3 p4 a1
   let p6:=fun hu=>k336 a0 hu
   let p7:=fun hu=>k641 hu p5 p6 a1
   let p8:=fun hu=>k644 hu p7 p5 p2 p3 a0
   let p9:=nn (fun hu=>k31 p8 hu p3)
   let p10:=fun hu=>k104 p9 hu
   let p11:=nn (fun hu=>k94 hu p10 p7)
   let p12:=fun hu=>k342 hu p11
   let p13:=fun hu=>k292 hu p11
   let p14:=fun hu=>k326 hu p1
   let p15:=nn (fun hu=>k53 p13 hu p14)
   let p16:=fun hu=>k264 hu p1
   let p17:=fun hu=>k181 a0 hu
   let p18:=fun hu=>k372 hu a1
   let p19:=fun hu=>k642 hu p17 p18
   let p20:=fun hu=>k624 hu p16 p19
   let p21:=nn (fun hu=>k643 p15 hu p20)
   let p22:=fun hu=>k117 hu p21
   let p23:=nn (fun hu=>k65 p12 hu p22)
   let p24:=fun hu=>k149 p23 hu
   let p25:=nn (fun hu=>k66 p0 p24 hu)
   let p26:=fun hu=>k310 hu p23
   let p27:=nn (fun hu=>k436 a1 p26 hu p5)
   k272 p25 p27
  have k654:c 16 = 1 → c 43 ≠ 0 → c 9 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k364 p1 hu
   let p3:=fun hu=>k349 a0 hu
   let p4:=nn (fun hu=>k69 a1 p3 hu)
   let p5:=fun hu=>k129 hu p4
   k49 p2 a3 p5
  have k655:c 16 = 0 → c 44 = 0 → c 50 ≠ 1 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k645 a1 hu p0 a3)
   let p2:=fun hu=>k161 a0 hu
   let p3:=nn (fun hu=>k83 p2 a2 hu)
   k192 p1 p3
  have k656:c 44 = 0 → c 45 = 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a1 hu
   let p1:=fun hu=>k650 hu p0 a2 a3
   let p2:=fun hu=>k330 hu a1
   let p3:=nn (fun hu=>k46 p1 hu p2)
   let p4:=fun hu=>k119 p3 hu
   let p5:=fun hu=>k216 hu a3
   let p6:=fun hu=>k655 hu a0 p4 p5
   let p7:=fun hu=>k187 hu a0
   let p8:=fun hu=>k569 a1 p7 hu
   let p9:=nn (fun hu=>k28 p6 hu p8)
   let p10:=fun hu=>k367 hu a0
   let p11:=nn (fun hu=>k36 p10 p5 hu)
   let p12:=fun hu=>k653 hu p11
   let p13:=nn (fun hu=>k626 p12 hu p11)
   let p14:=fun hu=>k378 hu p13
   let p15:=fun hu=>k282 hu a3
   let p16:=nn (fun hu=>k654 p9 hu p14 p15)
   let p17:=fun hu=>k383 p3 hu
   let p18:=fun hu=>k651 hu a0 p0 a2 a3
   let p19:=nn (fun hu=>k76 hu p17 p18)
   let p20:=fun hu=>k244 p19 hu
   let p21:=nn (fun hu=>k89 p20 hu p0)
   let p22:=fun hu=>k352 hu p21
   let p23:=nn (fun hu=>k652 p16 hu p22)
   let p24:=fun hu=>k306 hu p23
   let p25:=fun hu=>k57 p23 hu
   let p26:=fun hu=>k511 hu p22 p7 p25
   let p27:=fun hu=>k253 hu a0
   let p28:=fun hu=>k333 hu a3
   let p29:=nn (fun hu=>k19 p27 p28 hu)
   let p30:=fun hu=>k186 p29 hu
   k22 p24 p26 p30
  have k657:c 21 = 2 → c 16 = 1 → c 44 ≠ 0 → c 46 ≠ 1 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k378 hu a0
   let p1:=fun hu=>k282 hu a5
   let p2:=nn (fun hu=>k654 a1 hu p0 p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k233 a1 hu
   let p5:=fun hu=>k35 hu a0
   let p6:=fun hu=>k599 p5 hu
   let p7:=fun hu=>k216 hu a5
   let p8:=nn (fun hu=>k36 p6 p7 hu)
   let p9:=fun hu=>k241 p8 hu
   let p10:=nn (fun hu=>k58 hu p4 p9)
   let p11:=fun hu=>k205 hu p10
   let p12:=fun hu=>k369 p8 hu
   let p13:=nn (fun hu=>k71 a2 hu p12)
   let p14:=fun hu=>k359 hu p13
   let p15:=nn (fun hu=>k40 p11 p14 hu)
   let p16:=fun hu=>k172 p15 hu
   let p17:=nn (fun hu=>k76 hu a3 p16)
   let p18:=fun hu=>k244 p17 hu
   let p19:=nn (fun hu=>k89 p18 hu a4)
   let p20:=fun hu=>k352 hu p19
   let p21:=fun hu=>k268 hu p17
   let p22:=fun hu=>k188 hu p13
   let p23:=nn (fun hu=>k25 p21 p22 hu)
   let p24:=fun hu=>k214 hu p23
   k5 p3 p20 p24
  have k658:c 21 ≠ 0 → c 21 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k599 a0 hu
   let p1:=fun hu=>k626 a0 a1 hu
   k36 p0 a2 p1
  have k659:c 16 = 1 → c 45 = 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k656 hu a1 a2 a3
   let p1:=fun hu=>k123 a1 hu
   let p2:=fun hu=>k650 hu p1 a2 a3
   let p3:=fun hu=>k330 hu a1
   let p4:=nn (fun hu=>k46 p2 hu p3)
   let p5:=fun hu=>k383 p4 hu
   let p6:=fun hu=>k657 hu a0 p0 p5 p1 a3
   let p7:=fun hu=>k216 hu a3
   let p8:=nn (fun hu=>k658 hu p6 p7)
   let p9:=fun hu=>k376 hu p8
   let p10:=nn (fun hu=>k649 p9 hu p1 a2 a3)
   let p11:=fun hu=>k268 hu p10
   let p12:=fun hu=>k374 a0 hu
   let p13:=fun hu=>k170 hu p10
   let p14:=fun hu=>k653 p8 hu
   let p15:=nn (fun hu=>k36 hu p7 p14)
   let p16:=fun hu=>k239 p15 hu
   let p17:=fun hu=>k233 a0 hu
   let p18:=nn (fun hu=>k58 p16 p17 hu)
   let p19:=fun hu=>k207 hu p18
   let p20:=nn (fun hu=>k40 p13 hu p19)
   let p21:=fun hu=>k359 p20 hu
   let p22:=fun hu=>k282 hu a3
   let p23:=fun hu=>k155 hu a0
   let p24:=nn (fun hu=>k16 p9 p23 hu)
   let p25:=fun hu=>k366 p24 hu
   let p26:=nn (fun hu=>k49 hu p22 p25)
   let p27:=fun hu=>k127 p26 hu
   let p28:=fun hu=>k349 a0 hu
   let p29:=nn (fun hu=>k69 p27 p28 hu)
   let p30:=fun hu=>k300 hu p29
   let p31:=fun hu=>k458 p11 p12 hu p21 p30
   let p32:=fun hu=>k333 hu a3
   let p33:=nn (fun hu=>k19 p31 p32 hu)
   let p34:=nn (fun hu=>k71 p0 p21 hu)
   k255 p33 p34
  have k660:c 45 = 2 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k659 hu a0 a1 a2
   let p1:=fun hu=>k603 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k316 p2 hu
   let p4:=nn (fun hu=>k45 p3 a1 hu)
   let p5:=fun hu=>k126 hu p4
   let p6:=fun hu=>k656 hu a0 a1 a2
   let p7:=fun hu=>k154 hu p2
   let p8:=fun hu=>k123 a0 hu
   let p9:=nn (fun hu=>k649 p7 hu p8 a1 a2)
   let p10:=fun hu=>k244 p9 hu
   let p11:=nn (fun hu=>k89 p10 hu p8)
   let p12:=fun hu=>k352 hu p11
   let p13:=fun hu=>k348 p2 hu
   let p14:=fun hu=>k333 hu a2
   let p15:=nn (fun hu=>k646 p5 p6 hu p12 p13 p14)
   let p16:=fun hu=>k170 hu p9
   let p17:=fun hu=>k161 p2 hu
   let p18:=fun hu=>k650 hu p8 a1 a2
   let p19:=fun hu=>k330 hu a0
   let p20:=nn (fun hu=>k46 p18 hu p19)
   let p21:=fun hu=>k119 p20 hu
   let p22:=nn (fun hu=>k83 p17 p21 hu)
   let p23:=fun hu=>k192 hu p22
   let p24:=nn (fun hu=>k40 p16 hu p23)
   let p25:=fun hu=>k359 p24 hu
   let p26:=nn (fun hu=>k71 p6 p25 hu)
   k189 p15 p26
  have k661:c 16 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k28 a0 a1 hu)
   k603 p0
  have k662:c 27 ≠ 2 → c 50 ≠ 2 → c 36 ≠ 0 → c 10 ≠ 2 → c 44 = 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k428 a4 hu a2 a1 a0 a3 a5)
   k603 p0
  have k663:c 44 = 2 → c 55 = 2 → c 44 ≠ 1 → c 14 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k429 a3 a0 a2 hu a4 a1)
   k589 a3 p0
  have k664:c 23 = 0 → c 36 ≠ 0 → c 24 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k447 a0 a3 a2 hu a1)
   k603 p0
  have k665:c 22 = 0 → c 55 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k448 hu a0 a2 a1)
   k600 a0 p0
  have k666:c 46 = 1 → c 36 ≠ 0 → c 45 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k459 a0 a3 a1 hu a2)
   k603 p0
  have k667:c 36 ≠ 1 → c 55 = 2 → c 44 ≠ 1 → c 31 ≠ 1 → c 22 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k462 hu a2 a0 a3 a4 a5 a1)
   k602 a3 p0
  have k668:c 55 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 0 → c 11 ≠ 2 → c 43 ≠ 0 → c 9 ≠ 0 → c 27 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k320 a7 hu
   let p1:=fun hu=>k660 hu a6 a7
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k121 p2 hu
   let p4:=nn (fun hu=>k89 p3 hu a0)
   let p5:=fun hu=>k352 hu p4
   let p6:=fun hu=>k333 hu a7
   let p7:=nn (fun hu=>k646 a3 a2 hu p5 a4 p6)
   let p8:=nn (fun hu=>k649 a5 hu a0 a6 a7)
   let p9:=fun hu=>k170 hu p8
   let p10:=nn (fun hu=>k40 p9 hu a1)
   let p11:=fun hu=>k359 p10 hu
   let p12:=nn (fun hu=>k71 a2 p11 hu)
   k189 p7 p12
  have k669:c 16 = 0 → c 54 = 1 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=fun hu=>k106 a0 hu
   let p2:=fun hu=>k346 hu a1
   let p3:=fun hu=>k660 hu p2 a2
   let p4:=nn (fun hu=>k441 a1 hu p1 p3)
   let p5:=fun hu=>k119 p4 hu
   let p6:=nn (fun hu=>k83 p0 p5 hu)
   let p7:=fun hu=>k192 hu p6
   let p8:=fun hu=>k216 hu a2
   let p9:=fun hu=>k655 a0 hu p5 p8
   let p10:=fun hu=>k316 a0 hu
   let p11:=nn (fun hu=>k45 p10 p2 hu)
   let p12:=fun hu=>k126 hu p11
   let p13:=fun hu=>k348 a0 hu
   let p14:=fun hu=>k154 hu a0
   let p15:=nn (fun hu=>k668 hu p7 p9 p12 p13 p14 p2 a2)
   let p16:=nn (fun hu=>k444 a0 a1 p7 hu p9 p15)
   let p17:=fun hu=>k232 a0 hu
   let p18:=fun hu=>k666 hu p17 p3 a1
   let p19:=fun hu=>k246 hu p15
   let p20:=nn (fun hu=>k76 hu p18 p19)
   k268 p16 p20
  have k670:c 55 = 2 → c 54 = 1 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k669 hu a1 a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k282 hu a2
   let p3:=fun hu=>k303 hu a0
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k88 a1 hu
   let p7:=fun hu=>k665 hu a0 p6
   let p8:=fun hu=>k216 hu a2
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k653 hu p9
   let p11:=nn (fun hu=>k658 p10 hu p8)
   let p12:=fun hu=>k378 hu p11
   k654 p1 p5 p12 p2
  have k671:c 44 ≠ 0 → c 54 = 1 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k669 hu a1 a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k320 a2 hu
   let p3:=fun hu=>k346 hu a1
   let p4:=fun hu=>k660 hu p3 a2
   let p5:=nn (fun hu=>k74 hu p2 p4)
   let p6:=fun hu=>k121 p5 hu
   let p7:=fun hu=>k670 hu a1 a2
   let p8:=nn (fun hu=>k89 p6 hu p7)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k657 hu p1 a0 p9 p7 a2
   let p11:=fun hu=>k216 hu a2
   let p12:=nn (fun hu=>k658 hu p10 p11)
   let p13:=fun hu=>k376 hu p12
   let p14:=nn (fun hu=>k649 p13 hu p7 p3 a2)
   let p15:=fun hu=>k268 hu p14
   let p16:=fun hu=>k374 p1 hu
   let p17:=fun hu=>k170 hu p14
   let p18:=fun hu=>k653 p12 hu
   let p19:=nn (fun hu=>k36 hu p11 p18)
   let p20:=fun hu=>k239 p19 hu
   let p21:=fun hu=>k233 p1 hu
   let p22:=nn (fun hu=>k58 p20 p21 hu)
   let p23:=fun hu=>k207 hu p22
   let p24:=nn (fun hu=>k40 p17 hu p23)
   let p25:=fun hu=>k359 p24 hu
   let p26:=fun hu=>k282 hu a2
   let p27:=fun hu=>k155 hu p1
   let p28:=nn (fun hu=>k16 p13 p27 hu)
   let p29:=fun hu=>k366 p28 hu
   let p30:=nn (fun hu=>k49 hu p26 p29)
   let p31:=fun hu=>k127 p30 hu
   let p32:=fun hu=>k349 p1 hu
   let p33:=nn (fun hu=>k69 p31 p32 hu)
   let p34:=fun hu=>k300 hu p33
   let p35:=fun hu=>k458 p15 p16 hu p25 p34
   let p36:=fun hu=>k230 hu a1
   let p37:=nn (fun hu=>k668 p7 p23 a0 hu p31 p13 p3 a2)
   let p38:=fun hu=>k186 hu p37
   k19 p35 p36 p38
  have k672:c 54 = 1 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k669 hu a0 a1
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=nn (fun hu=>k671 hu a0 a1)
   let p3:=fun hu=>k367 hu p2
   let p4:=fun hu=>k216 hu a1
   let p5:=nn (fun hu=>k36 p3 p4 hu)
   let p6:=fun hu=>k653 hu p5
   let p7:=nn (fun hu=>k658 p6 hu p4)
   let p8:=fun hu=>k378 hu p7
   let p9:=fun hu=>k282 hu a1
   let p10:=nn (fun hu=>k654 p1 hu p8 p9)
   let p11:=fun hu=>k320 a1 hu
   let p12:=fun hu=>k346 hu a0
   let p13:=fun hu=>k660 hu p12 a1
   let p14:=nn (fun hu=>k74 hu p11 p13)
   let p15:=fun hu=>k121 p14 hu
   let p16:=fun hu=>k670 hu a0 a1
   let p17:=nn (fun hu=>k89 p15 hu p16)
   let p18:=fun hu=>k352 hu p17
   let p19:=nn (fun hu=>k652 p10 hu p18)
   let p20:=fun hu=>k306 hu p19
   let p21:=fun hu=>k187 hu p2
   let p22:=fun hu=>k57 p19 hu
   let p23:=fun hu=>k511 hu p18 p21 p22
   let p24:=fun hu=>k253 hu p2
   let p25:=fun hu=>k230 hu a0
   let p26:=nn (fun hu=>k19 p24 p25 hu)
   let p27:=fun hu=>k186 p26 hu
   k22 p20 p23 p27
  have k673:c 43 = 0 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k127 hu a0
   let p4:=fun hu=>k282 hu a2
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k366 hu p5
   let p7:=nn (fun hu=>k16 hu p2 p6)
   let p8:=fun hu=>k376 p7 hu
   let p9:=fun hu=>k216 hu a2
   let p10:=nn (fun hu=>k658 p8 hu p9)
   let p11:=fun hu=>k333 hu a2
   let p12:=fun hu=>k672 hu a2
   let p13:=fun hu=>k320 a2 hu
   let p14:=fun hu=>k317 p1 hu
   let p15:=fun hu=>k660 hu p14 a2
   let p16:=nn (fun hu=>k74 hu p13 p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=fun hu=>k570 hu p12 p4 p17 p15
   let p19:=nn (fun hu=>k19 hu p11 p18)
   let p20:=fun hu=>k253 p19 hu
   let p21:=nn (fun hu=>k89 p17 hu a1)
   let p22:=fun hu=>k245 hu p21
   k657 p10 p1 p20 p22 a1 a2
  have k674:c 16 = 1 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k333 hu a2
   let p1:=fun hu=>k672 hu a2
   let p2:=fun hu=>k282 hu a2
   let p3:=fun hu=>k320 a2 hu
   let p4:=fun hu=>k317 a0 hu
   let p5:=fun hu=>k660 hu p4 a2
   let p6:=nn (fun hu=>k74 hu p3 p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=fun hu=>k570 hu p1 p2 p7 p5
   let p9:=nn (fun hu=>k19 hu p0 p8)
   let p10:=fun hu=>k253 p9 hu
   let p11:=nn (fun hu=>k89 p7 hu a1)
   let p12:=fun hu=>k352 hu p11
   let p13:=fun hu=>k673 hu a1 a2
   let p14:=fun hu=>k349 a0 hu
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k300 hu p15
   let p17:=nn (fun hu=>k5 hu p12 p16)
   let p18:=fun hu=>k273 p17 hu
   let p19:=fun hu=>k374 a0 hu
   let p20:=nn (fun hu=>k56 p18 p19 hu)
   let p21:=fun hu=>k308 hu p20
   let p22:=nn (fun hu=>k654 a0 p13 hu p2)
   let p23:=fun hu=>k18 hu p22
   let p24:=nn (fun hu=>k668 a1 hu p10 p21 p13 p23 p4 a2)
   let p25:=fun hu=>k216 hu a2
   let p26:=fun hu=>k378 p22 hu
   let p27:=nn (fun hu=>k658 hu p26 p25)
   let p28:=fun hu=>k653 p27 hu
   let p29:=nn (fun hu=>k36 hu p25 p28)
   let p30:=fun hu=>k239 p29 hu
   let p31:=fun hu=>k212 p17 hu
   let p32:=nn (fun hu=>k458 p31 p19 p9 hu p16)
   let p33:=fun hu=>k359 hu p32
   let p34:=nn (fun hu=>k412 a0 p30 p33 hu)
   k192 p24 p34
  have k675:c 27 ≠ 1 → c 27 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 a2 hu
   let p1:=fun hu=>k660 hu a0 a2
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k672 hu a2
   let p4:=nn (fun hu=>k45 a1 a0 hu)
   let p5:=fun hu=>k347 p4 hu
   let p6:=nn (fun hu=>k87 hu p3 p5)
   k339 p2 p6
  have k676:c 45 = 0 → c 46 ≠ 1 → c 44 ≠ 0 → c 22 ≠ 2 → c 16 = 0 → c 55 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k328 hu a0
   let p1:=fun hu=>k106 a4 hu
   let p2:=fun hu=>k339 a0 hu
   let p3:=nn (fun hu=>k87 p2 a6 hu)
   let p4:=fun hu=>k363 hu p3
   let p5:=nn (fun hu=>k39 p1 hu p4)
   let p6:=fun hu=>k152 p5 hu
   let p7:=nn (fun hu=>k46 p0 p6 hu)
   let p8:=fun hu=>k384 p7 hu
   let p9:=nn (fun hu=>k76 hu a1 p8)
   let p10:=fun hu=>k268 hu p9
   let p11:=nn (fun hu=>k473 a4 p3 hu a3 a5)
   let p12:=fun hu=>k214 p11 hu
   let p13:=nn (fun hu=>k25 p10 hu p12)
   let p14:=fun hu=>k161 a4 hu
   let p15:=fun hu=>k120 p7 hu
   let p16:=nn (fun hu=>k83 p14 hu p15)
   let p17:=fun hu=>k191 hu p16
   let p18:=fun hu=>k426 hu p10 p17 p8
   let p19:=nn (fun hu=>k71 a2 hu p18)
   k188 p13 p19
  have k677:c 55 = 1 → c 22 ≠ 2 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k674 hu a2 a3
   let p1:=nn (fun hu=>k661 hu p0)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k672 hu a3
   let p4:=fun hu=>k245 hu a0
   let p5:=fun hu=>k216 hu a3
   let p6:=nn (fun hu=>k36 hu p5 a1)
   let p7:=fun hu=>k367 p6 hu
   let p8:=fun hu=>k676 hu p4 p7 a1 p1 a2 p3
   let p9:=fun hu=>k122 hu a0
   let p10:=nn (fun hu=>k74 p8 p9 hu)
   let p11:=fun hu=>k341 p10 hu
   let p12:=nn (fun hu=>k87 hu p3 p11)
   let p13:=fun hu=>k229 hu p12
   let p14:=fun hu=>k333 hu a3
   let p15:=nn (fun hu=>k19 p13 p14 hu)
   let p16:=fun hu=>k186 p15 hu
   let p17:=fun hu=>k352 hu a0
   let p18:=fun hu=>k673 hu a2 a3
   let p19:=nn (fun hu=>k646 p16 p7 hu p17 p18 p14)
   let p20:=nn (fun hu=>k648 p19 p17 hu a2)
   let p21:=fun hu=>k382 hu p20
   let p22:=fun hu=>k330 hu p10
   let p23:=nn (fun hu=>k46 p21 hu p22)
   let p24:=fun hu=>k119 p23 hu
   let p25:=fun hu=>k170 hu p20
   let p26:=fun hu=>k255 p15 hu
   let p27:=nn (fun hu=>k71 p7 hu p26)
   let p28:=fun hu=>k359 hu p27
   let p29:=nn (fun hu=>k40 p25 p28 hu)
   let p30:=fun hu=>k192 p29 hu
   k83 p2 p24 p30
  have k678:c 22 ≠ 2 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k672 hu a2
   let p1:=fun hu=>k677 hu a0 a1 a2
   let p2:=nn (fun hu=>k89 hu p1 a1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k320 a2 hu
   let p5:=nn (fun hu=>k74 p3 p4 hu)
   let p6:=fun hu=>k341 p5 hu
   let p7:=nn (fun hu=>k87 hu p0 p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k333 hu a2
   let p10:=nn (fun hu=>k19 p8 p9 hu)
   let p11:=fun hu=>k186 p10 hu
   let p12:=fun hu=>k216 hu a2
   let p13:=nn (fun hu=>k36 hu p12 a0)
   let p14:=fun hu=>k367 p13 hu
   let p15:=fun hu=>k673 hu a1 a2
   let p16:=fun hu=>k301 hu p2
   let p17:=fun hu=>k282 hu a2
   let p18:=nn (fun hu=>k49 p16 p17 hu)
   let p19:=fun hu=>k129 p18 hu
   let p20:=nn (fun hu=>k69 p15 hu p19)
   let p21:=fun hu=>k299 hu p20
   let p22:=fun hu=>k244 hu p2
   let p23:=fun hu=>k648 hu p21 p22 a1
   k646 p11 p14 p23 p21 p15 p9
  have k679:c 2 = 1 → c 43 ≠ 0 → c 55 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k352 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k299 a0 hu
   let p4:=nn (fun hu=>k69 a1 p3 hu)
   let p5:=fun hu=>k129 hu p4
   k49 p2 a3 p5
  have k680:c 46 ≠ 0 → c 11 ≠ 2 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k673 hu a2 a3
   let p1:=fun hu=>k282 hu a3
   let p2:=fun hu=>k679 hu p0 a2 p1
   let p3:=fun hu=>k648 hu p2 a0 a2
   let p4:=fun hu=>k333 hu a3
   let p5:=nn (fun hu=>k646 a1 hu p3 p2 p0 p4)
   let p6:=fun hu=>k604 hu a1 p2 p0
   let p7:=nn (fun hu=>k25 p6 hu p3)
   let p8:=fun hu=>k269 p7 hu
   let p9:=nn (fun hu=>k76 a0 p8 hu)
   let p10:=fun hu=>k172 hu p9
   let p11:=fun hu=>k674 hu a2 a3
   let p12:=nn (fun hu=>k661 hu p11)
   let p13:=fun hu=>k154 hu p12
   let p14:=fun hu=>k216 hu a3
   k645 p5 p10 p13 p14
  have k681:c 45 = 2 → c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k674 hu a1 a2
   let p1:=nn (fun hu=>k661 hu p0)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k672 hu a2
   let p4:=fun hu=>k341 a0 hu
   let p5:=nn (fun hu=>k87 hu p3 p4)
   let p6:=fun hu=>k229 hu p5
   let p7:=fun hu=>k333 hu a2
   let p8:=nn (fun hu=>k19 p6 p7 hu)
   let p9:=fun hu=>k186 p8 hu
   let p10:=nn (fun hu=>k680 hu p9 a1 a2)
   let p11:=fun hu=>k382 hu p10
   let p12:=fun hu=>k330 hu a0
   let p13:=nn (fun hu=>k46 p11 hu p12)
   let p14:=fun hu=>k119 p13 hu
   let p15:=fun hu=>k170 hu p10
   let p16:=fun hu=>k232 p1 hu
   let p17:=nn (fun hu=>k678 hu a1 a2)
   let p18:=fun hu=>k241 p17 hu
   let p19:=nn (fun hu=>k58 p16 hu p18)
   let p20:=fun hu=>k206 hu p19
   let p21:=nn (fun hu=>k40 p15 p20 hu)
   let p22:=fun hu=>k192 p21 hu
   k83 p2 p14 p22
  have k682:c 55 ≠ 2 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu a1
   let p1:=fun hu=>k672 hu a1
   let p2:=fun hu=>k282 hu a1
   let p3:=fun hu=>k320 a1 hu
   let p4:=fun hu=>k681 hu a0 a1
   let p5:=nn (fun hu=>k74 hu p3 p4)
   let p6:=fun hu=>k121 p5 hu
   let p7:=fun hu=>k570 hu p1 p2 p6 p4
   let p8:=nn (fun hu=>k19 hu p0 p7)
   let p9:=fun hu=>k253 p8 hu
   let p10:=nn (fun hu=>k678 hu a0 a1)
   let p11:=fun hu=>k369 p10 hu
   let p12:=nn (fun hu=>k71 p9 hu p11)
   let p13:=fun hu=>k188 hu p12
   let p14:=fun hu=>k184 p8 hu
   let p15:=fun hu=>k674 hu a0 a1
   let p16:=nn (fun hu=>k661 hu p15)
   let p17:=fun hu=>k316 p16 hu
   let p18:=nn (fun hu=>k675 hu p17 a1)
   let p19:=fun hu=>k125 hu p18
   let p20:=nn (fun hu=>k22 p14 p19 hu)
   let p21:=fun hu=>k267 p20 hu
   let p22:=nn (fun hu=>k25 hu p13 p21)
   let p23:=nn (fun hu=>k89 p6 hu a0)
   let p24:=fun hu=>k245 hu p23
   let p25:=fun hu=>k328 hu p5
   let p26:=fun hu=>k106 p16 hu
   let p27:=fun hu=>k339 p5 hu
   let p28:=nn (fun hu=>k87 p27 p1 hu)
   let p29:=fun hu=>k363 hu p28
   let p30:=nn (fun hu=>k39 p26 hu p29)
   let p31:=fun hu=>k152 p30 hu
   let p32:=nn (fun hu=>k46 p25 p31 hu)
   let p33:=fun hu=>k384 p32 hu
   let p34:=nn (fun hu=>k76 hu p24 p33)
   k268 p22 p34
  have k683:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k333 hu a0
   let p1:=fun hu=>k672 hu a0
   let p2:=fun hu=>k282 hu a0
   let p3:=nn (fun hu=>k682 hu a0)
   let p4:=fun hu=>k90 hu p3
   let p5:=fun hu=>k123 hu p3
   let p6:=fun hu=>k570 hu p1 p2 p4 p5
   let p7:=nn (fun hu=>k19 hu p0 p6)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k87 p8 p1 hu)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k398 hu p9 p3
   let p12:=fun hu=>k303 hu p3
   let p13:=nn (fun hu=>k49 hu p2 p12)
   let p14:=fun hu=>k127 p13 hu
   let p15:=fun hu=>k253 p7 hu
   let p16:=fun hu=>k216 hu a0
   let p17:=fun hu=>k364 hu p13
   let p18:=nn (fun hu=>k435 hu p15 p16 p17 p9 p3)
   let p19:=fun hu=>k653 hu p18
   let p20:=nn (fun hu=>k658 p19 hu p16)
   let p21:=fun hu=>k378 hu p20
   let p22:=fun hu=>k654 hu p14 p21 p2
   let p23:=nn (fun hu=>k661 hu p22)
   let p24:=fun hu=>k232 p23 hu
   let p25:=fun hu=>k369 p18 hu
   let p26:=nn (fun hu=>k71 p15 hu p25)
   let p27:=fun hu=>k353 hu p3
   k662 p10 p11 p24 p6 p26 p27
  have k684:c 10 ≠ 2 → c 10 ≠ 1 → c 46 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k19 hu a1 a0)
   let p1:=fun hu=>k253 p0 hu
   let p2:=fun hu=>k229 p0 hu
   let p3:=fun hu=>k171 hu a2
   let p4:=fun hu=>k332 p0 hu
   let p5:=fun hu=>k683 hu
   let p6:=nn (fun hu=>k51 p4 p5 hu)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k417 hu p3 p1 p7
   let p9:=fun hu=>k123 hu a3
   let p10:=fun hu=>k666 a2 p8 p9 hu
   let p11:=nn (fun hu=>k87 p2 p10 hu)
   let p12:=fun hu=>k347 hu p11
   let p13:=fun hu=>k353 hu a3
   let p14:=fun hu=>k396 a2 hu p11 p13
   let p15:=fun hu=>k662 p12 p14 p8 a0 hu p13
   let p16:=nn (fun hu=>k71 p1 p15 hu)
   let p17:=fun hu=>k412 hu p8 p3 p14
   let p18:=nn (fun hu=>k661 hu p17)
   let p19:=fun hu=>k414 p18 hu p12 p13
   let p20:=fun hu=>k78 a2 hu
   k426 p16 p19 p3 p20
  have k685:c 22 = 2 → c 10 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k20 hu a1
   let p1:=fun hu=>k683 hu
   let p2:=fun hu=>k123 hu a2
   let p3:=fun hu=>k455 hu p0 p1 p2
   let p4:=fun hu=>k231 a1 hu
   let p5:=nn (fun hu=>k87 hu p3 p4)
   let p6:=fun hu=>k90 hu a2
   let p7:=nn (fun hu=>k570 a1 p3 hu p6 p2)
   let p8:=fun hu=>k365 hu p7
   let p9:=fun hu=>k653 hu a0
   let p10:=fun hu=>k38 hu a0
   let p11:=nn (fun hu=>k658 p9 hu p10)
   let p12:=fun hu=>k378 hu p11
   let p13:=nn (fun hu=>k16 hu p8 p12)
   let p14:=fun hu=>k154 p13 hu
   let p15:=nn (fun hu=>k661 p14 hu)
   let p16:=fun hu=>k107 p15 hu
   let p17:=nn (fun hu=>k456 p5 hu p16 p2)
   let p18:=fun hu=>k162 p15 hu
   let p19:=fun hu=>k233 p15 hu
   let p20:=fun hu=>k241 a0 hu
   let p21:=nn (fun hu=>k58 hu p19 p20)
   let p22:=fun hu=>k205 hu p21
   let p23:=fun hu=>k246 hu a2
   k454 p17 p18 p22 p23
  have k686:c 10 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k665 hu a1 p0
   let p2:=fun hu=>k685 hu a0 a1
   let p3:=nn (fun hu=>k36 p1 hu p2)
   let p4:=fun hu=>k240 p3 hu
   let p5:=fun hu=>k368 p3 hu
   let p6:=fun hu=>k683 hu
   k667 p4 a1 p5 p6 p2 p0
  have k687:c 16 = 1 → c 50 ≠ 2 → c 27 ≠ 2 → c 22 ≠ 2 → c 11 ≠ 1 → c 14 ≠ 1 → c 24 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k124 hu p1
   let p3:=nn (fun hu=>k412 a0 hu a6 a1)
   let p4:=fun hu=>k452 hu p3 a3 a7
   let p5:=nn (fun hu=>k25 p4 a5 hu)
   let p6:=fun hu=>k267 hu p5
   k22 p2 a4 p6
  have k688:c 36 ≠ 1 → c 22 ≠ 2 → c 46 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k686 hu a3
   let p1:=nn (fun hu=>k684 p0 hu a2 a3)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k185 p1 hu
   let p4:=fun hu=>k683 hu
   let p5:=nn (fun hu=>k667 a0 a3 p2 p4 a1 hu)
   let p6:=fun hu=>k353 hu a3
   let p7:=fun hu=>k396 a2 hu p5 p6
   let p8:=fun hu=>k347 hu p5
   let p9:=fun hu=>k269 hu a2
   let p10:=fun hu=>k171 hu a2
   let p11:=fun hu=>k78 a2 hu
   let p12:=fun hu=>k687 hu p7 p8 a1 p3 p9 p10 p11
   let p13:=nn (fun hu=>k661 hu p12)
   let p14:=fun hu=>k373 p13 hu
   let p15:=fun hu=>k395 hu p3 p14 p6
   let p16:=fun hu=>k426 hu p15 p10 p11
   let p17:=nn (fun hu=>k71 hu p2 p16)
   let p18:=fun hu=>k358 hu p17
   let p19:=fun hu=>k232 p13 hu
   let p20:=nn (fun hu=>k58 p19 a0 hu)
   let p21:=fun hu=>k207 hu p20
   k40 p18 p10 p21
  have k689:c 22 ≠ 2 → c 46 = 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k688 hu a0 a1 a2)
   let p1:=fun hu=>k240 hu p0
   let p2:=nn (fun hu=>k36 hu p1 a0)
   let p3:=fun hu=>k367 p2 hu
   let p4:=fun hu=>k233 hu p0
   let p5:=nn (fun hu=>k661 hu p4)
   let p6:=fun hu=>k154 hu p5
   let p7:=fun hu=>k435 a0 p3 p1 p6 hu a2
   k665 p2 a2 p7
  have k690:c 46 = 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k686 hu a1
   let p1:=nn (fun hu=>k684 p0 hu a0 a1)
   let p2:=fun hu=>k185 p1 hu
   let p3:=fun hu=>k254 p1 hu
   let p4:=nn (fun hu=>k689 hu a0 a1)
   let p5:=fun hu=>k369 p4 hu
   let p6:=nn (fun hu=>k71 hu p3 p5)
   let p7:=fun hu=>k187 hu p6
   let p8:=fun hu=>k269 hu a0
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k267 hu p9
   let p11:=nn (fun hu=>k22 hu p2 p10)
   let p12:=fun hu=>k124 p11 hu
   let p13:=fun hu=>k683 hu
   let p14:=fun hu=>k217 p4 hu
   let p15:=nn (fun hu=>k51 hu p13 p14)
   let p16:=fun hu=>k281 hu p15
   let p17:=fun hu=>k303 hu a1
   let p18:=nn (fun hu=>k49 p16 hu p17)
   let p19:=fun hu=>k365 hu p18
   let p20:=fun hu=>k653 hu p4
   let p21:=fun hu=>k38 hu p4
   let p22:=nn (fun hu=>k658 p20 hu p21)
   let p23:=fun hu=>k378 hu p22
   let p24:=nn (fun hu=>k16 hu p19 p23)
   let p25:=fun hu=>k154 p24 hu
   let p26:=nn (fun hu=>k661 p25 hu)
   let p27:=fun hu=>k317 p26 hu
   let p28:=nn (fun hu=>k45 p12 p27 hu)
   let p29:=fun hu=>k162 p26 hu
   let p30:=fun hu=>k358 hu p6
   let p31:=fun hu=>k78 a0 hu
   let p32:=fun hu=>k454 hu p29 p30 p31
   let p33:=fun hu=>k107 p26 hu
   let p34:=fun hu=>k123 hu a1
   let p35:=fun hu=>k456 hu p32 p33 p34
   let p36:=fun hu=>k230 p1 hu
   let p37:=nn (fun hu=>k87 p35 p36 hu)
   k347 p28 p37
  have k691:c 22 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k683 hu
   let p1:=fun hu=>k217 a0 hu
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=fun hu=>k303 hu a1
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k365 hu p5
   let p7:=fun hu=>k653 hu a0
   let p8:=fun hu=>k38 hu a0
   let p9:=nn (fun hu=>k658 p7 hu p8)
   let p10:=fun hu=>k378 hu p9
   let p11:=nn (fun hu=>k16 hu p6 p10)
   let p12:=fun hu=>k154 p11 hu
   let p13:=nn (fun hu=>k661 p12 hu)
   let p14:=fun hu=>k317 p13 hu
   let p15:=fun hu=>k690 hu a1
   let p16:=fun hu=>k246 hu a1
   let p17:=nn (fun hu=>k76 hu p15 p16)
   let p18:=fun hu=>k382 hu p17
   let p19:=fun hu=>k107 p13 hu
   let p20:=fun hu=>k123 hu a1
   let p21:=fun hu=>k456 hu p18 p19 p20
   let p22:=fun hu=>k332 hu p2
   let p23:=fun hu=>k455 hu p22 p0 p20
   let p24:=nn (fun hu=>k87 p21 p23 hu)
   let p25:=fun hu=>k347 hu p24
   let p26:=nn (fun hu=>k45 hu p14 p25)
   let p27:=fun hu=>k124 hu p26
   let p28:=fun hu=>k686 hu a1
   let p29:=nn (fun hu=>k19 p22 hu p28)
   let p30:=fun hu=>k185 p29 hu
   let p31:=nn (fun hu=>k22 p27 p30 hu)
   let p32:=fun hu=>k308 p31 hu
   let p33:=fun hu=>k268 hu p17
   let p34:=fun hu=>k422 hu p32 p30 p33
   let p35:=fun hu=>k353 hu a1
   let p36:=nn (fun hu=>k5 hu p34 p35)
   let p37:=fun hu=>k374 p13 hu
   let p38:=nn (fun hu=>k56 hu p37 p32)
   k273 p36 p38
  have k692:c 11 ≠ 1 → c 11 ≠ 0 → c 35 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k22 a1 a0 hu)
   let p1:=fun hu=>k308 p0 hu
   let p2:=nn (fun hu=>k56 hu a2 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k690 hu a3
   let p5:=fun hu=>k246 hu a3
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k268 hu p6
   let p8:=fun hu=>k422 hu p1 a0 p7
   let p9:=fun hu=>k353 hu a3
   k5 p3 p8 p9
  have k693:c 44 = 1 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu a0
   let p1:=fun hu=>k691 hu a2
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k347 hu a1
   let p4:=fun hu=>k398 hu a1 a2
   let p5:=fun hu=>k231 hu a1
   let p6:=fun hu=>k353 hu a2
   let p7:=nn (fun hu=>k662 p3 p4 hu p5 a0 p6)
   k239 p2 p7
  have k694:c 16 = 1 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k693 hu a1 a2
   let p1:=fun hu=>k690 hu a2
   let p2:=fun hu=>k246 hu a2
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k231 hu a1
   let p6:=fun hu=>k397 hu p0 p4 p5
   let p7:=fun hu=>k317 a0 hu
   let p8:=fun hu=>k347 hu a1
   let p9:=nn (fun hu=>k45 hu p7 p8)
   let p10:=fun hu=>k124 hu p9
   let p11:=fun hu=>k374 a0 hu
   k692 p6 p10 p11 a2
  have k695:c 54 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k690 hu a1
   let p1:=fun hu=>k246 hu a1
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=fun hu=>k694 hu a0 a1
   let p5:=nn (fun hu=>k661 hu p4)
   let p6:=fun hu=>k161 p5 hu
   let p7:=fun hu=>k398 hu a0 a1
   let p8:=nn (fun hu=>k83 p6 hu p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=nn (fun hu=>k40 p3 p9 hu)
   let p11:=fun hu=>k232 p5 hu
   let p12:=fun hu=>k693 hu a0 a1
   let p13:=fun hu=>k268 hu p2
   let p14:=fun hu=>k663 hu a1 p12 p13 a0
   let p15:=nn (fun hu=>k71 hu p12 p14)
   let p16:=fun hu=>k367 hu p15
   let p17:=fun hu=>k691 hu a1
   let p18:=nn (fun hu=>k36 p16 hu p17)
   let p19:=fun hu=>k240 p18 hu
   let p20:=nn (fun hu=>k58 p11 p19 hu)
   k207 p10 p20
  have k696:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k695 hu a0
   let p1:=fun hu=>k665 hu a0 p0
   let p2:=fun hu=>k691 hu a0
   let p3:=nn (fun hu=>k36 p1 hu p2)
   let p4:=fun hu=>k240 p3 hu
   let p5:=fun hu=>k368 p3 hu
   let p6:=fun hu=>k683 hu
   k667 p4 a0 p5 p6 p2 p0
  have k697:c 52 ≠ 2 → c 57 = 2 → c 22 = 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a2
   let p1:=fun hu=>k96 a2 hu
   let p2:=fun hu=>k465 hu p1 a0 a3 a1
   let p3:=fun hu=>k433 hu p0 p2
   let p4:=fun hu=>k423 hu a0
   let p5:=nn (fun hu=>k434 a2 hu p2 p4 a1)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k60 hu p5
   let p8:=nn (fun hu=>k485 p3 hu p6 p7 p4 a2)
   let p9:=nn (fun hu=>k605 p8 hu a0)
   let p10:=fun hu=>k227 hu p5
   let p11:=fun hu=>k105 hu a1
   let p12:=nn (fun hu=>k31 hu p10 p11)
   k112 p9 p12
  have k698:c 21 ≠ 1 → c 22 = 1 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k502 hu a0 a1)
   let p1:=nn (fun hu=>k697 hu p0 a1 a2)
   let p2:=nn (fun hu=>k482 p1 hu p0 a1)
   let p3:=fun hu=>k287 hu p2
   let p4:=nn (fun hu=>k33 hu a0 p3)
   let p5:=fun hu=>k336 p4 hu
   let p6:=fun hu=>k481 hu p1 p0 a1
   let p7:=fun hu=>k105 hu p0
   let p8:=nn (fun hu=>k31 hu p6 p7)
   let p9:=nn (fun hu=>k552 p8 hu p1)
   let p10:=fun hu=>k179 p9 hu
   let p11:=fun hu=>k220 hu p0
   k54 p5 p10 p11
  have k699:c 55 = 0 → c 2 ≠ 2 → c 46 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a1)
   let p2:=fun hu=>k213 p1 hu
   let p3:=fun hu=>k244 hu a0
   let p4:=nn (fun hu=>k76 p3 a2 hu)
   let p5:=fun hu=>k270 hu p4
   k25 a3 p2 p5
  have k700:c 55 = 1 → c 45 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k49 hu p0 a2)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k91 a0 hu
   let p4:=fun hu=>k682 p3 hu
   let p5:=fun hu=>k122 hu a0
   let p6:=nn (fun hu=>k74 a1 p5 hu)
   let p7:=fun hu=>k321 hu p6
   k51 p2 p4 p7
  have k701:c 55 = 0 → c 29 ≠ 2 → c 46 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k49 p0 hu a1)
   let p2:=fun hu=>k128 p1 hu
   let p3:=nn (fun hu=>k699 a0 hu a2 a3)
   let p4:=fun hu=>k300 p3 hu
   k69 a4 p2 p4
  have k702:c 44 = 0 → c 22 ≠ 2 → c 14 ≠ 0 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 hu a3
   let p1:=fun hu=>k367 hu a0
   let p2:=nn (fun hu=>k36 p1 hu a1)
   let p3:=nn (fun hu=>k698 hu p2 a1)
   let p4:=fun hu=>k377 hu p3
   let p5:=nn (fun hu=>k16 p0 p4 hu)
   let p6:=fun hu=>k366 p5 hu
   let p7:=fun hu=>k358 hu a0
   let p8:=fun hu=>k232 a3 hu
   let p9:=fun hu=>k240 p2 hu
   let p10:=nn (fun hu=>k58 p8 p9 hu)
   let p11:=fun hu=>k207 hu p10
   let p12:=nn (fun hu=>k40 p7 hu p11)
   let p13:=fun hu=>k171 p12 hu
   let p14:=fun hu=>k348 a3 hu
   let p15:=fun hu=>k701 hu p6 p13 a2 p14
   let p16:=fun hu=>k696 hu
   let p17:=nn (fun hu=>k89 p15 hu p16)
   let p18:=nn (fun hu=>k700 p17 hu p6)
   let p19:=fun hu=>k339 p18 hu
   let p20:=fun hu=>k253 hu a0
   let p21:=fun hu=>k683 hu
   let p22:=fun hu=>k75 p18 hu
   let p23:=fun hu=>k455 hu p20 p21 p22
   k87 p19 p23 a4
  have k703:c 54 = 1 → c 2 ≠ 1 → c 14 ≠ 2 → c 44 ≠ 0 → c 16 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k348 a4 hu
   let p1:=fun hu=>k230 hu a0
   let p2:=nn (fun hu=>k646 hu a3 a2 a1 p0 p1)
   let p3:=fun hu=>k316 a4 hu
   let p4:=fun hu=>k346 hu a0
   let p5:=nn (fun hu=>k45 p3 p4 hu)
   k126 p2 p5
  have k704:c 29 = 2 → c 22 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=fun hu=>k682 p0 hu
   let p2:=fun hu=>k283 a0 hu
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k215 hu p3
   let p5:=fun hu=>k366 hu a0
   let p6:=nn (fun hu=>k16 a2 hu p5)
   let p7:=fun hu=>k377 p6 hu
   let p8:=fun hu=>k698 p7 hu a1
   k36 p4 p8 a1
  have k705:c 22 ≠ 2 → c 44 ≠ 1 → c 14 ≠ 0 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 hu a3
   let p1:=fun hu=>k704 hu a0 p0
   let p2:=fun hu=>k702 hu a0 a2 a3 a4
   let p3:=nn (fun hu=>k71 p2 a1 hu)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k25 a2 hu p4)
   let p6:=fun hu=>k269 p5 hu
   let p7:=fun hu=>k348 a3 hu
   let p8:=fun hu=>k701 hu p1 p6 a2 p7
   let p9:=fun hu=>k696 hu
   let p10:=nn (fun hu=>k89 p8 hu p9)
   let p11:=fun hu=>k213 hu p5
   let p12:=fun hu=>k703 hu p11 p4 p2 a3
   let p13:=nn (fun hu=>k87 hu p12 a4)
   let p14:=fun hu=>k339 hu p13
   k700 p10 p14 p1
  have k706:c 46 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k76 a0 hu a2)
   let p1:=fun hu=>k269 hu p0
   let p2:=nn (fun hu=>k25 a3 p1 hu)
   let p3:=fun hu=>k690 p0 hu
   k648 p2 a1 a0 p3
  have k707:c 44 ≠ 1 → c 14 ≠ 0 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k348 a2 hu
   let p1:=fun hu=>k696 hu
   let p2:=fun hu=>k154 hu a2
   let p3:=nn (fun hu=>k705 hu a0 a1 a2 a3)
   let p4:=fun hu=>k653 hu p3
   let p5:=fun hu=>k38 hu p3
   let p6:=nn (fun hu=>k658 p4 hu p5)
   let p7:=fun hu=>k378 hu p6
   let p8:=nn (fun hu=>k16 p2 hu p7)
   let p9:=fun hu=>k365 p8 hu
   let p10:=fun hu=>k679 hu p0 p1 p9
   let p11:=fun hu=>k369 p3 hu
   let p12:=nn (fun hu=>k71 hu a0 p11)
   let p13:=nn (fun hu=>k645 p12 hu p2 p5)
   let p14:=fun hu=>k172 p13 hu
   let p15:=nn (fun hu=>k706 hu p10 p14 a1)
   let p16:=fun hu=>k382 hu p15
   let p17:=nn (fun hu=>k655 a2 p12 hu p5)
   let p18:=fun hu=>k119 hu p17
   let p19:=nn (fun hu=>k46 p16 p18 hu)
   let p20:=fun hu=>k683 hu
   let p21:=fun hu=>k217 p3 hu
   let p22:=nn (fun hu=>k51 hu p20 p21)
   let p23:=fun hu=>k244 p15 hu
   let p24:=fun hu=>k281 hu p22
   let p25:=nn (fun hu=>k49 p24 p9 hu)
   let p26:=fun hu=>k129 p25 hu
   let p27:=nn (fun hu=>k572 p22 p23 hu p10 p26)
   k330 p19 p27
  have k708:c 46 = 0 → c 24 ≠ 1 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 hu a0
   let p1:=nn (fun hu=>k707 hu p0 a2 a3)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k161 a2 hu
   let p4:=fun hu=>k170 hu a0
   let p5:=nn (fun hu=>k40 p4 a1 hu)
   let p6:=fun hu=>k192 p5 hu
   let p7:=nn (fun hu=>k83 p3 hu p6)
   let p8:=fun hu=>k119 hu p7
   let p9:=fun hu=>k106 a2 hu
   let p10:=fun hu=>k382 hu a0
   let p11:=nn (fun hu=>k46 p10 p8 hu)
   let p12:=fun hu=>k330 p11 hu
   let p13:=fun hu=>k441 hu p8 p9 p12
   let p14:=fun hu=>k244 a0 hu
   let p15:=fun hu=>k696 hu
   let p16:=nn (fun hu=>k89 p14 hu p15)
   let p17:=fun hu=>k302 hu p16
   let p18:=fun hu=>k570 hu p13 p17 p14 p12
   let p19:=nn (fun hu=>k19 hu p2 p18)
   let p20:=nn (fun hu=>k87 hu p13 a3)
   k229 p19 p20
  have k709:c 14 ≠ 0 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k707 hu a0 a1 a2)
   let p1:=fun hu=>k254 hu p0
   let p2:=fun hu=>k368 hu p0
   let p3:=fun hu=>k154 hu a1
   let p4:=fun hu=>k188 hu p0
   let p5:=nn (fun hu=>k25 a0 p4 hu)
   let p6:=fun hu=>k359 hu p0
   let p7:=fun hu=>k708 hu p6 a1 a2
   let p8:=fun hu=>k696 hu
   let p9:=nn (fun hu=>k648 p5 hu p7 p8)
   let p10:=fun hu=>k348 a1 hu
   let p11:=nn (fun hu=>k679 p9 p10 p8 hu)
   let p12:=fun hu=>k365 hu p11
   let p13:=nn (fun hu=>k16 p3 p12 hu)
   let p14:=fun hu=>k378 p13 hu
   let p15:=nn (fun hu=>k658 hu p14 p2)
   let p16:=fun hu=>k653 p15 hu
   let p17:=nn (fun hu=>k36 hu p2 p16)
   let p18:=fun hu=>k215 p17 hu
   let p19:=fun hu=>k683 hu
   let p20:=nn (fun hu=>k51 p18 p19 hu)
   let p21:=fun hu=>k334 hu p20
   let p22:=nn (fun hu=>k19 hu p1 p21)
   let p23:=fun hu=>k270 p5 hu
   let p24:=nn (fun hu=>k76 p7 hu p23)
   let p25:=fun hu=>k383 hu p24
   let p26:=fun hu=>k106 a1 hu
   let p27:=fun hu=>k321 p20 hu
   let p28:=fun hu=>k441 hu p25 p26 p27
   let p29:=nn (fun hu=>k87 hu p28 a2)
   k229 p22 p29
  have k710:c 31 = 2 → c 2 = 1 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k352 a1 hu
   let p1:=fun hu=>k696 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k373 a2 hu
   let p5:=fun hu=>k334 hu a0
   let p6:=nn (fun hu=>k709 hu a2 a3)
   let p7:=fun hu=>k26 p6 hu
   let p8:=fun hu=>k7 a1 hu
   let p9:=fun hu=>k467 hu p4 p5 p7 a3 p8 p1
   let p10:=fun hu=>k321 a0 hu
   k74 p3 p9 p10
  have k711:c 2 = 1 → c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a1
   let p1:=fun hu=>k348 a1 hu
   let p2:=fun hu=>k696 hu
   let p3:=nn (fun hu=>k679 a0 p1 p2 hu)
   let p4:=fun hu=>k365 hu p3
   let p5:=nn (fun hu=>k16 p0 p4 hu)
   let p6:=fun hu=>k378 p5 hu
   let p7:=nn (fun hu=>k709 hu a1 a2)
   let p8:=fun hu=>k187 p7 hu
   let p9:=fun hu=>k683 hu
   let p10:=fun hu=>k710 hu a0 a1 a2
   let p11:=nn (fun hu=>k51 hu p9 p10)
   let p12:=fun hu=>k332 hu p11
   let p13:=fun hu=>k373 a1 hu
   let p14:=fun hu=>k7 a0 hu
   let p15:=nn (fun hu=>k395 p7 hu p13 p14)
   let p16:=fun hu=>k185 hu p15
   let p17:=nn (fun hu=>k19 p12 p16 hu)
   let p18:=fun hu=>k255 p17 hu
   let p19:=nn (fun hu=>k71 p8 hu p18)
   let p20:=fun hu=>k368 hu p19
   let p21:=nn (fun hu=>k658 hu p6 p20)
   let p22:=fun hu=>k215 hu p11
   let p23:=nn (fun hu=>k36 p22 p20 hu)
   k653 p21 p23
  have k712:c 16 = 0 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k348 a0 hu
   let p1:=nn (fun hu=>k709 hu a0 a1)
   let p2:=fun hu=>k212 hu p1
   let p3:=fun hu=>k711 hu a0 a1
   let p4:=nn (fun hu=>k5 p2 p3 hu)
   let p5:=fun hu=>k300 p4 hu
   let p6:=nn (fun hu=>k69 p0 hu p5)
   let p7:=fun hu=>k128 hu p6
   let p8:=fun hu=>k187 p1 hu
   let p9:=fun hu=>k26 p1 hu
   let p10:=fun hu=>k703 hu p3 p9 p8 a0
   let p11:=nn (fun hu=>k87 hu p10 a1)
   let p12:=fun hu=>k229 hu p11
   let p13:=nn (fun hu=>k604 p1 hu p3 p0)
   let p14:=fun hu=>k186 hu p13
   let p15:=nn (fun hu=>k19 p12 hu p14)
   let p16:=fun hu=>k254 p15 hu
   let p17:=nn (fun hu=>k71 p8 p16 hu)
   let p18:=fun hu=>k369 hu p17
   let p19:=fun hu=>k154 hu a0
   let p20:=fun hu=>k704 hu p18 p19
   let p21:=nn (fun hu=>k49 hu p7 p20)
   let p22:=fun hu=>k301 p21 hu
   let p23:=fun hu=>k339 hu p11
   let p24:=fun hu=>k700 hu p23 p20
   let p25:=fun hu=>k696 hu
   k89 p22 p24 p25
  have k713:c 10 = 1 → c 11 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k712 hu a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k230 a0 hu
   let p3:=nn (fun hu=>k87 hu p2 a2)
   let p4:=fun hu=>k345 hu p3
   let p5:=fun hu=>k185 a0 hu
   let p6:=nn (fun hu=>k22 a1 p5 hu)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k45 p4 hu p7)
   k317 p1 p8
  have k714:c 2 = 2 → c 10 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k712 hu a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k374 p1 hu
   let p3:=fun hu=>k275 a0 hu
   let p4:=nn (fun hu=>k56 hu p2 p3)
   let p5:=fun hu=>k306 hu p4
   let p6:=fun hu=>k713 hu p5 a2
   let p7:=nn (fun hu=>k19 hu p6 a1)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k87 p8 hu a2)
   let p10:=fun hu=>k340 hu p9
   let p11:=fun hu=>k332 p7 hu
   let p12:=fun hu=>k353 a0 hu
   let p13:=fun hu=>k682 p12 hu
   let p14:=nn (fun hu=>k51 p11 p13 hu)
   let p15:=fun hu=>k321 p14 hu
   let p16:=nn (fun hu=>k74 hu p10 p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=fun hu=>k349 p1 hu
   let p19:=fun hu=>k300 a0 hu
   let p20:=nn (fun hu=>k69 hu p18 p19)
   let p21:=fun hu=>k127 hu p20
   let p22:=fun hu=>k283 hu p14
   let p23:=nn (fun hu=>k49 p21 hu p22)
   let p24:=fun hu=>k302 p23 hu
   k89 p17 p24 p12
  have k715:c 2 ≠ 2 → c 2 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k5 hu a1 a0)
   let p1:=fun hu=>k273 p0 hu
   let p2:=fun hu=>k712 hu a2
   let p3:=nn (fun hu=>k661 p2 hu)
   let p4:=fun hu=>k374 p3 hu
   let p5:=nn (fun hu=>k56 p1 p4 hu)
   let p6:=fun hu=>k308 hu p5
   let p7:=fun hu=>k212 p0 hu
   let p8:=fun hu=>k351 p0 hu
   let p9:=fun hu=>k696 hu
   let p10:=nn (fun hu=>k89 p8 hu p9)
   let p11:=fun hu=>k298 p0 hu
   let p12:=fun hu=>k349 p3 hu
   let p13:=nn (fun hu=>k69 p11 p12 hu)
   let p14:=fun hu=>k129 hu p13
   let p15:=nn (fun hu=>k700 p10 hu p14)
   let p16:=fun hu=>k339 p15 hu
   let p17:=nn (fun hu=>k87 p16 hu a2)
   let p18:=fun hu=>k683 hu
   let p19:=fun hu=>k75 p15 hu
   let p20:=nn (fun hu=>k455 p17 hu p18 p19)
   let p21:=nn (fun hu=>k458 p7 p4 p20 hu a0)
   let p22:=fun hu=>k72 hu p21
   let p23:=fun hu=>k230 hu p17
   let p24:=nn (fun hu=>k646 p6 p22 hu a1 p11 p23)
   let p25:=nn (fun hu=>k648 p24 a1 hu p9)
   let p26:=fun hu=>k170 hu p25
   let p27:=fun hu=>k359 hu p21
   let p28:=fun hu=>k302 hu p10
   let p29:=nn (fun hu=>k49 hu p28 p14)
   let p30:=fun hu=>k281 p29 hu
   let p31:=nn (fun hu=>k51 p30 p18 hu)
   let p32:=fun hu=>k217 hu p31
   let p33:=fun hu=>k417 hu p27 p22 p32
   let p34:=fun hu=>k233 p3 hu
   let p35:=nn (fun hu=>k58 p33 p34 hu)
   let p36:=fun hu=>k207 hu p35
   k40 p26 p27 p36
  have k716:c 2 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k715 hu a0 a1)
   let p1:=nn (fun hu=>k714 p0 hu a1)
   let p2:=fun hu=>k683 hu
   let p3:=fun hu=>k712 hu a1
   let p4:=nn (fun hu=>k661 p3 hu)
   let p5:=fun hu=>k233 p4 hu
   let p6:=fun hu=>k334 p1 hu
   let p7:=nn (fun hu=>k51 hu p2 p6)
   let p8:=fun hu=>k215 hu p7
   let p9:=fun hu=>k374 p4 hu
   let p10:=fun hu=>k275 p0 hu
   let p11:=nn (fun hu=>k56 hu p9 p10)
   let p12:=fun hu=>k306 hu p11
   let p13:=fun hu=>k186 p1 hu
   let p14:=nn (fun hu=>k22 p12 hu p13)
   let p15:=nn (fun hu=>k511 p14 a0 hu p10)
   let p16:=fun hu=>k187 p15 hu
   let p17:=fun hu=>k255 p1 hu
   let p18:=nn (fun hu=>k71 p16 hu p17)
   let p19:=fun hu=>k368 hu p18
   let p20:=nn (fun hu=>k36 p8 p19 hu)
   let p21:=fun hu=>k241 p20 hu
   let p22:=nn (fun hu=>k58 hu p5 p21)
   let p23:=fun hu=>k205 hu p22
   let p24:=fun hu=>k359 hu p18
   let p25:=nn (fun hu=>k40 p23 p24 hu)
   let p26:=fun hu=>k172 p25 hu
   let p27:=fun hu=>k162 p4 hu
   let p28:=fun hu=>k454 hu p27 p23 p26
   let p29:=fun hu=>k107 p4 hu
   let p30:=fun hu=>k268 p15 hu
   let p31:=nn (fun hu=>k76 p30 hu p26)
   let p32:=fun hu=>k383 hu p31
   let p33:=nn (fun hu=>k46 p28 p32 hu)
   let p34:=fun hu=>k330 p33 hu
   let p35:=fun hu=>k456 hu p28 p29 p34
   let p36:=fun hu=>k245 p31 hu
   let p37:=fun hu=>k153 hu p33
   k516 p1 p2 p26 p35 p36 p37
  have k717:c 44 = 1 → c 24 ≠ 2 → c 22 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k40 hu p0 a1)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k368 hu a0
   let p4:=nn (fun hu=>k36 a2 p3 hu)
   let p5:=fun hu=>k241 p4 hu
   k58 p2 a3 p5
  have k718:c 45 ≠ 2 → c 54 = 0 → c 10 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a1
   let p1:=nn (fun hu=>k74 p0 hu a0)
   let p2:=fun hu=>k122 p1 hu
   let p3:=fun hu=>k686 a2 hu
   let p4:=nn (fun hu=>k89 hu p2 p3)
   let p5:=nn (fun hu=>k716 hu a3)
   let p6:=fun hu=>k7 p5 hu
   let p7:=fun hu=>k712 hu a3
   let p8:=nn (fun hu=>k661 p7 hu)
   let p9:=fun hu=>k107 p8 hu
   let p10:=nn (fun hu=>k456 a1 hu p9 a0)
   let p11:=fun hu=>k118 p10 hu
   let p12:=fun hu=>k162 p8 hu
   let p13:=nn (fun hu=>k83 p11 p12 hu)
   let p14:=fun hu=>k192 hu p13
   let p15:=fun hu=>k683 hu
   let p16:=fun hu=>k334 a2 hu
   let p17:=nn (fun hu=>k51 hu p15 p16)
   let p18:=fun hu=>k215 hu p17
   let p19:=fun hu=>k233 p8 hu
   let p20:=fun hu=>k717 hu p14 p18 p19
   let p21:=fun hu=>k255 a2 hu
   let p22:=nn (fun hu=>k71 hu p20 p21)
   let p23:=fun hu=>k187 hu p22
   let p24:=nn (fun hu=>k699 p4 p6 hu p23)
   let p25:=fun hu=>k358 hu p22
   let p26:=nn (fun hu=>k454 p10 p12 p25 hu)
   k78 p24 p26
  have k719:c 44 = 0 → c 28 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k712 hu a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k358 hu a0
   let p4:=fun hu=>k187 hu a0
   let p5:=nn (fun hu=>k716 hu a2)
   let p6:=fun hu=>k213 p5 hu
   let p7:=nn (fun hu=>k25 p4 p6 hu)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k454 hu p2 p3 p8
   let p10:=nn (fun hu=>k46 p9 hu a1)
   let p11:=fun hu=>k352 p5 hu
   let p12:=fun hu=>k696 hu
   let p13:=nn (fun hu=>k89 hu p11 p12)
   let p14:=fun hu=>k7 p5 hu
   let p15:=nn (fun hu=>k699 p13 p14 hu p4)
   k383 p10 p15
  have k720:c 28 ≠ 2 → c 10 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k712 hu a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k719 hu a0 a2
   let p4:=fun hu=>k255 a1 hu
   let p5:=nn (fun hu=>k71 p3 hu p4)
   let p6:=fun hu=>k683 hu
   let p7:=fun hu=>k334 a1 hu
   let p8:=nn (fun hu=>k51 hu p6 p7)
   let p9:=fun hu=>k215 hu p8
   let p10:=fun hu=>k233 p1 hu
   let p11:=nn (fun hu=>k717 p5 hu p9 p10)
   let p12:=fun hu=>k41 hu p11
   let p13:=fun hu=>k172 p11 hu
   let p14:=fun hu=>k454 hu p2 p12 p13
   let p15:=nn (fun hu=>k46 p14 hu a0)
   let p16:=nn (fun hu=>k716 hu a2)
   let p17:=fun hu=>k352 p16 hu
   let p18:=fun hu=>k686 a1 hu
   let p19:=nn (fun hu=>k89 hu p17 p18)
   let p20:=fun hu=>k244 hu p19
   let p21:=nn (fun hu=>k76 p20 hu p13)
   k383 p15 p21
  have k721:c 10 = 2 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k720 hu a0 a1)
   let p1:=fun hu=>k330 p0 hu
   let p2:=fun hu=>k683 hu
   let p3:=fun hu=>k384 p0 hu
   let p4:=nn (fun hu=>k716 hu a1)
   let p5:=fun hu=>k352 p4 hu
   let p6:=fun hu=>k153 hu p0
   let p7:=nn (fun hu=>k516 a0 p2 p3 hu p5 p6)
   k718 p1 p7 a0 a1
  have k722:c 28 = 2 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k716 hu a1)
   let p1:=fun hu=>k352 p0 hu
   let p2:=fun hu=>k696 hu
   let p3:=nn (fun hu=>k89 hu p1 p2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k330 a0 hu
   let p6:=nn (fun hu=>k74 p4 hu p5)
   let p7:=fun hu=>k48 hu a0
   let p8:=fun hu=>k712 hu a1
   let p9:=nn (fun hu=>k661 p8 hu)
   let p10:=fun hu=>k107 p9 hu
   let p11:=fun hu=>k456 hu p7 p10 p5
   let p12:=nn (fun hu=>k87 p11 hu a1)
   k340 p6 p12
  have k723:c 28 = 1 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k716 hu a1)
   let p1:=fun hu=>k352 p0 hu
   let p2:=fun hu=>k696 hu
   let p3:=nn (fun hu=>k89 hu p1 p2)
   let p4:=fun hu=>k7 p0 hu
   let p5:=fun hu=>k383 a0 hu
   let p6:=nn (fun hu=>k699 p3 p4 p5 hu)
   let p7:=fun hu=>k265 hu p6
   let p8:=fun hu=>k713 hu p7 a1
   let p9:=fun hu=>k721 hu a1
   let p10:=nn (fun hu=>k19 hu p8 p9)
   let p11:=fun hu=>k683 hu
   let p12:=fun hu=>k121 hu p3
   let p13:=fun hu=>k329 a0 hu
   let p14:=nn (fun hu=>k74 p12 p13 hu)
   let p15:=fun hu=>k321 hu p14
   let p16:=nn (fun hu=>k51 hu p11 p15)
   k332 p10 p16
  have k724:c 31 = 0 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu a0
   let p1:=fun hu=>k721 hu a1
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=nn (fun hu=>k713 p2 hu a1)
   let p4:=fun hu=>k265 p3 hu
   let p5:=nn (fun hu=>k716 hu a1)
   let p6:=fun hu=>k213 p5 hu
   let p7:=fun hu=>k722 hu a1
   let p8:=fun hu=>k719 hu p7 a1
   let p9:=fun hu=>k254 p2 hu
   let p10:=nn (fun hu=>k71 p8 p9 hu)
   let p11:=fun hu=>k189 hu p10
   k25 p4 p6 p11
  have k725:c 54 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k712 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k722 hu a0
   let p3:=fun hu=>k723 hu a0
   let p4:=nn (fun hu=>k46 hu p3 p2)
   let p5:=fun hu=>k151 hu p4
   let p6:=fun hu=>k724 hu a0
   let p7:=fun hu=>k683 hu
   let p8:=nn (fun hu=>k51 p6 p7 hu)
   let p9:=fun hu=>k321 p8 hu
   let p10:=fun hu=>k441 hu p3 p5 p9
   let p11:=nn (fun hu=>k87 hu p10 a0)
   let p12:=fun hu=>k229 hu p11
   let p13:=fun hu=>k721 hu a0
   let p14:=nn (fun hu=>k19 p12 hu p13)
   let p15:=fun hu=>k254 p14 hu
   let p16:=nn (fun hu=>k716 hu a0)
   let p17:=fun hu=>k7 p16 hu
   let p18:=fun hu=>k696 hu
   let p19:=nn (fun hu=>k470 p1 p2 hu a0 p15 p17 p7 p9 p18)
   let p20:=fun hu=>k719 hu p2 a0
   let p21:=nn (fun hu=>k71 p20 p15 hu)
   k189 p19 p21
  have k726:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k88 a0 hu
   k725 p0
  have k727:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k231 a0 hu
   k721 a0 p0
  have k728:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k341 a0 hu
   k725 p0
  have k729:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k347 a0 hu
   k725 p0
  have k730:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k363 a0 hu
   k725 p0
  have k731:c 16 = 0 → c 31 = 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu a1
   let p1:=nn (fun hu=>k712 a0 hu)
   let p2:=fun hu=>k217 hu a1
   let p3:=fun hu=>k696 hu
   let p4:=nn (fun hu=>k473 a0 p1 hu p2 p3)
   let p5:=fun hu=>k214 p4 hu
   let p6:=nn (fun hu=>k25 a2 hu p5)
   let p7:=fun hu=>k269 p6 hu
   let p8:=fun hu=>k348 a0 hu
   let p9:=fun hu=>k701 hu p0 p7 a2 p8
   let p10:=nn (fun hu=>k89 p9 hu p3)
   let p11:=nn (fun hu=>k700 p10 hu p0)
   let p12:=fun hu=>k726 hu
   let p13:=nn (fun hu=>k676 p11 p7 hu p2 a0 p3 p12)
   let p14:=fun hu=>k358 hu p13
   let p15:=fun hu=>k161 a0 hu
   let p16:=fun hu=>k328 hu p11
   let p17:=fun hu=>k106 a0 hu
   let p18:=fun hu=>k730 hu
   let p19:=nn (fun hu=>k39 p17 hu p18)
   let p20:=fun hu=>k152 p19 hu
   let p21:=nn (fun hu=>k46 p16 p20 hu)
   let p22:=fun hu=>k120 p21 hu
   let p23:=nn (fun hu=>k83 p15 hu p22)
   let p24:=fun hu=>k191 hu p23
   let p25:=nn (fun hu=>k40 p14 p24 hu)
   let p26:=fun hu=>k232 a0 hu
   let p27:=fun hu=>k367 hu p13
   let p28:=nn (fun hu=>k36 p27 hu p2)
   let p29:=fun hu=>k240 p28 hu
   let p30:=nn (fun hu=>k58 p26 p29 hu)
   k207 p25 p30
  have k732:c 31 = 2 → c 10 = 1 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k731 hu a0 a2
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k107 p1 hu
   let p3:=fun hu=>k730 hu
   let p4:=nn (fun hu=>k39 hu p2 p3)
   let p5:=fun hu=>k151 p4 hu
   let p6:=fun hu=>k349 p1 hu
   let p7:=fun hu=>k374 p1 hu
   let p8:=fun hu=>k317 p1 hu
   let p9:=fun hu=>k729 hu
   let p10:=nn (fun hu=>k45 hu p8 p9)
   let p11:=fun hu=>k124 hu p10
   let p12:=fun hu=>k185 a1 hu
   let p13:=nn (fun hu=>k22 p11 p12 hu)
   let p14:=fun hu=>k308 p13 hu
   let p15:=nn (fun hu=>k56 hu p7 p14)
   let p16:=fun hu=>k273 hu p15
   let p17:=fun hu=>k422 hu p14 p12 a2
   let p18:=nn (fun hu=>k5 p16 p17 hu)
   let p19:=fun hu=>k300 p18 hu
   let p20:=nn (fun hu=>k69 hu p6 p19)
   let p21:=fun hu=>k127 hu p20
   let p22:=fun hu=>k283 hu a0
   let p23:=nn (fun hu=>k49 p21 hu p22)
   let p24:=fun hu=>k302 p23 hu
   let p25:=fun hu=>k696 hu
   let p26:=nn (fun hu=>k89 hu p24 p25)
   let p27:=fun hu=>k121 hu p26
   let p28:=fun hu=>k52 hu a0
   let p29:=fun hu=>k21 a1 hu
   let p30:=fun hu=>k476 hu p27 p3 p28 p29
   let p31:=nn (fun hu=>k46 p5 p30 hu)
   let p32:=fun hu=>k244 hu p26
   let p33:=nn (fun hu=>k706 p32 p17 hu a2)
   k384 p31 p33
  have k733:c 2 = 1 → c 11 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k25 a2 p0 hu)
   let p2:=fun hu=>k267 hu p1
   let p3:=nn (fun hu=>k22 hu a1 p2)
   let p4:=fun hu=>k124 p3 hu
   let p5:=fun hu=>k729 hu
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k317 hu p6
   let p8:=nn (fun hu=>k661 hu p7)
   let p9:=fun hu=>k154 hu p8
   let p10:=fun hu=>k348 p8 hu
   let p11:=fun hu=>k696 hu
   let p12:=nn (fun hu=>k679 a0 p10 p11 hu)
   let p13:=fun hu=>k365 hu p12
   let p14:=nn (fun hu=>k16 p9 p13 hu)
   let p15:=fun hu=>k184 hu p3
   let p16:=fun hu=>k727 hu
   let p17:=nn (fun hu=>k19 p15 hu p16)
   let p18:=fun hu=>k254 p17 hu
   let p19:=fun hu=>k352 a0 hu
   let p20:=nn (fun hu=>k89 hu p19 p11)
   let p21:=fun hu=>k121 hu p20
   let p22:=fun hu=>k730 hu
   let p23:=fun hu=>k683 hu
   let p24:=fun hu=>k476 hu p21 p22 p23 p16
   let p25:=fun hu=>k232 p8 hu
   let p26:=fun hu=>k161 p8 hu
   let p27:=fun hu=>k728 hu
   let p28:=fun hu=>k7 a0 hu
   let p29:=nn (fun hu=>k472 p18 p24 p11 a2 p25 p26 p27 p28 hu)
   let p30:=fun hu=>k653 hu p29
   let p31:=nn (fun hu=>k626 p30 hu p29)
   k378 p14 p31
  have k734:c 10 = 1 → c 14 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 a0 hu
   let p1:=fun hu=>k732 hu a0 a1
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k319 p2 hu
   let p4:=fun hu=>k728 hu
   let p5:=nn (fun hu=>k74 p3 hu p4)
   let p6:=fun hu=>k122 p5 hu
   let p7:=fun hu=>k696 hu
   let p8:=nn (fun hu=>k89 hu p6 p7)
   let p9:=fun hu=>k244 hu p8
   let p10:=fun hu=>k185 a0 hu
   let p11:=fun hu=>k733 hu p10 a1
   let p12:=nn (fun hu=>k706 p9 p11 hu a1)
   let p13:=fun hu=>k172 hu p12
   let p14:=fun hu=>k730 hu
   let p15:=fun hu=>k21 a0 hu
   let p16:=fun hu=>k476 hu p3 p14 p0 p15
   let p17:=fun hu=>k384 hu p12
   let p18:=nn (fun hu=>k46 hu p16 p17)
   let p19:=fun hu=>k151 hu p18
   let p20:=nn (fun hu=>k39 p19 hu p14)
   let p21:=fun hu=>k107 hu p20
   let p22:=nn (fun hu=>k661 hu p21)
   let p23:=fun hu=>k154 hu p22
   let p24:=fun hu=>k78 hu p12
   let p25:=fun hu=>k348 p22 hu
   let p26:=nn (fun hu=>k701 p8 hu p24 a1 p25)
   let p27:=nn (fun hu=>k704 p26 hu p23)
   let p28:=fun hu=>k38 hu p27
   let p29:=fun hu=>k645 hu p13 p23 p28
   let p30:=fun hu=>k254 a0 hu
   let p31:=fun hu=>k369 p27 hu
   k71 p29 p30 p31
  have k735:c 2 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k725 hu)
   let p1:=fun hu=>k734 hu a1
   let p2:=fun hu=>k727 hu
   let p3:=nn (fun hu=>k19 hu p1 p2)
   let p4:=fun hu=>k332 p3 hu
   let p5:=fun hu=>k683 hu
   let p6:=nn (fun hu=>k51 p4 p5 hu)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k696 hu
   let p9:=fun hu=>k473 hu p0 a0 p7 p8
   let p10:=nn (fun hu=>k661 p9 hu)
   let p11:=fun hu=>k374 p10 hu
   let p12:=nn (fun hu=>k458 a1 p11 p3 hu a0)
   let p13:=fun hu=>k359 hu p12
   let p14:=fun hu=>k729 hu
   let p15:=fun hu=>k253 p3 hu
   let p16:=fun hu=>k417 hu p13 p15 p7
   let p17:=nn (fun hu=>k662 p14 hu p16 p2 p12 a0)
   let p18:=fun hu=>k192 hu p17
   let p19:=nn (fun hu=>k40 hu p13 p18)
   let p20:=fun hu=>k107 p10 hu
   let p21:=fun hu=>k730 hu
   let p22:=nn (fun hu=>k39 hu p20 p21)
   let p23:=nn (fun hu=>k664 p22 p16 p13 hu)
   let p24:=fun hu=>k383 p23 hu
   let p25:=fun hu=>k188 hu p12
   let p26:=nn (fun hu=>k25 a1 p25 hu)
   let p27:=fun hu=>k270 p26 hu
   let p28:=nn (fun hu=>k76 hu p24 p27)
   k170 p19 p28
  have k736:c 14 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k734 hu a0
   let p1:=fun hu=>k727 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k332 p2 hu
   let p4:=fun hu=>k683 hu
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k731 hu p5 a0
   let p7:=nn (fun hu=>k661 p6 hu)
   let p8:=fun hu=>k107 p7 hu
   let p9:=fun hu=>k730 hu
   let p10:=nn (fun hu=>k39 hu p8 p9)
   let p11:=fun hu=>k151 p10 hu
   let p12:=fun hu=>k349 p7 hu
   let p13:=nn (fun hu=>k735 hu a0)
   let p14:=fun hu=>k300 p13 hu
   let p15:=nn (fun hu=>k69 hu p12 p14)
   let p16:=fun hu=>k127 hu p15
   let p17:=fun hu=>k283 hu p5
   let p18:=nn (fun hu=>k49 p16 hu p17)
   let p19:=fun hu=>k302 p18 hu
   let p20:=fun hu=>k696 hu
   let p21:=nn (fun hu=>k89 hu p19 p20)
   let p22:=fun hu=>k121 hu p21
   let p23:=fun hu=>k476 hu p22 p9 p4 p1
   let p24:=nn (fun hu=>k46 p11 p23 hu)
   let p25:=fun hu=>k244 hu p21
   let p26:=fun hu=>k7 hu p13
   let p27:=nn (fun hu=>k706 p25 p26 hu a0)
   k384 p24 p27
  have k737:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k187 hu a0
   k736 p0
  have k738:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k6 a0 hu
   let p1:=fun hu=>k212 a0 hu
   k735 p0 p1
  have k739:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k268 hu a0
   k736 p0
  have k740:c 16 = 1 → c 43 ≠ 2 → c 29 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=fun hu=>k730 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=nn (fun hu=>k46 p3 hu a3)
   let p5:=fun hu=>k683 hu
   let p6:=fun hu=>k727 hu
   let p7:=nn (fun hu=>k476 p4 hu p1 p5 p6)
   let p8:=fun hu=>k349 a0 hu
   let p9:=nn (fun hu=>k69 hu p8 a1)
   let p10:=fun hu=>k127 hu p9
   let p11:=nn (fun hu=>k49 p10 hu a2)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k696 hu
   let p14:=nn (fun hu=>k89 hu p12 p13)
   k121 p7 p14
  have k741:c 43 ≠ 2 → c 29 ≠ 2 → c 22 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k78 hu a3
   let p1:=fun hu=>k737 hu
   let p2:=fun hu=>k384 hu a3
   let p3:=fun hu=>k740 hu a0 a1 p2
   let p4:=nn (fun hu=>k661 hu p3)
   let p5:=fun hu=>k246 a3 hu
   let p6:=fun hu=>k726 hu
   let p7:=fun hu=>k676 hu p0 p1 a2 p4 p5 p6
   let p8:=fun hu=>k700 hu p7 a1
   let p9:=nn (fun hu=>k89 hu p8 p5)
   let p10:=fun hu=>k301 hu p9
   let p11:=nn (fun hu=>k49 p10 hu a1)
   let p12:=fun hu=>k348 p4 hu
   let p13:=nn (fun hu=>k69 p12 hu a0)
   k128 p11 p13
  have k742:c 2 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k735 a0 hu)
   let p1:=fun hu=>k729 hu
   let p2:=fun hu=>k414 hu p0 p1 a0
   let p3:=nn (fun hu=>k661 p2 hu)
   let p4:=fun hu=>k107 p3 hu
   let p5:=fun hu=>k730 hu
   let p6:=nn (fun hu=>k39 hu p4 p5)
   let p7:=fun hu=>k738 hu
   let p8:=nn (fun hu=>k5 p7 hu a0)
   let p9:=fun hu=>k352 p8 hu
   let p10:=fun hu=>k696 hu
   let p11:=nn (fun hu=>k89 hu p9 p10)
   let p12:=fun hu=>k121 hu p11
   let p13:=fun hu=>k683 hu
   let p14:=fun hu=>k727 hu
   let p15:=fun hu=>k476 hu p12 p5 p13 p14
   let p16:=nn (fun hu=>k46 hu p15 a1)
   k151 p6 p16
  have k743:c 22 ≠ 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k246 a1 hu
   let p1:=fun hu=>k682 p0 hu
   let p2:=fun hu=>k384 hu a1
   let p3:=nn (fun hu=>k742 hu p2)
   let p4:=fun hu=>k300 p3 hu
   let p5:=nn (fun hu=>k741 p4 hu a0 a1)
   let p6:=fun hu=>k283 p5 hu
   let p7:=nn (fun hu=>k51 hu p1 p6)
   let p8:=fun hu=>k319 p7 hu
   let p9:=fun hu=>k730 hu
   let p10:=fun hu=>k727 hu
   let p11:=fun hu=>k476 hu p8 p9 p1 p10
   let p12:=nn (fun hu=>k46 hu p11 p2)
   let p13:=fun hu=>k151 hu p12
   let p14:=nn (fun hu=>k704 p5 a0 hu)
   let p15:=fun hu=>k154 p14 hu
   let p16:=nn (fun hu=>k661 p15 hu)
   let p17:=fun hu=>k107 p16 hu
   k39 p13 p17 p9
  have k744:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k683 hu
   let p1:=fun hu=>k217 a0 hu
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k737 hu
   let p5:=fun hu=>k369 a0 hu
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k727 hu
   k19 p3 p7 p8
  have k745:c 46 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k743 hu a0)
   k744 p0
  have k746:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k739 hu
   let p1:=fun hu=>k745 hu
   let p2:=nn (fun hu=>k76 p0 hu p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k737 hu
   let p5:=fun hu=>k744 hu
   k417 a0 p3 p4 p5
  have k747:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k739 hu
   let p1:=fun hu=>k745 hu
   k76 p0 a0 p1
  have k748:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 a0 hu
   k747 p0
  have k749:c 55 = 1 → False :=fun a0=>
   let p0:=fun hu=>k245 hu a0
   k747 p0
  have k750:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k383 a0 hu
   k747 p0
  have k751:c 55 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k749 hu
   let p1:=fun hu=>k696 hu
   k89 a0 p0 p1
  have k752:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   let p2:=fun hu=>k746 hu
   let p3:=fun hu=>k748 hu
   let p4:=fun hu=>k151 a0 hu
   let p5:=fun hu=>k750 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k120 p6 hu
   k412 p1 p2 p3 p7
  have k753:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k301 a0 hu
   k751 p0
  have k754:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k752 hu
   let p1:=fun hu=>k730 hu
   k39 p0 a0 p1
  have k755:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   k754 p0
  have k756:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k661 p0 hu)
   k755 p1
  have k757:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   k755 p1
  have k758:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k348 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   k755 p1
  have k759:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k373 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   k755 p1
  have k760:c 2 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k735 a0 hu)
   let p1:=fun hu=>k757 hu
   let p2:=fun hu=>k729 hu
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k759 hu
   k395 p0 p4 p5 a0
  have k761:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k744 hu
   let p1:=fun hu=>k756 hu
   k704 a0 p0 p1
  have k762:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k300 hu a0
   k760 p0
  have k763:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k761 hu
   k49 p0 a0 p1
  have k764:c 43 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k758 hu
   let p1:=fun hu=>k762 hu
   k69 p0 a0 p1
  have k765:False :=
   let p0:=nn (fun hu=>k763 hu)
   let p1:=nn (fun hu=>k764 hu)
   k128 p0 p1
  exact k765
