import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27816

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

end PEqualNP.Outside.L_lib_27816

open PEqualNP.Outside.L_lib_27816 in
theorem PEqualNP.Outside.L_lib_27816 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 14), (0, 18), (0, 47), (0, 50), (1, 7), (1, 15), (1, 25), (1, 53), (2, 36), (2, 39), (2, 49), (3, 22), (3, 27), (3, 33), (3, 48), (4, 20), (4, 29), (4, 38), (5, 6), (5, 20), (5, 34), (5, 38), (6, 7), (6, 24), (6, 32), (7, 11), (7, 41), (8, 13), (8, 36), (8, 39), (9, 28), (9, 38), (9, 54), (10, 11), (10, 12), (10, 21), (10, 23), (11, 32), (11, 53), (12, 50), (12, 52), (12, 53), (13, 27), (13, 33), (13, 37), (14, 15), (14, 26), (14, 45), (15, 35), (15, 41), (16, 20), (16, 21), (16, 54), (17, 21), (17, 23), (17, 54), (18, 23), (18, 54), (19, 22), (19, 33), (19, 43), (19, 49), (20, 32), (21, 32), (22, 51), (22, 54), (23, 50), (24, 34), (24, 41), (24, 52), (25, 31), (25, 35), (25, 44), (26, 41), (26, 50), (26, 52), (27, 39), (28, 31), (28, 35), (28, 40), (29, 37), (29, 51), (29, 56), (30, 39), (30, 43), (30, 49), (31, 34), (31, 38), (33, 42), (34, 44), (35, 45), (36, 37), (36, 51), (37, 42), (39, 46), (39, 48), (39, 55), (40, 45), (40, 54), (42, 43), (42, 56), (43, 55), (44, 52), (44, 53), (45, 47), (46, 54), (46, 56), (47, 54), (48, 54), (49, 51), (55, 56)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 17) (col0 54) (col0 n)
  have h : ∀ e ∈ [(0, 14), (0, 18), (0, 47), (0, 50), (1, 7), (1, 15), (1, 25), (1, 53), (2, 36), (2, 39), (2, 49), (3, 22), (3, 27), (3, 33), (3, 48), (4, 20), (4, 29), (4, 38), (5, 6), (5, 20), (5, 34), (5, 38), (6, 7), (6, 24), (6, 32), (7, 11), (7, 41), (8, 13), (8, 36), (8, 39), (9, 28), (9, 38), (9, 54), (10, 11), (10, 12), (10, 21), (10, 23), (11, 32), (11, 53), (12, 50), (12, 52), (12, 53), (13, 27), (13, 33), (13, 37), (14, 15), (14, 26), (14, 45), (15, 35), (15, 41), (16, 20), (16, 21), (16, 54), (17, 21), (17, 23), (17, 54), (18, 23), (18, 54), (19, 22), (19, 33), (19, 43), (19, 49), (20, 32), (21, 32), (22, 51), (22, 54), (23, 50), (24, 34), (24, 41), (24, 52), (25, 31), (25, 35), (25, 44), (26, 41), (26, 50), (26, 52), (27, 39), (28, 31), (28, 35), (28, 40), (29, 37), (29, 51), (29, 56), (30, 39), (30, 43), (30, 49), (31, 34), (31, 38), (33, 42), (34, 44), (35, 45), (36, 37), (36, 51), (37, 42), (39, 46), (39, 48), (39, 55), (40, 45), (40, 54), (42, 43), (42, 56), (43, 55), (44, 52), (44, 53), (45, 47), (46, 54), (46, 56), (47, 54), (48, 54), (49, 51), (55, 56)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 17) (col0 54) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 17 = 0 := perm_left (col0 17) (col0 54)
  have cv0 : c 54 = 1 := perm_right (col0 17) (col0 54) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e56, h⟩ := peel h
  have ⟨e57, h⟩ := peel h
  have ⟨e58, h⟩ := peel h
  have ⟨e59, h⟩ := peel h
  have ⟨e60, h⟩ := peel h
  have ⟨e61, h⟩ := peel h
  have ⟨e62, h⟩ := peel h
  have ⟨e63, h⟩ := peel h
  have ⟨e64, h⟩ := peel h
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
  have e110 := (peel h).1
  have k0 : c 17 ≠ 0 → False := fun h => h cu0
  have k1 : c 54 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k27 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k28 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k32 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k33 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k34 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k35 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k38 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k40 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k41 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k42 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k44 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k45 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k46 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k47 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k49 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k50 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k52 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k53 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k55 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k56 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k60 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k62 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k63 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k64 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k65 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k66 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k67 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k68 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k69 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k70 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k72 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k73 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k74 : c 53 = 1 → c 53 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k76 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k77 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k78 : c 10 = 1 → c 23 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k79 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k80 : c 48 = 1 → c 54 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k81 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k82 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k83 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k84 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k85 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k86 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k87 : c 12 = 0 → c 52 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k88 : c 12 = 1 → c 52 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k89 : c 12 = 2 → c 52 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k90 : c 5 = 0 → c 20 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k91 : c 5 = 1 → c 20 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k92 : c 5 = 2 → c 20 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k93 : c 24 = 0 → c 41 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k94 : c 24 = 1 → c 41 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k95 : c 24 = 2 → c 41 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k96 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k97 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k98 : c 25 = 0 → c 44 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k99 : c 25 = 1 → c 44 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k100 : c 25 = 2 → c 44 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k101 : c 13 = 0 → c 37 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k102 : c 13 = 1 → c 37 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k103 : c 13 = 2 → c 37 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k104 : c 10 = 0 → c 11 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k105 : c 10 = 1 → c 11 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k106 : c 10 = 2 → c 11 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k107 : c 25 = 0 → c 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k108 : c 25 = 1 → c 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k109 : c 25 = 2 → c 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k110 : c 18 = 1 → c 54 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k111 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k112 : c 0 = 0 → c 18 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k113 : c 5 = 0 → c 6 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k114 : c 5 = 1 → c 6 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k115 : c 5 = 2 → c 6 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k116 : c 14 = 0 → c 45 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k117 : c 14 = 1 → c 45 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k118 : c 14 = 2 → c 45 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k119 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k120 : c 15 = 1 → c 41 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k121 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k122 : c 17 = 0 → c 21 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k123 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k124 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k125 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k126 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k127 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k128 : c 18 = 2 → c 23 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k129 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 6 = 1 → c 24 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k131 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k132 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 6 = 1 → c 7 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k135 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k136 : c 11 = 1 → c 53 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k137 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k138 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k139 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k140 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k141 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k142 : c 3 = 2 → c 48 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k143 : c 12 = 0 → c 50 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k144 : c 12 = 1 → c 50 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k145 : c 12 = 2 → c 50 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 11 = 0 → c 32 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k147 : c 11 = 1 → c 32 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k148 : c 11 = 2 → c 32 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k149 : c 45 = 0 → c 47 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k150 : c 45 = 2 → c 47 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k151 : c 34 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k152 : c 34 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k153 : c 34 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k154 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k155 : c 14 = 1 → c 26 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k156 : c 14 = 2 → c 26 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k157 : c 26 = 0 → c 50 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k158 : c 26 = 1 → c 50 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k159 : c 26 = 2 → c 50 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k160 : c 21 = 1 → c 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k161 : c 21 = 2 → c 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k162 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k163 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k164 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k165 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k166 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k167 : c 7 = 0 → c 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k168 : c 7 = 1 → c 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k169 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k170 : c 36 = 0 → c 51 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k171 : c 36 = 1 → c 51 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k172 : c 36 = 2 → c 51 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k173 : c 36 = 0 → c 37 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k174 : c 36 = 1 → c 37 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k175 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k176 : c 22 = 0 → c 51 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k177 : c 22 = 2 → c 51 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k178 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k179 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k180 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k181 : c 2 = 0 → c 49 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k182 : c 2 = 1 → c 49 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k183 : c 2 = 2 → c 49 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k184 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k185 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k186 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k187 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k188 : c 1 = 1 → c 15 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k189 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k190 : c 44 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k191 : c 44 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k192 : c 44 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k193 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k194 : c 19 = 1 → c 49 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k195 : c 19 = 2 → c 49 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k196 : c 12 = 0 → c 53 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k197 : c 12 = 1 → c 53 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k198 : c 12 = 2 → c 53 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k199 : c 0 = 0 → c 50 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k200 : c 0 = 1 → c 50 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k201 : c 0 = 2 → c 50 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k202 : c 46 = 0 → c 56 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k203 : c 46 = 2 → c 56 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k204 : c 42 = 0 → c 56 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k205 : c 42 = 1 → c 56 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k206 : c 42 = 2 → c 56 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k207 : c 24 = 0 → c 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k208 : c 24 = 1 → c 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k209 : c 24 = 2 → c 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k211 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k212 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k213 : c 39 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k214 : c 39 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k215 : c 4 = 0 → c 20 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k216 : c 4 = 2 → c 20 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k217 : c 40 = 0 → c 45 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k218 : c 40 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k219 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k220 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k221 : c 3 = 0 → c 22 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k222 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k223 : c 31 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k224 : c 31 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k225 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k226 : c 39 = 0 → c 55 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k227 : c 39 = 1 → c 55 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k228 : c 39 = 2 → c 55 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k229 : c 44 = 0 → c 53 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k230 : c 44 = 1 → c 53 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k231 : c 44 = 2 → c 53 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k232 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k233 : c 10 = 1 → c 12 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k234 : c 10 = 2 → c 12 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k235 : c 31 = 0 → c 34 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k236 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k237 : c 31 = 2 → c 34 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k238 : c 28 = 0 → c 35 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k239 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k240 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k241 : c 29 = 0 → c 51 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k242 : c 29 = 2 → c 51 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k243 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k244 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k245 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k246 : c 49 = 0 → c 51 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k247 : c 49 = 1 → c 51 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k248 : c 49 = 2 → c 51 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k249 : c 16 = 2 → c 21 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k250 : c 40 = 1 → c 54 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k251 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k252 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k253 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k254 : c 1 = 0 → c 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k255 : c 1 = 1 → c 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k256 : c 1 = 2 → c 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k257 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k258 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k259 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k260 : c 28 = 0 → c 40 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k261 : c 28 = 2 → c 40 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k262 : c 17 = 0 → c 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k263 : c 14 = 0 → c 15 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k264 : c 14 = 1 → c 15 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k265 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k266 : c 28 = 0 → c 31 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k267 : c 28 = 1 → c 31 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k268 : c 28 = 2 → c 31 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k269 : c 3 = 0 → c 27 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k270 : c 3 = 1 → c 27 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k271 : c 3 = 2 → c 27 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k272 : c 6 = 0 → c 32 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k273 : c 6 = 1 → c 32 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k274 : c 6 = 2 → c 32 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k275 : c 16 = 1 → c 54 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k276 : c 29 = 0 → c 56 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k277 : c 29 = 2 → c 56 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k278 : c 9 = 0 → c 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k279 : c 9 = 2 → c 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k280 : c 19 = 0 → c 43 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k281 : c 19 = 1 → c 43 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k282 : c 19 = 2 → c 43 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k283 : c 30 = 0 → c 43 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k284 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k285 : c 30 = 2 → c 43 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k286 : c 26 = 0 → c 41 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k287 : c 26 = 1 → c 41 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k288 : c 26 = 2 → c 41 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k289 : c 4 = 1 → c 29 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k290 : c 24 = 0 → c 52 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k291 : c 24 = 1 → c 52 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k292 : c 24 = 2 → c 52 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k293 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k294 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k295 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k296 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k297 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k298 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k299 : c 30 = 0 → c 49 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k300 : c 30 = 1 → c 49 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k301 : c 30 = 2 → c 49 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k302 : c 10 = 1 → c 21 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k303 : c 10 = 2 → c 21 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k304 : c 9 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k305 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k306 : c 22 = 1 → c 54 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k307 : c 43 = 0 → c 55 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k308 : c 43 = 2 → c 55 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k309 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k310 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k311 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k312 : c 1 = 1 → c 7 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k313 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k314 : c 55 = 0 → c 56 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k315 : c 55 = 1 → c 56 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k316 : c 55 = 2 → c 56 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k317 : c 46 = 1 → c 54 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k318 : c 1 = 0 → c 53 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k319 : c 1 = 1 → c 53 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k320 : c 1 = 2 → c 53 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k321 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k322 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k323 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k324 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k325 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k326 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k327 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k328 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k329 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k330 : c 0 = 1 → c 14 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k331 : c 0 = 2 → c 14 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k332 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k333 : c 8 = 1 → c 36 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k334 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k335 : c 47 = 1 → c 54 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k336 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k337 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k338 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k339 : c 25 = 0 → c 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k340 : c 25 = 1 → c 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k341 : c 25 = 2 → c 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k342 : c 26 = 0 → c 52 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k343 : c 26 = 1 → c 52 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k344 : c 26 = 2 → c 52 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k345 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k346 : c 0 = 2 → c 47 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k347 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k348 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k349 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k350 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k351 : c 2 = 1 → c 36 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k352 : c 2 = 2 → c 36 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k353:c 48 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k80 a0 p0
  have k354:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k110 a0 p0
  have k355:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k111 a0 p0
  have k356:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k122 p0 a0
  have k357:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k250 a0 p0
  have k358:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k262 p0 a0
  have k359:c 16 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k275 a0 p0
  have k360:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k306 a0 p0
  have k361:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k317 a0 p0
  have k362:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k335 a0 p0
  have k363:c 49 = 1 → c 19 ≠ 0 → c 30 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a2)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k194 hu a0
   let p4:=nn (fun hu=>k28 a1 p3 hu)
   let p5:=fun hu=>k282 p4 hu
   k62 p2 a3 p5
  have k364:c 42 = 1 → c 36 = 0 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k214 a2 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k332 hu a1
   let p5:=fun hu=>k338 hu a2
   let p6:=nn (fun hu=>k14 p4 hu p5)
   let p7:=fun hu=>k294 p6 hu
   let p8:=fun hu=>k173 a1 hu
   let p9:=fun hu=>k139 hu a0
   let p10:=nn (fun hu=>k54 p8 p9 hu)
   let p11:=fun hu=>k103 hu p10
   let p12:=nn (fun hu=>k20 hu p7 p11)
   let p13:=fun hu=>k309 p12 hu
   let p14:=fun hu=>k253 hu a2
   let p15:=nn (fun hu=>k40 p13 hu p14)
   let p16:=fun hu=>k270 hu p15
   let p17:=fun hu=>k347 p12 hu
   let p18:=fun hu=>k82 hu a0
   let p19:=nn (fun hu=>k48 p17 p18 hu)
   let p20:=fun hu=>k245 hu p19
   k7 p3 p16 p20
  have k365:c 51 = 2 → c 39 = 2 → c 43 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k177 hu a0
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k186 hu a1
   let p5:=fun hu=>k363 hu p3 p4 a2
   let p6:=fun hu=>k248 hu a0
   let p7:=nn (fun hu=>k68 hu p5 p6)
   let p8:=fun hu=>k181 hu p7
   let p9:=fun hu=>k328 hu a1
   let p10:=nn (fun hu=>k6 p8 hu p9)
   let p11:=fun hu=>k351 p10 hu
   let p12:=fun hu=>k172 hu a0
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k332 hu p13
   let p15:=fun hu=>k338 hu a1
   let p16:=nn (fun hu=>k14 p14 hu p15)
   let p17:=fun hu=>k294 p16 hu
   let p18:=fun hu=>k364 hu p13 a1
   let p19:=nn (fun hu=>k61 hu p18 a3)
   let p20:=fun hu=>k81 hu p19
   let p21:=fun hu=>k210 p19 hu
   let p22:=nn (fun hu=>k62 p21 a2 hu)
   let p23:=fun hu=>k282 hu p22
   let p24:=nn (fun hu=>k28 p3 hu p23)
   let p25:=fun hu=>k258 p24 hu
   let p26:=nn (fun hu=>k48 p20 p25 hu)
   let p27:=fun hu=>k349 hu p26
   let p28:=nn (fun hu=>k20 hu p17 p27)
   let p29:=fun hu=>k309 p28 hu
   let p30:=fun hu=>k353 hu
   let p31:=fun hu=>k214 a1 hu
   let p32:=nn (fun hu=>k67 hu p30 p31)
   let p33:=fun hu=>k141 hu p32
   let p34:=fun hu=>k245 hu p26
   let p35:=nn (fun hu=>k7 p33 hu p34)
   let p36:=fun hu=>k270 p35 hu
   let p37:=fun hu=>k253 hu a1
   k40 p29 p36 p37
  have k366:c 33 = 2 → c 13 ≠ 1 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k214 a2 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k245 hu a0
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k349 hu a0
   let p7:=nn (fun hu=>k20 hu a1 p6)
   let p8:=fun hu=>k309 p7 hu
   let p9:=fun hu=>k253 hu a2
   let p10:=nn (fun hu=>k40 p8 hu p9)
   k270 p5 p10
  have k367:c 33 = 1 → c 19 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k96 p1 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k244 hu a0
   let p5:=nn (fun hu=>k7 a2 p4 hu)
   let p6:=fun hu=>k222 p5 hu
   k32 p2 p3 p6
  have k368:c 38 = 2 → c 28 ≠ 2 → c 41 = 2 → c 25 ≠ 1 → c 35 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k279 hu a0
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k304 p2 hu
   let p4:=nn (fun hu=>k41 p3 hu a1)
   let p5:=fun hu=>k267 p4 hu
   let p6:=fun hu=>k225 hu a0
   let p7:=nn (fun hu=>k45 hu p5 p6)
   let p8:=fun hu=>k339 hu p7
   let p9:=nn (fun hu=>k37 p8 a3 hu)
   let p10:=fun hu=>k109 p9 hu
   let p11:=nn (fun hu=>k51 hu a4 p10)
   let p12:=fun hu=>k164 hu p11
   let p13:=fun hu=>k121 hu a2
   let p14:=nn (fun hu=>k23 p12 hu p13)
   let p15:=fun hu=>k188 hu p14
   let p16:=fun hu=>k320 hu a7
   let p17:=nn (fun hu=>k3 hu p15 p16)
   let p18:=fun hu=>k311 p17 hu
   let p19:=fun hu=>k180 hu a2
   let p20:=nn (fun hu=>k12 p18 hu p19)
   let p21:=fun hu=>k133 hu p20
   let p22:=fun hu=>k168 p20 hu
   let p23:=fun hu=>k137 hu a7
   let p24:=nn (fun hu=>k17 hu p22 p23)
   let p25:=fun hu=>k146 p24 hu
   let p26:=fun hu=>k356 hu
   let p27:=fun hu=>k104 hu p24
   let p28:=nn (fun hu=>k16 p27 a5 hu)
   let p29:=fun hu=>k303 p28 hu
   let p30:=nn (fun hu=>k31 p26 hu p29)
   let p31:=fun hu=>k160 p30 hu
   let p32:=nn (fun hu=>k46 p25 p31 hu)
   let p33:=fun hu=>k274 hu p32
   let p34:=nn (fun hu=>k11 hu p21 p33)
   let p35:=fun hu=>k113 hu p34
   let p36:=fun hu=>k220 hu a0
   let p37:=nn (fun hu=>k8 hu a6 p36)
   let p38:=fun hu=>k215 p37 hu
   let p39:=fun hu=>k298 hu p32
   let p40:=nn (fun hu=>k29 p38 hu p39)
   let p41:=fun hu=>k91 hu p40
   let p42:=fun hu=>k127 hu a0
   k9 p35 p41 p42
  have k369:c 35 = 0 → c 38 ≠ 2 → c 28 ≠ 2 → c 41 = 2 → c 44 = 1 → c 10 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k164 hu a0
   let p2:=fun hu=>k121 hu a3
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k188 hu p3
   let p5:=fun hu=>k320 hu a6
   let p6:=nn (fun hu=>k3 hu p4 p5)
   let p7:=fun hu=>k311 p6 hu
   let p8:=fun hu=>k180 hu a3
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k168 p9 hu
   let p11:=fun hu=>k137 hu a6
   let p12:=nn (fun hu=>k17 hu p10 p11)
   let p13:=fun hu=>k104 hu p12
   let p14:=nn (fun hu=>k16 p13 a5 hu)
   let p15:=fun hu=>k303 p14 hu
   let p16:=nn (fun hu=>k31 p0 hu p15)
   let p17:=fun hu=>k146 p12 hu
   let p18:=fun hu=>k238 hu a0
   let p19:=nn (fun hu=>k41 p18 hu a2)
   let p20:=fun hu=>k267 p19 hu
   let p21:=fun hu=>k107 hu a0
   let p22:=fun hu=>k99 hu a4
   let p23:=nn (fun hu=>k37 p21 p22 hu)
   let p24:=fun hu=>k341 p23 hu
   let p25:=nn (fun hu=>k45 hu p20 p24)
   let p26:=fun hu=>k223 p25 hu
   let p27:=nn (fun hu=>k55 p26 hu a1)
   let p28:=fun hu=>k126 hu p27
   let p29:=fun hu=>k235 p25 hu
   let p30:=fun hu=>k152 hu a4
   let p31:=nn (fun hu=>k49 p29 p30 hu)
   let p32:=fun hu=>k86 hu p31
   let p33:=nn (fun hu=>k9 hu p28 p32)
   let p34:=fun hu=>k113 p33 hu
   let p35:=fun hu=>k133 hu p9
   let p36:=nn (fun hu=>k11 p34 p35 hu)
   let p37:=fun hu=>k274 p36 hu
   let p38:=nn (fun hu=>k46 p17 hu p37)
   k160 p16 p38
  have k370:c 5 = 2 → c 6 ≠ 0 → c 34 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=nn (fun hu=>k49 hu a2 p0)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k130 p4 hu
   k34 p2 p5 a3
  have k371:c 5 = 0 → c 31 ≠ 0 → c 38 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a2)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k84 a0 hu
   let p4:=nn (fun hu=>k49 p3 a3 hu)
   let p5:=fun hu=>k237 hu p4
   k45 a1 p2 p5
  have k372:c 28 ≠ 2 → c 41 = 2 → c 44 = 1 → c 35 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k99 hu a2
   let p1:=fun hu=>k368 hu a0 a1 p0 a3 a4 a5 a7
   let p2:=fun hu=>k369 hu p1 a0 a1 a2 a4 a7
   let p3:=nn (fun hu=>k51 p2 a3 hu)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k37 hu p0 p4)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k320 hu a7
   let p8:=nn (fun hu=>k3 p6 hu p7)
   let p9:=fun hu=>k312 p8 hu
   let p10:=fun hu=>k180 hu a1
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k167 p11 hu
   let p13:=fun hu=>k137 hu a7
   let p14:=nn (fun hu=>k17 p12 hu p13)
   let p15:=fun hu=>k147 p14 hu
   let p16:=fun hu=>k132 hu p11
   let p17:=fun hu=>k339 p5 hu
   let p18:=fun hu=>k152 hu a2
   let p19:=fun hu=>k371 hu p17 p1 p18
   let p20:=fun hu=>k370 hu p16 p18 a6
   let p21:=nn (fun hu=>k9 p19 hu p20)
   let p22:=fun hu=>k114 p21 hu
   let p23:=nn (fun hu=>k11 p16 p22 hu)
   let p24:=fun hu=>k274 p23 hu
   let p25:=nn (fun hu=>k46 hu p15 p24)
   let p26:=fun hu=>k296 hu p25
   let p27:=fun hu=>k91 p21 hu
   let p28:=fun hu=>k126 p21 hu
   let p29:=nn (fun hu=>k55 hu p28 p1)
   let p30:=fun hu=>k219 hu p29
   let p31:=nn (fun hu=>k8 p30 a5 hu)
   let p32:=fun hu=>k216 p31 hu
   k29 p26 p27 p32
  have k373:c 5 = 1 → c 20 ≠ 2 → c 38 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k91 a0 hu
   let p1:=nn (fun hu=>k29 hu p0 a1)
   let p2:=fun hu=>k215 hu p1
   let p3:=fun hu=>k126 a0 hu
   let p4:=nn (fun hu=>k55 a2 p3 hu)
   let p5:=fun hu=>k220 hu p4
   k8 p2 a3 p5
  have k374:c 41 = 2 → c 44 = 1 → c 35 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k152 hu a1
   let p1:=nn (fun hu=>k372 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k240 p1 hu
   let p3:=nn (fun hu=>k51 hu a2 p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k121 hu a0
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k188 hu p6
   let p8:=fun hu=>k320 hu a6
   let p9:=nn (fun hu=>k3 hu p7 p8)
   let p10:=fun hu=>k311 p9 hu
   let p11:=fun hu=>k180 hu a0
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k133 hu p12
   let p14:=fun hu=>k168 p12 hu
   let p15:=fun hu=>k137 hu a6
   let p16:=nn (fun hu=>k17 hu p14 p15)
   let p17:=fun hu=>k146 p16 hu
   let p18:=fun hu=>k356 hu
   let p19:=fun hu=>k104 hu p16
   let p20:=nn (fun hu=>k16 p19 a3 hu)
   let p21:=fun hu=>k303 p20 hu
   let p22:=nn (fun hu=>k31 p18 hu p21)
   let p23:=fun hu=>k160 p22 hu
   let p24:=nn (fun hu=>k46 p17 p23 hu)
   let p25:=fun hu=>k274 hu p24
   let p26:=nn (fun hu=>k11 hu p13 p25)
   let p27:=fun hu=>k113 hu p26
   let p28:=fun hu=>k298 hu p24
   let p29:=fun hu=>k355 hu
   let p30:=fun hu=>k305 hu p1
   let p31:=nn (fun hu=>k15 hu p29 p30)
   let p32:=fun hu=>k278 p31 hu
   let p33:=fun hu=>k373 hu p28 p32 a4
   let p34:=nn (fun hu=>k9 p27 p33 hu)
   let p35:=fun hu=>k86 p34 hu
   let p36:=nn (fun hu=>k49 hu p0 p35)
   let p37:=fun hu=>k235 hu p36
   let p38:=fun hu=>k127 p34 hu
   let p39:=nn (fun hu=>k55 p32 hu p38)
   let p40:=fun hu=>k224 hu p39
   let p41:=fun hu=>k268 p1 hu
   k45 p37 p40 p41
  have k375:c 25 = 0 → c 15 ≠ 0 → c 35 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k3 p0 hu a3)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k51 p3 a2 hu)
   let p5:=fun hu=>k166 hu p4
   k23 a1 p2 p5
  have k376:c 5 = 2 → c 41 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 35 ≠ 1 → c 24 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=nn (fun hu=>k49 hu a2 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k370 a0 hu a2 a5)
   let p4:=fun hu=>k129 p3 hu
   let p5:=nn (fun hu=>k34 p4 hu a5)
   let p6:=fun hu=>k94 p5 hu
   let p7:=nn (fun hu=>k59 hu p6 a1)
   let p8:=fun hu=>k119 hu p7
   let p9:=fun hu=>k375 hu p8 a4 a6
   let p10:=nn (fun hu=>k37 p9 a3 hu)
   let p11:=fun hu=>k341 p10 hu
   let p12:=nn (fun hu=>k45 p2 hu p11)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k127 a0 hu
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k278 hu p15
   let p17:=fun hu=>k355 hu
   let p18:=fun hu=>k109 p10 hu
   let p19:=nn (fun hu=>k51 hu a4 p18)
   let p20:=fun hu=>k238 hu p19
   let p21:=fun hu=>k267 hu p12
   let p22:=nn (fun hu=>k41 p20 p21 hu)
   let p23:=fun hu=>k305 hu p22
   k15 p16 p17 p23
  have k377:c 38 = 0 → c 31 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a1)
   let p2:=fun hu=>k267 hu p1
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k355 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k305 p5 hu
   k41 a2 p2 p6
  have k378:c 6 = 2 → c 7 ≠ 0 → c 10 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k134 a0 hu
   let p2:=nn (fun hu=>k12 a1 hu p1)
   let p3:=fun hu=>k168 p2 hu
   let p4:=nn (fun hu=>k17 hu p3 a3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k274 a0 hu
   let p7:=nn (fun hu=>k46 p5 hu p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k104 hu p4
   let p10:=nn (fun hu=>k16 p9 a2 hu)
   let p11:=fun hu=>k303 p10 hu
   k31 p0 p8 p11
  have k379:c 32 = 1 → c 10 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a2)
   let p2:=fun hu=>k104 hu p1
   let p3:=fun hu=>k356 hu
   let p4:=fun hu=>k160 hu a0
   let p5:=nn (fun hu=>k31 p3 p4 hu)
   let p6:=fun hu=>k303 hu p5
   k16 p2 a1 p6
  have k380:c 41 = 0 → c 6 ≠ 0 → c 10 ≠ 1 → c 24 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k378 hu p0 a2 a4
   let p2:=nn (fun hu=>k11 a1 hu p1)
   let p3:=fun hu=>k93 hu a0
   let p4:=nn (fun hu=>k34 p3 hu a3)
   k130 p2 p4
  have k381:c 41 = 1 → c 15 ≠ 0 → c 14 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k39 hu p0 a3)
   let p2:=fun hu=>k154 hu p1
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k23 a1 p3 hu)
   let p5:=fun hu=>k265 hu p4
   k22 p2 a2 p5
  have k382:c 35 = 0 → c 5 ≠ 2 → c 41 ≠ 2 → c 25 ≠ 1 → c 14 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k164 hu a0
   let p1:=fun hu=>k344 hu a7
   let p2:=fun hu=>k381 hu p0 a4 p1
   let p3:=nn (fun hu=>k59 hu p2 a2)
   let p4:=fun hu=>k292 hu a7
   let p5:=nn (fun hu=>k380 p3 hu a5 p4 a8)
   let p6:=fun hu=>k113 hu p5
   let p7:=nn (fun hu=>k9 p6 hu a1)
   let p8:=fun hu=>k272 p5 hu
   let p9:=fun hu=>k379 hu a5 a8
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k298 hu p10
   let p12:=fun hu=>k107 hu a0
   let p13:=nn (fun hu=>k37 p12 a3 hu)
   let p14:=fun hu=>k341 p13 hu
   let p15:=fun hu=>k238 hu a0
   let p16:=fun hu=>k377 hu p14 p15
   k373 p7 p11 p16 a6
  have k383:c 44 = 1 → c 45 = 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k99 hu a0
   let p1:=fun hu=>k324 hu a1
   let p2:=fun hu=>k292 hu a4
   let p3:=fun hu=>k374 hu a0 p1 a2 a3 p2 a5
   let p4:=fun hu=>k152 hu a0
   let p5:=fun hu=>k320 hu a5
   let p6:=fun hu=>k376 hu p3 p4 p0 p1 p2 p5
   let p7:=fun hu=>k117 hu a1
   let p8:=fun hu=>k137 hu a5
   let p9:=fun hu=>k382 hu p6 p3 p0 p7 a2 a3 a4 p8
   let p10:=nn (fun hu=>k51 p9 p1 hu)
   let p11:=fun hu=>k109 hu p10
   let p12:=nn (fun hu=>k37 hu p0 p11)
   let p13:=fun hu=>k339 p12 hu
   let p14:=nn (fun hu=>k375 p12 hu p1 p5)
   let p15:=fun hu=>k119 p14 hu
   let p16:=nn (fun hu=>k59 p15 hu p3)
   let p17:=fun hu=>k94 hu p16
   let p18:=nn (fun hu=>k34 hu p17 p2)
   let p19:=fun hu=>k207 p18 hu
   let p20:=nn (fun hu=>k49 p19 p4 hu)
   let p21:=fun hu=>k237 hu p20
   let p22:=nn (fun hu=>k45 p13 hu p21)
   let p23:=fun hu=>k267 hu p22
   let p24:=fun hu=>k240 hu p10
   let p25:=nn (fun hu=>k41 hu p23 p24)
   let p26:=fun hu=>k304 hu p25
   let p27:=fun hu=>k355 hu
   let p28:=nn (fun hu=>k15 p26 p27 hu)
   let p29:=fun hu=>k279 p28 hu
   let p30:=fun hu=>k371 hu p13 p29 p4
   let p31:=nn (fun hu=>k9 p30 hu p6)
   let p32:=fun hu=>k91 p31 hu
   let p33:=fun hu=>k224 p22 hu
   let p34:=nn (fun hu=>k55 hu p33 p29)
   let p35:=fun hu=>k219 hu p34
   let p36:=nn (fun hu=>k8 p35 a3 hu)
   let p37:=fun hu=>k216 p36 hu
   let p38:=nn (fun hu=>k29 hu p32 p37)
   let p39:=fun hu=>k379 hu a2 p8
   let p40:=fun hu=>k129 hu p18
   let p41:=fun hu=>k114 p31 hu
   let p42:=nn (fun hu=>k11 p40 p41 hu)
   let p43:=fun hu=>k274 p42 hu
   let p44:=nn (fun hu=>k46 hu p39 p43)
   k296 p38 p44
  have k384:c 25 = 1 → c 41 ≠ 0 → c 45 = 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k320 hu a6
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k311 p2 hu
   let p4:=fun hu=>k187 p2 hu
   let p5:=fun hu=>k117 hu a2
   let p6:=fun hu=>k344 hu a5
   let p7:=fun hu=>k381 hu p4 p5 p6
   let p8:=nn (fun hu=>k59 a1 p7 hu)
   let p9:=fun hu=>k180 hu p8
   let p10:=nn (fun hu=>k12 p3 hu p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=fun hu=>k137 hu a6
   let p13:=fun hu=>k378 hu p3 a3 p12
   let p14:=nn (fun hu=>k11 hu p11 p13)
   let p15:=fun hu=>k113 hu p14
   let p16:=fun hu=>k99 a0 hu
   let p17:=fun hu=>k192 hu a5
   let p18:=nn (fun hu=>k63 hu p16 p17)
   let p19:=fun hu=>k151 hu p18
   let p20:=fun hu=>k129 p14 hu
   let p21:=fun hu=>k292 hu a5
   let p22:=nn (fun hu=>k34 p20 hu p21)
   let p23:=fun hu=>k208 p22 hu
   let p24:=nn (fun hu=>k49 p19 p23 hu)
   let p25:=fun hu=>k86 hu p24
   let p26:=nn (fun hu=>k9 p15 hu p25)
   let p27:=fun hu=>k168 p10 hu
   let p28:=nn (fun hu=>k17 hu p27 p12)
   let p29:=fun hu=>k146 p28 hu
   let p30:=fun hu=>k379 hu a3 p12
   let p31:=nn (fun hu=>k46 p29 p30 hu)
   let p32:=fun hu=>k298 hu p31
   let p33:=fun hu=>k340 a0 hu
   let p34:=fun hu=>k237 hu p24
   let p35:=nn (fun hu=>k45 hu p33 p34)
   let p36:=fun hu=>k223 p35 hu
   k373 p26 p32 p36 a4
  have k385:c 41 ≠ 0 → c 45 = 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k324 hu a1
   let p1:=fun hu=>k383 hu a1 a2 a3 a4 a5
   let p2:=fun hu=>k192 hu a4
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k98 hu p3
   let p5:=fun hu=>k384 hu a0 a1 a2 a3 a4 a5
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k109 p6 hu
   let p8:=nn (fun hu=>k51 hu p0 p7)
   let p9:=fun hu=>k164 hu p8
   let p10:=fun hu=>k117 hu a1
   let p11:=fun hu=>k344 hu a4
   let p12:=fun hu=>k381 hu p9 p10 p11
   let p13:=nn (fun hu=>k59 a0 p12 hu)
   let p14:=fun hu=>k121 hu p13
   let p15:=nn (fun hu=>k23 p9 hu p14)
   let p16:=fun hu=>k188 hu p15
   let p17:=fun hu=>k320 hu a5
   let p18:=nn (fun hu=>k3 hu p16 p17)
   let p19:=fun hu=>k311 p18 hu
   let p20:=fun hu=>k180 hu p13
   let p21:=nn (fun hu=>k12 p19 hu p20)
   let p22:=fun hu=>k133 hu p21
   let p23:=fun hu=>k137 hu a5
   let p24:=fun hu=>k378 hu p19 a2 p23
   let p25:=nn (fun hu=>k11 hu p22 p24)
   let p26:=fun hu=>k113 hu p25
   let p27:=fun hu=>k168 p21 hu
   let p28:=nn (fun hu=>k17 hu p27 p23)
   let p29:=fun hu=>k146 p28 hu
   let p30:=fun hu=>k379 hu a2 p23
   let p31:=nn (fun hu=>k46 p29 p30 hu)
   let p32:=fun hu=>k298 hu p31
   let p33:=fun hu=>k341 p6 hu
   let p34:=fun hu=>k238 hu p8
   let p35:=fun hu=>k377 hu p33 p34
   let p36:=fun hu=>k373 hu p32 p35 a3
   let p37:=nn (fun hu=>k9 p26 p36 hu)
   let p38:=fun hu=>k151 hu p3
   let p39:=fun hu=>k129 p25 hu
   let p40:=fun hu=>k292 hu a4
   let p41:=nn (fun hu=>k34 p39 hu p40)
   let p42:=fun hu=>k208 p41 hu
   let p43:=nn (fun hu=>k49 p38 p42 hu)
   k86 p37 p43
  have k386:c 45 = 1 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k383 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k192 hu a3
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k98 hu p2
   let p4:=nn (fun hu=>k385 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k292 hu a3
   let p6:=fun hu=>k137 hu a4
   let p7:=nn (fun hu=>k380 p4 hu a1 p5 p6)
   let p8:=fun hu=>k113 hu p7
   let p9:=fun hu=>k151 hu p2
   let p10:=fun hu=>k93 hu p4
   let p11:=nn (fun hu=>k34 p10 hu p5)
   let p12:=fun hu=>k208 p11 hu
   let p13:=nn (fun hu=>k49 p9 p12 hu)
   let p14:=fun hu=>k86 hu p13
   let p15:=nn (fun hu=>k9 p8 hu p14)
   let p16:=fun hu=>k272 p7 hu
   let p17:=fun hu=>k379 hu a1 p6
   let p18:=nn (fun hu=>k46 p16 p17 hu)
   let p19:=fun hu=>k298 hu p18
   let p20:=nn (fun hu=>k373 p15 p19 hu a2)
   let p21:=fun hu=>k223 hu p20
   let p22:=fun hu=>k237 hu p13
   let p23:=nn (fun hu=>k45 p21 hu p22)
   let p24:=fun hu=>k340 hu p23
   let p25:=nn (fun hu=>k377 p20 p22 hu)
   let p26:=fun hu=>k238 p25 hu
   let p27:=fun hu=>k324 hu a0
   let p28:=nn (fun hu=>k51 p26 p27 hu)
   let p29:=fun hu=>k109 hu p28
   k37 p3 p24 p29
  have k387:c 41 = 0 → c 45 = 0 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k292 hu a4
   let p1:=fun hu=>k137 hu a5
   let p2:=nn (fun hu=>k380 a0 hu a2 p0 p1)
   let p3:=fun hu=>k113 hu p2
   let p4:=fun hu=>k119 hu a0
   let p5:=fun hu=>k116 hu a1
   let p6:=fun hu=>k286 hu a0
   let p7:=fun hu=>k344 hu a4
   let p8:=nn (fun hu=>k39 p6 hu p7)
   let p9:=fun hu=>k155 hu p8
   let p10:=nn (fun hu=>k22 p5 p9 hu)
   let p11:=fun hu=>k265 p10 hu
   let p12:=nn (fun hu=>k23 p4 hu p11)
   let p13:=fun hu=>k165 p12 hu
   let p14:=fun hu=>k320 hu a5
   let p15:=fun hu=>k375 hu p4 p13 p14
   let p16:=fun hu=>k323 hu a1
   let p17:=nn (fun hu=>k51 p16 p13 hu)
   let p18:=fun hu=>k109 hu p17
   let p19:=nn (fun hu=>k37 p15 hu p18)
   let p20:=fun hu=>k99 p19 hu
   let p21:=fun hu=>k192 hu a4
   let p22:=nn (fun hu=>k63 hu p20 p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=fun hu=>k93 hu a0
   let p25:=nn (fun hu=>k34 p24 hu p0)
   let p26:=fun hu=>k208 p25 hu
   let p27:=nn (fun hu=>k49 p23 p26 hu)
   let p28:=fun hu=>k86 hu p27
   let p29:=nn (fun hu=>k9 p3 hu p28)
   let p30:=fun hu=>k272 p2 hu
   let p31:=fun hu=>k379 hu a2 p1
   let p32:=nn (fun hu=>k46 p30 p31 hu)
   let p33:=fun hu=>k298 hu p32
   let p34:=fun hu=>k340 p19 hu
   let p35:=fun hu=>k237 hu p27
   let p36:=nn (fun hu=>k45 hu p34 p35)
   let p37:=fun hu=>k223 p36 hu
   k373 p29 p33 p37 a3
  have k388:c 6 = 0 → c 20 ≠ 2 → c 41 ≠ 0 → c 35 ≠ 0 → c 10 ≠ 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k129 a0 hu
   let p2:=nn (fun hu=>k34 p1 hu a6)
   let p3:=fun hu=>k94 p2 hu
   let p4:=nn (fun hu=>k59 a2 p3 hu)
   let p5:=fun hu=>k132 a0 hu
   let p6:=fun hu=>k180 hu p4
   let p7:=nn (fun hu=>k12 p5 hu p6)
   let p8:=fun hu=>k312 hu p7
   let p9:=fun hu=>k320 hu a7
   let p10:=nn (fun hu=>k3 hu p8 p9)
   let p11:=fun hu=>k187 p10 hu
   let p12:=fun hu=>k121 hu p4
   let p13:=nn (fun hu=>k23 p11 hu p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=fun hu=>k374 p4 hu p14 a4 a5 a6 a7
   let p16:=fun hu=>k231 hu a7
   let p17:=nn (fun hu=>k63 hu p15 p16)
   let p18:=fun hu=>k151 hu p17
   let p19:=fun hu=>k208 p2 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k86 hu p20
   let p22:=nn (fun hu=>k9 p0 hu p21)
   let p23:=fun hu=>k254 p10 hu
   let p24:=nn (fun hu=>k51 a3 p14 hu)
   let p25:=fun hu=>k109 hu p24
   let p26:=nn (fun hu=>k37 p23 hu p25)
   let p27:=fun hu=>k340 p26 hu
   let p28:=fun hu=>k237 hu p20
   let p29:=nn (fun hu=>k45 hu p27 p28)
   let p30:=fun hu=>k223 p29 hu
   k373 p22 a1 p30 a5
  have k389:c 25 = 1 → c 7 ≠ 1 → c 41 ≠ 0 → c 35 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k3 hu p0 a4)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k108 a0 hu
   let p4:=nn (fun hu=>k51 a3 p3 hu)
   let p5:=fun hu=>k166 hu p4
   let p6:=nn (fun hu=>k23 p2 hu p5)
   let p7:=fun hu=>k120 p6 hu
   let p8:=fun hu=>k311 p1 hu
   let p9:=nn (fun hu=>k12 p8 a1 hu)
   let p10:=fun hu=>k180 p9 hu
   k59 a2 p7 p10
  have k390:c 25 = 0 → c 34 ≠ 0 → c 5 ≠ 1 → c 6 ≠ 0 → c 28 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k98 a0 hu
   let p2:=nn (fun hu=>k63 p1 hu a6)
   let p3:=fun hu=>k152 hu p2
   let p4:=fun hu=>k370 hu a3 p3 a5
   let p5:=nn (fun hu=>k9 hu a2 p4)
   let p6:=fun hu=>k339 a0 hu
   let p7:=nn (fun hu=>k371 p5 p6 hu p3)
   let p8:=fun hu=>k279 hu p7
   let p9:=nn (fun hu=>k15 hu p0 p8)
   let p10:=nn (fun hu=>k49 a1 p3 hu)
   let p11:=fun hu=>k237 hu p10
   let p12:=nn (fun hu=>k45 p6 hu p11)
   let p13:=fun hu=>k267 hu p12
   let p14:=nn (fun hu=>k41 hu p13 a4)
   k304 p9 p14
  have k391:c 32 = 2 → c 41 ≠ 0 → c 28 ≠ 2 → c 35 ≠ 0 → c 10 ≠ 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k388 hu p0 a1 a3 a4 a5 a6 a7
   let p2:=fun hu=>k274 hu a0
   let p3:=nn (fun hu=>k11 p1 hu p2)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k34 hu p4 a6)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k114 hu p3
   let p8:=fun hu=>k231 hu a7
   let p9:=fun hu=>k390 hu p6 p7 p1 a2 a6 p8
   let p10:=fun hu=>k133 p3 hu
   let p11:=fun hu=>k320 hu a7
   let p12:=fun hu=>k389 hu p10 a1 a3 p11
   let p13:=nn (fun hu=>k37 p9 p12 hu)
   let p14:=fun hu=>k109 p13 hu
   let p15:=nn (fun hu=>k51 a3 hu p14)
   let p16:=fun hu=>k239 hu p15
   let p17:=nn (fun hu=>k41 hu p16 a2)
   let p18:=fun hu=>k266 p17 hu
   let p19:=fun hu=>k304 hu p17
   let p20:=fun hu=>k355 hu
   let p21:=nn (fun hu=>k15 p19 p20 hu)
   let p22:=fun hu=>k279 p21 hu
   let p23:=fun hu=>k341 p13 hu
   let p24:=nn (fun hu=>k45 p18 hu p23)
   let p25:=fun hu=>k236 p24 hu
   let p26:=fun hu=>k371 hu p18 p22 p25
   let p27:=fun hu=>k370 hu p1 p25 a6
   k9 p26 p7 p27
  have k392:c 25 = 2 → c 20 ≠ 0 → c 6 ≠ 0 → c 28 ≠ 2 → c 35 ≠ 0 → c 4 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k51 a4 hu p0)
   let p2:=fun hu=>k239 hu p1
   let p3:=nn (fun hu=>k41 hu p2 a3)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k341 a0 hu
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k224 p6 hu
   let p8:=fun hu=>k304 hu p3
   let p9:=fun hu=>k355 hu
   let p10:=nn (fun hu=>k15 p8 p9 hu)
   let p11:=fun hu=>k279 p10 hu
   let p12:=nn (fun hu=>k55 hu p7 p11)
   let p13:=fun hu=>k219 hu p12
   let p14:=nn (fun hu=>k8 p13 a5 hu)
   let p15:=fun hu=>k236 p6 hu
   let p16:=fun hu=>k371 hu p4 p11 p15
   let p17:=fun hu=>k370 hu a2 p15 a6
   let p18:=nn (fun hu=>k9 p16 hu p17)
   let p19:=fun hu=>k91 p18 hu
   let p20:=nn (fun hu=>k29 a1 p19 hu)
   k216 p14 p20
  have k393:c 31 = 1 → c 5 ≠ 2 → c 34 ≠ 1 → c 31 ≠ 0 → c 20 ≠ 0 → c 28 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k267 hu a0
   let p2:=nn (fun hu=>k41 hu p1 a5)
   let p3:=fun hu=>k304 hu p2
   let p4:=fun hu=>k355 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k279 p5 hu
   let p7:=nn (fun hu=>k55 hu p0 p6)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k8 p8 a6 hu)
   let p10:=fun hu=>k371 hu a3 p6 a2
   let p11:=nn (fun hu=>k9 p10 hu a1)
   let p12:=fun hu=>k91 p11 hu
   let p13:=nn (fun hu=>k29 a4 p12 hu)
   k216 p9 p13
  have k394:c 5 ≠ 2 → c 34 ≠ 1 → c 4 ≠ 1 → c 31 ≠ 0 → c 20 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k393 hu a0 a1 a3 a4 a5 a2
   let p1:=nn (fun hu=>k45 a3 p0 hu)
   let p2:=fun hu=>k225 p1 hu
   let p3:=fun hu=>k371 hu a3 p2 a1
   let p4:=nn (fun hu=>k9 p3 hu a0)
   let p5:=fun hu=>k126 p4 hu
   let p6:=nn (fun hu=>k55 hu p5 p2)
   let p7:=fun hu=>k219 hu p6
   let p8:=fun hu=>k91 p4 hu
   let p9:=nn (fun hu=>k29 a4 p8 hu)
   let p10:=fun hu=>k216 hu p9
   k8 p7 a2 p10
  have k395:c 45 = 0 → c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k137 hu a4
   let p1:=fun hu=>k379 hu a1 p0
   let p2:=fun hu=>k387 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k357 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k261 hu p5
   let p7:=fun hu=>k323 hu a0
   let p8:=fun hu=>k292 hu a3
   let p9:=fun hu=>k391 hu p2 p6 p7 a1 a2 p8 a4
   let p10:=nn (fun hu=>k46 hu p1 p9)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k146 hu p10
   let p13:=nn (fun hu=>k17 p12 hu p0)
   let p14:=fun hu=>k168 hu p13
   let p15:=fun hu=>k320 hu a4
   let p16:=fun hu=>k389 hu p14 p2 p7 p15
   let p17:=fun hu=>k296 hu p10
   let p18:=fun hu=>k392 hu p17 p11 p6 p7 a2 p8
   let p19:=nn (fun hu=>k37 hu p16 p18)
   let p20:=fun hu=>k98 p19 hu
   let p21:=fun hu=>k192 hu a3
   let p22:=nn (fun hu=>k63 p20 hu p21)
   let p23:=fun hu=>k152 hu p22
   let p24:=fun hu=>k370 hu p11 p23 p8
   let p25:=fun hu=>k339 p19 hu
   k394 p24 p23 a2 p25 p17 p6
  have k396:c 28 = 1 → c 31 ≠ 0 → c 34 ≠ 1 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k45 a1 p0 hu)
   let p2:=fun hu=>k237 p1 hu
   let p3:=nn (fun hu=>k49 hu a2 p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k239 a0 hu
   let p6:=fun hu=>k320 hu a4
   let p7:=fun hu=>k375 hu a3 p5 p6
   let p8:=fun hu=>k341 hu p1
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k99 p9 hu
   let p11:=fun hu=>k231 hu a4
   k63 p4 p10 p11
  have k397:c 6 = 0 → c 38 ≠ 0 → c 5 ≠ 2 → c 32 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a2)
   let p2:=fun hu=>k272 a0 hu
   let p3:=nn (fun hu=>k46 p2 a3 hu)
   let p4:=fun hu=>k298 hu p3
   k373 p1 p4 a1 a4
  have k398:c 6 ≠ 0 → c 41 ≠ 1 → c 15 ≠ 0 → c 10 ≠ 1 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k137 hu a5
   let p1:=fun hu=>k380 hu a0 a3 a4 p0
   let p2:=nn (fun hu=>k59 p1 a1 hu)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k23 a2 hu p3)
   let p5:=fun hu=>k188 hu p4
   let p6:=fun hu=>k320 hu a5
   let p7:=nn (fun hu=>k3 hu p5 p6)
   let p8:=fun hu=>k311 p7 hu
   let p9:=fun hu=>k378 hu p8 a3 p0
   let p10:=nn (fun hu=>k11 a0 hu p9)
   let p11:=fun hu=>k180 hu p2
   let p12:=nn (fun hu=>k12 p8 hu p11)
   k133 p10 p12
  have k399:c 5 ≠ 2 → c 6 = 0 → c 15 ≠ 0 → c 28 ≠ 0 → c 32 ≠ 1 → c 4 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k397 a1 hu a0 a4 a5)
   let p1:=fun hu=>k223 hu p0
   let p2:=fun hu=>k113 hu a1
   let p3:=nn (fun hu=>k9 p2 hu a0)
   let p4:=fun hu=>k85 p3 hu
   let p5:=fun hu=>k396 hu p1 p4 a2 a6
   let p6:=nn (fun hu=>k41 a3 p5 hu)
   let p7:=nn (fun hu=>k377 p0 hu a3)
   k268 p6 p7
  have k400:c 50 = 2 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k124 hu a0
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k395 hu p4 a1 a2 a3
   let p6:=fun hu=>k386 hu p4 a1 a2 a3
   let p7:=nn (fun hu=>k64 p5 p6 hu)
   let p8:=fun hu=>k150 p7 hu
   let p9:=nn (fun hu=>k66 hu p0 p8)
   let p10:=fun hu=>k345 hu p9
   let p11:=fun hu=>k201 hu a0
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k330 p12 hu
   let p14:=fun hu=>k118 hu p7
   let p15:=nn (fun hu=>k22 hu p13 p14)
   let p16:=fun hu=>k263 p15 hu
   let p17:=fun hu=>k159 hu a0
   let p18:=fun hu=>k381 hu p16 p13 p17
   let p19:=fun hu=>k292 hu a2
   let p20:=nn (fun hu=>k398 hu p18 p16 p4 p19 a3)
   let p21:=fun hu=>k129 p20 hu
   let p22:=nn (fun hu=>k34 p21 hu p19)
   let p23:=fun hu=>k208 p22 hu
   let p24:=fun hu=>k357 hu
   let p25:=fun hu=>k218 hu p7
   let p26:=nn (fun hu=>k58 hu p24 p25)
   let p27:=fun hu=>k260 hu p26
   let p28:=fun hu=>k137 hu a3
   let p29:=fun hu=>k379 hu p4 p28
   let p30:=nn (fun hu=>k399 hu p20 p16 p27 p29 a1 a3)
   let p31:=fun hu=>k86 p30 hu
   let p32:=nn (fun hu=>k49 hu p23 p31)
   let p33:=fun hu=>k235 hu p32
   let p34:=fun hu=>k396 hu p33 p23 p16 a3
   let p35:=nn (fun hu=>k41 p27 p34 hu)
   let p36:=fun hu=>k268 p35 hu
   let p37:=nn (fun hu=>k45 p33 hu p36)
   let p38:=fun hu=>k377 hu p36 p27
   let p39:=fun hu=>k127 p30 hu
   let p40:=nn (fun hu=>k55 p38 hu p39)
   k224 p37 p40
  have k401:c 31 = 2 → c 45 = 2 → c 25 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k218 hu a1
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k268 hu a0
   let p5:=nn (fun hu=>k41 p3 hu p4)
   let p6:=fun hu=>k341 hu a0
   let p7:=nn (fun hu=>k37 hu a2 p6)
   let p8:=fun hu=>k107 p7 hu
   let p9:=fun hu=>k325 hu a1
   let p10:=nn (fun hu=>k51 p8 hu p9)
   k239 p5 p10
  have k402:c 45 = 2 → c 25 ≠ 1 → c 31 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k401 hu a0 a1
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k218 hu a0
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k260 hu p3
   let p5:=fun hu=>k377 hu p0 p4
   let p6:=nn (fun hu=>k45 a2 hu p0)
   let p7:=fun hu=>k224 p6 hu
   k55 p5 p7 a3
  have k403:c 35 ≠ 1 → c 35 ≠ 0 → c 25 ≠ 1 → c 34 ≠ 1 → c 7 ≠ 0 → c 5 = 2 → c 24 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k51 a1 a0 hu)
   let p1:=fun hu=>k109 hu p0
   let p2:=nn (fun hu=>k37 hu a2 p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=nn (fun hu=>k3 p3 hu a7)
   let p5:=nn (fun hu=>k376 a5 hu a3 a2 a0 a6 a7)
   let p6:=fun hu=>k180 hu p5
   let p7:=nn (fun hu=>k12 a4 hu p6)
   k312 p4 p7
  have k404:c 45 = 0 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k358 hu
   let p2:=nn (fun hu=>k395 a0 hu a1 a2 a3)
   let p3:=fun hu=>k78 p2 hu
   let p4:=nn (fun hu=>k33 p1 p3 hu)
   let p5:=fun hu=>k128 hu p4
   let p6:=nn (fun hu=>k27 hu p0 p5)
   let p7:=fun hu=>k112 hu p6
   let p8:=fun hu=>k233 p2 hu
   let p9:=fun hu=>k89 hu a2
   let p10:=nn (fun hu=>k19 hu p8 p9)
   let p11:=fun hu=>k143 p10 hu
   let p12:=fun hu=>k400 hu a1 a2 a3
   let p13:=nn (fun hu=>k69 p11 hu p12)
   let p14:=fun hu=>k200 hu p13
   let p15:=fun hu=>k149 a0 hu
   let p16:=fun hu=>k362 hu
   let p17:=nn (fun hu=>k66 p15 p16 hu)
   let p18:=fun hu=>k346 hu p17
   k2 p7 p14 p18
  have k405:c 6 = 0 → c 5 = 2 → c 45 ≠ 0 → c 24 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k86 a1 hu
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k235 hu p4
   let p6:=fun hu=>k151 p4 hu
   let p7:=fun hu=>k231 hu a4
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k99 hu p8
   let p10:=fun hu=>k127 a1 hu
   let p11:=fun hu=>k402 hu p9 p5 p10
   let p12:=nn (fun hu=>k64 a2 hu p11)
   let p13:=fun hu=>k324 hu p12
   let p14:=fun hu=>k132 a0 hu
   let p15:=fun hu=>k320 hu a4
   let p16:=nn (fun hu=>k403 p13 hu p9 p2 p14 a1 a3 p15)
   let p17:=fun hu=>k238 hu p16
   let p18:=fun hu=>k164 hu p16
   let p19:=fun hu=>k396 hu p5 p2 p18 a4
   let p20:=nn (fun hu=>k41 p17 p19 hu)
   let p21:=fun hu=>k268 p20 hu
   let p22:=nn (fun hu=>k45 p5 hu p21)
   let p23:=fun hu=>k377 hu p21 p17
   let p24:=nn (fun hu=>k55 p23 hu p10)
   k224 p22 p24
  have k406:c 10 = 1 → c 32 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k17 hu p0 a2)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k356 hu
   let p4:=fun hu=>k302 a0 hu
   let p5:=nn (fun hu=>k31 p3 p4 hu)
   let p6:=fun hu=>k161 p5 hu
   k46 p2 a1 p6
  have k407:c 50 = 1 → c 10 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a2)
   let p2:=fun hu=>k232 hu p1
   let p3:=fun hu=>k358 hu
   let p4:=fun hu=>k123 hu a0
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k79 hu p5
   k16 p2 a1 p6
  have k408:c 5 = 2 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu a1 a2 a3
   let p1:=fun hu=>k292 hu a2
   let p2:=fun hu=>k405 hu a0 p0 p1 a3
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k11 p2 hu p3)
   let p5:=fun hu=>k273 p4 hu
   let p6:=fun hu=>k137 hu a3
   let p7:=fun hu=>k406 hu p5 p6
   let p8:=fun hu=>k89 hu a2
   let p9:=fun hu=>k407 hu p7 p8
   let p10:=fun hu=>k400 hu a1 a2 a3
   let p11:=nn (fun hu=>k69 hu p9 p10)
   let p12:=fun hu=>k157 hu p11
   let p13:=fun hu=>k344 hu a2
   let p14:=nn (fun hu=>k39 p12 hu p13)
   let p15:=fun hu=>k155 hu p14
   let p16:=fun hu=>k386 hu p7 a1 a2 a3
   let p17:=nn (fun hu=>k64 p0 p16 hu)
   let p18:=fun hu=>k118 hu p17
   let p19:=nn (fun hu=>k22 hu p15 p18)
   let p20:=fun hu=>k287 p14 hu
   let p21:=nn (fun hu=>k398 p2 p20 hu p7 p1 a3)
   k263 p19 p21
  have k409:c 10 ≠ 1 → c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k408 hu a1 a2 a3
   let p1:=fun hu=>k89 hu a2
   let p2:=fun hu=>k407 hu a0 p1
   let p3:=fun hu=>k400 hu a1 a2 a3
   let p4:=nn (fun hu=>k69 hu p2 p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k344 hu a2
   let p7:=nn (fun hu=>k39 p5 hu p6)
   let p8:=fun hu=>k287 p7 hu
   let p9:=fun hu=>k155 hu p7
   let p10:=fun hu=>k404 hu a1 a2 a3
   let p11:=fun hu=>k386 hu a0 a1 a2 a3
   let p12:=nn (fun hu=>k64 p10 p11 hu)
   let p13:=fun hu=>k118 hu p12
   let p14:=nn (fun hu=>k22 hu p9 p13)
   let p15:=fun hu=>k263 p14 hu
   let p16:=fun hu=>k292 hu a2
   let p17:=nn (fun hu=>k398 hu p8 p15 a0 p16 a3)
   let p18:=fun hu=>k357 hu
   let p19:=fun hu=>k218 hu p12
   let p20:=nn (fun hu=>k58 hu p18 p19)
   let p21:=fun hu=>k260 hu p20
   let p22:=fun hu=>k137 hu a3
   let p23:=fun hu=>k379 hu a0 p22
   k399 p0 p17 p15 p21 p23 a1 a3
  have k410:c 41 = 2 → c 15 ≠ 1 → c 7 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k180 hu a0
   let p4:=nn (fun hu=>k12 a2 hu p3)
   let p5:=fun hu=>k312 hu p4
   k3 p2 p5 a3
  have k411:c 4 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k409 hu a0 a1 a2)
   let p1:=fun hu=>k233 p0 hu
   let p2:=fun hu=>k89 hu a1
   let p3:=nn (fun hu=>k19 hu p1 p2)
   let p4:=fun hu=>k143 p3 hu
   let p5:=fun hu=>k400 hu a0 a1 a2
   let p6:=nn (fun hu=>k69 p4 hu p5)
   let p7:=fun hu=>k158 hu p6
   let p8:=fun hu=>k344 hu a1
   let p9:=nn (fun hu=>k39 hu p7 p8)
   let p10:=fun hu=>k286 p9 hu
   let p11:=fun hu=>k154 hu p9
   let p12:=fun hu=>k354 hu
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k78 p0 hu
   let p15:=nn (fun hu=>k33 p13 p14 hu)
   let p16:=fun hu=>k128 hu p15
   let p17:=nn (fun hu=>k27 hu p12 p16)
   let p18:=fun hu=>k112 hu p17
   let p19:=fun hu=>k200 hu p6
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k331 p20 hu
   let p22:=nn (fun hu=>k22 p11 hu p21)
   let p23:=fun hu=>k264 p22 hu
   let p24:=fun hu=>k105 p0 hu
   let p25:=fun hu=>k137 hu a2
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k167 hu p26
   let p28:=fun hu=>k320 hu a2
   let p29:=fun hu=>k410 hu p23 p27 p28
   let p30:=nn (fun hu=>k59 p10 hu p29)
   let p31:=fun hu=>k94 hu p30
   let p32:=fun hu=>k292 hu a1
   let p33:=nn (fun hu=>k34 hu p31 p32)
   let p34:=fun hu=>k129 hu p33
   let p35:=nn (fun hu=>k406 p0 hu p25)
   let p36:=fun hu=>k273 hu p35
   let p37:=fun hu=>k179 hu p30
   let p38:=nn (fun hu=>k12 p27 p37 hu)
   let p39:=fun hu=>k134 hu p38
   k11 p34 p36 p39
  have k412:c 5 ≠ 1 → c 28 ≠ 2 → c 25 ≠ 1 → c 35 ≠ 0 → c 24 = 0 → c 24 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k207 a4 hu
   let p1:=fun hu=>k129 hu a4
   let p2:=fun hu=>k390 hu p0 a0 p1 a1 a5 a6
   let p3:=nn (fun hu=>k37 p2 a2 hu)
   let p4:=fun hu=>k109 p3 hu
   let p5:=nn (fun hu=>k51 a3 hu p4)
   let p6:=fun hu=>k239 hu p5
   let p7:=nn (fun hu=>k41 hu p6 a1)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k304 hu p7
   let p10:=fun hu=>k355 hu
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k279 p11 hu
   let p13:=fun hu=>k341 p3 hu
   let p14:=nn (fun hu=>k45 p8 hu p13)
   let p15:=fun hu=>k236 p14 hu
   let p16:=fun hu=>k371 hu p8 p12 p15
   let p17:=fun hu=>k370 hu p1 p15 a5
   k9 p16 a0 p17
  have k413:c 13 = 1 → c 36 ≠ 1 → c 37 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a3)
   let p2:=fun hu=>k332 p1 hu
   let p3:=fun hu=>k102 a0 hu
   let p4:=nn (fun hu=>k54 a2 p3 hu)
   let p5:=fun hu=>k175 hu p4
   k52 p2 a1 p5
  have k414:c 42 = 0 → c 33 ≠ 2 → c 3 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k210 a0 hu
   let p3:=nn (fun hu=>k62 p2 a3 hu)
   let p4:=fun hu=>k282 hu p3
   k367 p1 p4 a2
  have k415:c 29 = 0 → c 39 = 2 → c 43 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k365 hu a1 a2 a3
   let p2:=nn (fun hu=>k71 p0 hu p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k321 a0 hu
   let p5:=fun hu=>k338 hu a1
   let p6:=fun hu=>k413 hu p3 p4 p5
   let p7:=fun hu=>k366 hu p6 a1
   let p8:=fun hu=>k353 hu
   let p9:=fun hu=>k214 a1 hu
   let p10:=nn (fun hu=>k67 hu p8 p9)
   let p11:=fun hu=>k141 hu p10
   let p12:=fun hu=>k414 hu p7 p11 a2
   let p13:=nn (fun hu=>k61 p12 hu a3)
   let p14:=fun hu=>k364 p13 hu a1
   let p15:=nn (fun hu=>k52 p14 p3 hu)
   let p16:=fun hu=>k139 hu p13
   let p17:=nn (fun hu=>k54 p4 p16 hu)
   k175 p15 p17
  have k416:c 45 = 0 → c 20 ≠ 0 → c 25 ≠ 1 → c 5 ≠ 2 → c 24 ≠ 2 → c 6 ≠ 0 → c 44 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k357 hu
   let p2:=nn (fun hu=>k58 p0 p1 hu)
   let p3:=fun hu=>k261 hu p2
   let p4:=fun hu=>k323 hu a0
   let p5:=fun hu=>k392 hu a1 a5 p3 p4 a7 a4
   let p6:=nn (fun hu=>k37 hu a2 p5)
   let p7:=fun hu=>k339 p6 hu
   let p8:=nn (fun hu=>k394 a3 hu a7 p7 a1 p3)
   let p9:=fun hu=>k98 p6 hu
   let p10:=nn (fun hu=>k63 p9 hu a6)
   k152 p8 p10
  have k417:c 25 = 0 → c 45 ≠ 0 → c 20 ≠ 0 → c 10 ≠ 1 → c 5 ≠ 2 → c 24 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=fun hu=>k231 hu a8
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=fun hu=>k411 a9 hu a8
   let p5:=nn (fun hu=>k72 hu p3 p4)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k34 p6 hu a5)
   let p8:=fun hu=>k94 p7 hu
   let p9:=nn (fun hu=>k398 a6 p8 hu a3 a5 a8)
   let p10:=fun hu=>k263 hu p9
   let p11:=fun hu=>k107 a0 hu
   let p12:=fun hu=>k152 hu p2
   let p13:=fun hu=>k339 a0 hu
   let p14:=nn (fun hu=>k394 a4 p12 a9 p13 a2 hu)
   let p15:=fun hu=>k240 p14 hu
   let p16:=nn (fun hu=>k51 p11 hu p15)
   let p17:=fun hu=>k324 p16 hu
   let p18:=nn (fun hu=>k64 a1 p17 hu)
   let p19:=fun hu=>k118 hu p18
   let p20:=nn (fun hu=>k22 p10 hu p19)
   let p21:=fun hu=>k342 hu p5
   let p22:=nn (fun hu=>k59 a7 p8 hu)
   let p23:=fun hu=>k288 hu p22
   let p24:=nn (fun hu=>k39 p21 hu p23)
   k155 p20 p24
  have k418:c 52 = 0 → c 14 ≠ 2 → c 10 ≠ 1 → c 24 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k94 p1 hu
   let p3:=nn (fun hu=>k398 a4 p2 hu a2 a3 a6)
   let p4:=fun hu=>k263 hu p3
   let p5:=nn (fun hu=>k22 p4 hu a1)
   let p6:=fun hu=>k342 hu a0
   let p7:=nn (fun hu=>k59 a5 p2 hu)
   let p8:=fun hu=>k288 hu p7
   let p9:=nn (fun hu=>k39 p6 hu p8)
   k155 p5 p9
  have k419:c 45 = 2 → c 10 ≠ 1 → c 24 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 0 → c 52 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k118 hu a0
   let p1:=fun hu=>k418 hu p0 a1 a2 a3 a4 a6
   let p2:=nn (fun hu=>k72 p1 hu a5)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k88 hu p2
   let p5:=fun hu=>k198 hu a6
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k143 p6 hu
   let p8:=fun hu=>k407 hu a1 p5
   let p9:=nn (fun hu=>k69 p7 p8 hu)
   let p10:=fun hu=>k159 hu p9
   let p11:=nn (fun hu=>k39 hu p3 p10)
   let p12:=fun hu=>k154 hu p11
   let p13:=fun hu=>k362 hu
   let p14:=fun hu=>k150 a0 hu
   let p15:=nn (fun hu=>k66 hu p13 p14)
   let p16:=fun hu=>k345 hu p15
   let p17:=fun hu=>k201 hu p9
   let p18:=nn (fun hu=>k2 p16 hu p17)
   let p19:=fun hu=>k330 p18 hu
   k22 p12 p19 p0
  have k420:c 6 = 2 → c 24 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=nn (fun hu=>k12 hu a4 p0)
   let p2:=fun hu=>k167 p1 hu
   let p3:=fun hu=>k137 hu a5
   let p4:=nn (fun hu=>k17 p2 hu p3)
   let p5:=fun hu=>k147 p4 hu
   let p6:=fun hu=>k274 a0 hu
   let p7:=nn (fun hu=>k46 hu p5 p6)
   let p8:=fun hu=>k296 hu p7
   let p9:=fun hu=>k311 hu p1
   let p10:=fun hu=>k320 hu a5
   let p11:=nn (fun hu=>k3 p9 hu p10)
   let p12:=fun hu=>k255 p11 hu
   let p13:=fun hu=>k115 hu a0
   let p14:=fun hu=>k231 hu a5
   let p15:=fun hu=>k416 hu p8 p12 p13 a1 a2 p14 a6
   let p16:=fun hu=>k105 hu p4
   let p17:=fun hu=>k411 a6 hu a5
   let p18:=fun hu=>k419 hu p16 a1 a2 a3 p17 a5
   let p19:=nn (fun hu=>k64 p15 hu p18)
   let p20:=fun hu=>k324 hu p19
   let p21:=fun hu=>k417 hu p15 p8 p16 p13 a1 a2 a3 a5 a6
   let p22:=nn (fun hu=>k37 p21 p12 hu)
   let p23:=fun hu=>k109 p22 hu
   let p24:=nn (fun hu=>k51 hu p20 p23)
   let p25:=fun hu=>k164 hu p24
   let p26:=fun hu=>k188 p11 hu
   let p27:=nn (fun hu=>k23 p25 p26 hu)
   let p28:=fun hu=>k265 hu p27
   let p29:=fun hu=>k418 hu p28 p16 a1 a2 a3 a5
   let p30:=nn (fun hu=>k72 p29 hu p17)
   let p31:=fun hu=>k88 hu p30
   let p32:=fun hu=>k198 hu a5
   let p33:=nn (fun hu=>k19 hu p31 p32)
   let p34:=fun hu=>k407 hu p16 p32
   let p35:=nn (fun hu=>k398 a2 hu p25 p16 a1 a5)
   let p36:=fun hu=>k117 hu p19
   let p37:=nn (fun hu=>k381 p35 p25 p36 hu)
   let p38:=fun hu=>k159 p37 hu
   let p39:=nn (fun hu=>k69 hu p34 p38)
   k143 p33 p39
  have k421:c 35 ≠ 0 → c 35 ≠ 1 → c 24 = 0 → c 5 ≠ 1 → c 24 ≠ 2 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k51 a0 a1 hu)
   let p1:=fun hu=>k240 hu p0
   let p2:=fun hu=>k320 hu a7
   let p3:=fun hu=>k389 hu a6 a5 a0 p2
   let p4:=fun hu=>k231 hu a7
   k412 a3 p1 p3 a0 a2 a4 p4
  have k422:c 35 ≠ 0 → c 45 ≠ 2 → c 24 = 0 → c 5 ≠ 1 → c 24 ≠ 2 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k320 hu a7
   let p2:=fun hu=>k389 hu a6 a5 a0 p1
   let p3:=fun hu=>k231 hu a7
   let p4:=nn (fun hu=>k412 a3 hu p2 a0 a2 a4 p3)
   let p5:=fun hu=>k261 p4 hu
   let p6:=nn (fun hu=>k58 hu p0 p5)
   let p7:=nn (fun hu=>k421 a0 hu a2 a3 a4 a5 a6 a7)
   let p8:=fun hu=>k324 p7 hu
   let p9:=nn (fun hu=>k64 hu p8 a1)
   k217 p6 p9
  have k423:c 24 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k420 hu a0 a1 a2 a3 a4 a5
   let p1:=nn (fun hu=>k11 a1 hu p0)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k137 hu a4
   let p4:=fun hu=>k406 hu p2 p3
   let p5:=fun hu=>k411 a5 hu a4
   let p6:=fun hu=>k419 hu p4 a0 a1 a2 p5 a4
   let p7:=fun hu=>k130 p1 hu
   let p8:=nn (fun hu=>k34 hu p7 a0)
   let p9:=fun hu=>k114 hu p1
   let p10:=nn (fun hu=>k422 hu p6 p8 p9 a0 a2 a3 a4)
   let p11:=fun hu=>k164 hu p10
   let p12:=nn (fun hu=>k398 a1 hu p11 p4 a0 a4)
   let p13:=fun hu=>k323 p10 hu
   let p14:=nn (fun hu=>k64 p13 hu p6)
   let p15:=fun hu=>k117 hu p14
   let p16:=nn (fun hu=>k381 p12 p11 p15 hu)
   let p17:=fun hu=>k290 p8 hu
   let p18:=nn (fun hu=>k72 p17 hu p5)
   let p19:=fun hu=>k88 hu p18
   let p20:=fun hu=>k198 hu a4
   let p21:=nn (fun hu=>k19 hu p19 p20)
   let p22:=fun hu=>k143 p21 hu
   let p23:=fun hu=>k407 hu p4 p20
   let p24:=nn (fun hu=>k69 p22 p23 hu)
   k159 p16 p24
  have k424:c 44 = 1 → c 35 = 0 → c 5 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a1
   let p1:=fun hu=>k99 hu a0
   let p2:=nn (fun hu=>k37 p0 p1 hu)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k238 hu a1
   let p5:=fun hu=>k377 hu p3 p4
   let p6:=fun hu=>k152 hu a0
   let p7:=nn (fun hu=>k49 hu p6 a3)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k45 p8 hu p3)
   let p10:=fun hu=>k224 p9 hu
   let p11:=fun hu=>k84 hu p7
   let p12:=nn (fun hu=>k9 p11 a2 hu)
   let p13:=fun hu=>k127 p12 hu
   k55 p5 p10 p13
  have k425:c 35 = 0 → c 15 ≠ 0 → c 50 ≠ 1 → c 5 ≠ 1 → c 41 = 1 → c 34 ≠ 2 → c 52 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k424 hu a0 a3 a5
   let p1:=nn (fun hu=>k63 hu p0 a7)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k72 p2 hu a6)
   let p4:=fun hu=>k88 hu p3
   let p5:=nn (fun hu=>k19 hu p4 a8)
   let p6:=fun hu=>k143 p5 hu
   let p7:=nn (fun hu=>k69 p6 a2 hu)
   let p8:=fun hu=>k159 hu p7
   let p9:=nn (fun hu=>k381 a4 a1 hu p8)
   let p10:=fun hu=>k330 hu p9
   let p11:=fun hu=>k201 hu p7
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k345 p12 hu
   let p14:=fun hu=>k362 hu
   let p15:=fun hu=>k323 a0 hu
   let p16:=fun hu=>k117 p9 hu
   let p17:=nn (fun hu=>k64 p15 p16 hu)
   let p18:=fun hu=>k150 p17 hu
   k66 p13 p14 p18
  have k426:c 44 = 0 → c 45 ≠ 1 → c 28 ≠ 1 → c 25 ≠ 1 → c 15 ≠ 0 → c 50 ≠ 1 → c 41 = 1 → c 34 ≠ 2 → c 52 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a8)
   let p2:=fun hu=>k88 hu p1
   let p3:=nn (fun hu=>k19 hu p2 a9)
   let p4:=fun hu=>k143 p3 hu
   let p5:=nn (fun hu=>k69 p4 a5 hu)
   let p6:=fun hu=>k159 hu p5
   let p7:=nn (fun hu=>k381 a6 a4 hu p6)
   let p8:=fun hu=>k330 hu p7
   let p9:=fun hu=>k201 hu p5
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k345 p10 hu
   let p12:=fun hu=>k362 hu
   let p13:=fun hu=>k357 hu
   let p14:=fun hu=>k151 hu a0
   let p15:=nn (fun hu=>k49 p14 hu a7)
   let p16:=fun hu=>k236 hu p15
   let p17:=fun hu=>k98 hu a0
   let p18:=nn (fun hu=>k37 p17 a3 hu)
   let p19:=fun hu=>k341 p18 hu
   let p20:=nn (fun hu=>k45 hu p16 p19)
   let p21:=fun hu=>k266 hu p20
   let p22:=nn (fun hu=>k41 p21 a2 hu)
   let p23:=fun hu=>k261 p22 hu
   let p24:=nn (fun hu=>k58 hu p13 p23)
   let p25:=fun hu=>k217 p24 hu
   let p26:=nn (fun hu=>k64 p25 a1 hu)
   let p27:=fun hu=>k150 p26 hu
   k66 p11 p12 p27
  have k427:c 15 ≠ 0 → c 50 ≠ 1 → c 5 ≠ 1 → c 41 = 1 → c 34 ≠ 2 → c 41 ≠ 0 → c 7 ≠ 1 → c 52 ≠ 2 → c 1 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k425 hu a0 a1 a2 a3 a4 a7 a9 a10
   let p1:=fun hu=>k120 hu a3
   let p2:=nn (fun hu=>k23 a0 p1 hu)
   let p3:=fun hu=>k166 p2 hu
   let p4:=nn (fun hu=>k51 p0 hu p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k239 hu p4
   let p7:=fun hu=>k389 hu a6 a5 p0 a8
   let p8:=fun hu=>k426 hu p5 p6 p7 a0 a1 a3 a4 a7 a10
   let p9:=nn (fun hu=>k63 p8 hu a9)
   let p10:=fun hu=>k191 p9 hu
   let p11:=nn (fun hu=>k72 hu p10 a7)
   let p12:=fun hu=>k342 hu p11
   let p13:=fun hu=>k287 hu a3
   let p14:=nn (fun hu=>k39 p12 p13 hu)
   let p15:=fun hu=>k159 p14 hu
   let p16:=nn (fun hu=>k69 hu a1 p15)
   let p17:=fun hu=>k199 hu p16
   let p18:=fun hu=>k152 hu p9
   let p19:=nn (fun hu=>k49 hu p18 a4)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k84 hu p19
   let p22:=nn (fun hu=>k9 p21 a2 hu)
   let p23:=fun hu=>k127 p22 hu
   let p24:=fun hu=>k402 hu p7 p20 p23
   let p25:=nn (fun hu=>k64 hu p5 p24)
   let p26:=fun hu=>k116 hu p25
   let p27:=fun hu=>k265 hu p2
   let p28:=nn (fun hu=>k22 p26 hu p27)
   let p29:=fun hu=>k330 hu p28
   let p30:=fun hu=>k149 p25 hu
   let p31:=fun hu=>k362 hu
   let p32:=nn (fun hu=>k66 p30 p31 hu)
   let p33:=fun hu=>k346 hu p32
   k2 p17 p29 p33
  have k428:c 44 = 1 → c 25 ≠ 1 → c 14 ≠ 0 → c 50 ≠ 1 → c 5 ≠ 1 → c 26 ≠ 1 → c 34 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a7)
   let p2:=fun hu=>k342 hu p1
   let p3:=nn (fun hu=>k39 p2 a5 hu)
   let p4:=fun hu=>k156 hu p3
   let p5:=nn (fun hu=>k22 a2 hu p4)
   let p6:=fun hu=>k117 p5 hu
   let p7:=fun hu=>k152 hu a0
   let p8:=nn (fun hu=>k49 hu p7 a6)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k84 hu p8
   let p11:=nn (fun hu=>k9 p10 a4 hu)
   let p12:=fun hu=>k127 p11 hu
   let p13:=fun hu=>k402 hu a1 p9 p12
   let p14:=nn (fun hu=>k64 hu p6 p13)
   let p15:=fun hu=>k149 p14 hu
   let p16:=fun hu=>k362 hu
   let p17:=fun hu=>k159 p3 hu
   let p18:=nn (fun hu=>k69 hu a3 p17)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k330 hu p5
   let p21:=nn (fun hu=>k2 p19 p20 hu)
   let p22:=fun hu=>k346 p21 hu
   k66 p15 p16 p22
  have k429:c 6 ≠ 0 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k357 hu
   let p2:=nn (fun hu=>k423 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k131 hu p2
   let p4:=nn (fun hu=>k11 a0 hu p3)
   let p5:=fun hu=>k273 p4 hu
   let p6:=fun hu=>k137 hu a3
   let p7:=fun hu=>k406 hu p5 p6
   let p8:=fun hu=>k198 hu a3
   let p9:=fun hu=>k407 hu p7 p8
   let p10:=fun hu=>k114 hu p4
   let p11:=fun hu=>k95 p2 hu
   let p12:=nn (fun hu=>k59 a1 hu p11)
   let p13:=fun hu=>k209 p2 hu
   let p14:=fun hu=>k411 a4 hu a3
   let p15:=fun hu=>k320 hu a3
   let p16:=fun hu=>k231 hu a3
   let p17:=nn (fun hu=>k427 hu p9 p10 p12 p13 a1 a2 p14 p15 p16 p8)
   let p18:=fun hu=>k164 p17 hu
   let p19:=fun hu=>k389 hu a2 a1 p18 p15
   let p20:=fun hu=>k263 hu p17
   let p21:=fun hu=>k287 hu p12
   let p22:=fun hu=>k428 hu p19 p20 p9 p10 p21 p13 p14
   let p23:=nn (fun hu=>k63 hu p22 p16)
   let p24:=fun hu=>k151 hu p23
   let p25:=nn (fun hu=>k49 p24 hu p13)
   let p26:=fun hu=>k236 hu p25
   let p27:=fun hu=>k98 hu p23
   let p28:=nn (fun hu=>k37 p27 p19 hu)
   let p29:=fun hu=>k341 p28 hu
   let p30:=nn (fun hu=>k45 hu p26 p29)
   let p31:=fun hu=>k266 hu p30
   let p32:=fun hu=>k109 p28 hu
   let p33:=nn (fun hu=>k51 p18 hu p32)
   let p34:=fun hu=>k239 hu p33
   let p35:=nn (fun hu=>k41 p31 p34 hu)
   let p36:=fun hu=>k261 p35 hu
   let p37:=nn (fun hu=>k58 hu p1 p36)
   let p38:=fun hu=>k217 p37 hu
   let p39:=fun hu=>k324 p33 hu
   let p40:=nn (fun hu=>k64 p38 p39 hu)
   let p41:=fun hu=>k150 p40 hu
   let p42:=nn (fun hu=>k66 hu p0 p41)
   let p43:=fun hu=>k345 hu p42
   let p44:=fun hu=>k118 hu p40
   let p45:=nn (fun hu=>k22 p20 hu p44)
   let p46:=fun hu=>k330 hu p45
   let p47:=fun hu=>k190 p23 hu
   let p48:=nn (fun hu=>k72 p47 hu p14)
   let p49:=fun hu=>k88 hu p48
   let p50:=nn (fun hu=>k19 hu p49 p8)
   let p51:=fun hu=>k143 p50 hu
   let p52:=nn (fun hu=>k69 p51 p9 hu)
   let p53:=fun hu=>k201 hu p52
   k2 p43 p46 p53
  have k430:c 10 = 1 → c 20 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k356 hu
   let p2:=fun hu=>k302 a0 hu
   let p3:=nn (fun hu=>k31 p1 p2 hu)
   let p4:=fun hu=>k249 hu p3
   let p5:=nn (fun hu=>k26 hu p0 p4)
   let p6:=nn (fun hu=>k406 a0 hu a2)
   let p7:=fun hu=>k297 hu p6
   let p8:=nn (fun hu=>k29 hu p7 a1)
   k77 p5 p8
  have k431:c 44 = 0 → c 35 ≠ 0 → c 34 ≠ 2 → c 41 = 1 → c 5 ≠ 0 → c 41 ≠ 0 → c 7 ≠ 1 → c 52 ≠ 2 → c 1 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k151 hu a0
   let p3:=nn (fun hu=>k49 p2 hu a2)
   let p4:=fun hu=>k236 hu p3
   let p5:=fun hu=>k98 hu a0
   let p6:=fun hu=>k389 hu a6 a5 a1 a8
   let p7:=nn (fun hu=>k37 p5 p6 hu)
   let p8:=fun hu=>k341 p7 hu
   let p9:=nn (fun hu=>k45 hu p4 p8)
   let p10:=fun hu=>k266 hu p9
   let p11:=fun hu=>k109 p7 hu
   let p12:=nn (fun hu=>k51 a1 hu p11)
   let p13:=fun hu=>k239 hu p12
   let p14:=nn (fun hu=>k41 p10 p13 hu)
   let p15:=fun hu=>k261 p14 hu
   let p16:=nn (fun hu=>k58 hu p1 p15)
   let p17:=fun hu=>k217 p16 hu
   let p18:=fun hu=>k324 p12 hu
   let p19:=nn (fun hu=>k64 p17 p18 hu)
   let p20:=fun hu=>k150 p19 hu
   let p21:=nn (fun hu=>k66 hu p0 p20)
   let p22:=fun hu=>k345 hu p21
   let p23:=fun hu=>k85 hu p3
   let p24:=nn (fun hu=>k9 a4 p23 hu)
   let p25:=fun hu=>k92 p24 hu
   let p26:=fun hu=>k430 hu p25 a11
   let p27:=fun hu=>k407 hu p26 a10
   let p28:=nn (fun hu=>k426 a0 p18 p13 p6 hu p27 a3 a2 a7 a10)
   let p29:=fun hu=>k263 hu p28
   let p30:=fun hu=>k118 hu p19
   let p31:=nn (fun hu=>k22 p29 hu p30)
   let p32:=fun hu=>k330 hu p31
   let p33:=fun hu=>k190 a0 hu
   let p34:=nn (fun hu=>k72 p33 hu a7)
   let p35:=fun hu=>k88 hu p34
   let p36:=nn (fun hu=>k19 hu p35 a10)
   let p37:=fun hu=>k143 p36 hu
   let p38:=nn (fun hu=>k69 p37 p27 hu)
   let p39:=fun hu=>k201 hu p38
   k2 p22 p32 p39
  have k432:c 5 ≠ 1 → c 44 = 1 → c 25 ≠ 1 → c 34 ≠ 2 → c 41 = 1 → c 41 ≠ 0 → c 7 ≠ 1 → c 52 ≠ 2 → c 1 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k191 a1 hu
   let p1:=nn (fun hu=>k72 hu p0 a7)
   let p2:=fun hu=>k87 hu p1
   let p3:=nn (fun hu=>k19 p2 hu a10)
   let p4:=fun hu=>k144 p3 hu
   let p5:=fun hu=>k287 hu a4
   let p6:=nn (fun hu=>k428 a1 a2 hu p4 a0 p5 a3 a7)
   let p7:=nn (fun hu=>k427 hu p4 a0 a4 a3 a5 a6 a7 a8 a9 a10)
   k263 p6 p7
  have k433:c 14 = 1 → c 45 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a1)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k330 hu a0
   let p5:=nn (fun hu=>k2 a2 p4 hu)
   let p6:=fun hu=>k346 p5 hu
   k66 p2 p3 p6
  have k434:c 35 ≠ 0 → c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a3
   let p1:=fun hu=>k389 hu a2 a1 a0 p0
   let p2:=nn (fun hu=>k429 hu a1 a2 a3 a4)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k132 p2 hu
   let p5:=nn (fun hu=>k12 p4 a2 hu)
   let p6:=fun hu=>k180 p5 hu
   let p7:=nn (fun hu=>k59 a1 hu p6)
   let p8:=fun hu=>k94 hu p7
   let p9:=nn (fun hu=>k34 p3 p8 hu)
   let p10:=fun hu=>k209 p9 hu
   let p11:=fun hu=>k113 hu p2
   let p12:=fun hu=>k411 a4 hu a3
   let p13:=fun hu=>k231 hu a3
   let p14:=fun hu=>k198 hu a3
   let p15:=fun hu=>k137 hu a3
   let p16:=fun hu=>k431 hu a0 p10 p7 p11 a1 a2 p12 p0 p13 p14 p15
   let p17:=nn (fun hu=>k63 p16 hu p13)
   let p18:=fun hu=>k152 hu p17
   let p19:=nn (fun hu=>k49 hu p18 p10)
   let p20:=fun hu=>k235 hu p19
   let p21:=nn (fun hu=>k432 hu p17 p1 p10 p7 a1 a2 p12 p0 p13 p14)
   let p22:=fun hu=>k10 p21 hu
   let p23:=fun hu=>k191 p17 hu
   let p24:=nn (fun hu=>k72 hu p23 p12)
   let p25:=fun hu=>k87 hu p24
   let p26:=nn (fun hu=>k19 p25 hu p14)
   let p27:=fun hu=>k233 hu p26
   let p28:=fun hu=>k379 hu p27 p15
   let p29:=nn (fun hu=>k397 p2 hu p22 p28 a4)
   let p30:=fun hu=>k56 p29 hu
   let p31:=fun hu=>k402 hu p1 p20 p30
   let p32:=fun hu=>k144 p26 hu
   let p33:=fun hu=>k342 hu p24
   let p34:=fun hu=>k287 hu p7
   let p35:=nn (fun hu=>k39 p33 p34 hu)
   let p36:=fun hu=>k159 p35 hu
   let p37:=nn (fun hu=>k69 hu p32 p36)
   let p38:=fun hu=>k199 hu p37
   let p39:=fun hu=>k433 hu p31 p38
   let p40:=fun hu=>k156 hu p35
   let p41:=nn (fun hu=>k22 hu p39 p40)
   let p42:=fun hu=>k116 p41 hu
   let p43:=nn (fun hu=>k64 p42 hu p31)
   let p44:=fun hu=>k324 hu p43
   let p45:=fun hu=>k263 p41 hu
   let p46:=fun hu=>k120 hu p7
   let p47:=nn (fun hu=>k23 p45 p46 hu)
   let p48:=fun hu=>k166 p47 hu
   k51 a0 p44 p48
  have k435:c 50 = 0 → c 38 ≠ 0 → c 35 = 0 → c 41 = 1 → c 6 = 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k164 hu a2
   let p1:=fun hu=>k70 a0 hu
   let p2:=fun hu=>k129 a4 hu
   let p3:=fun hu=>k94 hu a3
   let p4:=nn (fun hu=>k34 p2 p3 hu)
   let p5:=fun hu=>k209 p4 hu
   let p6:=fun hu=>k411 a6 hu a5
   let p7:=fun hu=>k231 hu a5
   let p8:=fun hu=>k198 hu a5
   let p9:=nn (fun hu=>k425 a2 p0 p1 hu a3 p5 p6 p7 p8)
   let p10:=fun hu=>k143 hu a0
   let p11:=nn (fun hu=>k19 p10 hu p8)
   let p12:=fun hu=>k233 hu p11
   let p13:=fun hu=>k137 hu a5
   let p14:=fun hu=>k379 hu p12 p13
   let p15:=nn (fun hu=>k397 a4 a1 hu p14 a6)
   k10 p9 p15
  have k436:c 50 = 1 → c 34 ≠ 2 → c 5 ≠ 0 → c 52 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k407 a0 hu a5)
   let p1:=nn (fun hu=>k430 p0 hu a6)
   let p2:=fun hu=>k92 hu p1
   let p3:=nn (fun hu=>k9 a2 hu p2)
   let p4:=fun hu=>k85 p3 hu
   let p5:=nn (fun hu=>k49 hu p4 a1)
   let p6:=fun hu=>k144 hu a0
   let p7:=nn (fun hu=>k19 hu p6 a5)
   let p8:=fun hu=>k87 p7 hu
   let p9:=nn (fun hu=>k72 p8 hu a3)
   let p10:=fun hu=>k191 hu p9
   let p11:=nn (fun hu=>k63 hu p10 a4)
   k151 p5 p11
  have k437:c 38 ≠ 0 → c 35 = 0 → c 41 = 1 → c 6 = 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k164 hu a1
   let p1:=fun hu=>k129 a3 hu
   let p2:=fun hu=>k94 hu a2
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=fun hu=>k113 hu a3
   let p6:=fun hu=>k411 a5 hu a4
   let p7:=fun hu=>k231 hu a4
   let p8:=fun hu=>k198 hu a4
   let p9:=fun hu=>k137 hu a4
   let p10:=fun hu=>k436 hu p4 p5 p6 p7 p8 p9
   let p11:=nn (fun hu=>k425 a1 p0 p10 hu a2 p4 p6 p7 p8)
   let p12:=fun hu=>k10 p11 hu
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k435 hu a0 a1 a2 a3 a4 a5
   let p15:=nn (fun hu=>k69 p14 p10 hu)
   let p16:=fun hu=>k124 hu p15
   let p17:=nn (fun hu=>k33 p13 hu p16)
   let p18:=fun hu=>k78 hu p17
   let p19:=fun hu=>k379 hu p18 p9
   k397 a3 a0 p12 p19 a5
  have k438:c 41 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k434 hu a0 a1 a2 a3)
   let p1:=fun hu=>k238 hu p0
   let p2:=nn (fun hu=>k429 hu a0 a1 a2 a3)
   let p3:=fun hu=>k132 p2 hu
   let p4:=nn (fun hu=>k12 p3 a1 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=nn (fun hu=>k59 a0 hu p5)
   let p7:=nn (fun hu=>k437 hu p0 p6 p2 a2 a3)
   let p8:=nn (fun hu=>k377 p7 hu p1)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k41 p1 hu p9)
   let p11:=fun hu=>k223 hu p7
   let p12:=fun hu=>k164 hu p0
   let p13:=fun hu=>k129 p2 hu
   let p14:=fun hu=>k94 hu p6
   let p15:=nn (fun hu=>k34 p13 p14 hu)
   let p16:=fun hu=>k209 p15 hu
   let p17:=fun hu=>k113 hu p2
   let p18:=fun hu=>k411 a3 hu a2
   let p19:=fun hu=>k231 hu a2
   let p20:=fun hu=>k198 hu a2
   let p21:=fun hu=>k137 hu a2
   let p22:=fun hu=>k436 hu p16 p17 p18 p19 p20 p21
   let p23:=nn (fun hu=>k425 p0 p12 p22 hu p6 p16 p18 p19 p20)
   let p24:=fun hu=>k85 p23 hu
   k396 p10 p11 p24 p12 a2
  have k439:c 52 = 1 → c 50 ≠ 1 → c 26 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a3)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k343 hu a0
   let p4:=nn (fun hu=>k39 a2 p3 hu)
   let p5:=fun hu=>k159 p4 hu
   k69 p2 a1 p5
  have k440:c 35 = 0 → c 6 = 0 → c 52 = 0 → c 15 ≠ 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 hu a2
   let p1:=fun hu=>k231 hu a4
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k238 hu a0
   let p4:=fun hu=>k87 hu a2
   let p5:=fun hu=>k198 hu a4
   let p6:=nn (fun hu=>k19 p4 hu p5)
   let p7:=fun hu=>k233 hu p6
   let p8:=fun hu=>k137 hu a4
   let p9:=fun hu=>k379 hu p7 p8
   let p10:=nn (fun hu=>k399 hu a1 a3 p3 p9 a5 a4)
   let p11:=fun hu=>k10 hu p10
   let p12:=fun hu=>k86 p10 hu
   k424 p2 a0 p11 p12
  have k441:c 28 ≠ 0 → c 6 = 0 → c 52 = 0 → c 15 ≠ 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 hu a2
   let p1:=fun hu=>k231 hu a4
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k152 hu p2
   let p4:=fun hu=>k87 hu a2
   let p5:=fun hu=>k198 hu a4
   let p6:=nn (fun hu=>k19 p4 hu p5)
   let p7:=fun hu=>k233 hu p6
   let p8:=fun hu=>k137 hu a4
   let p9:=fun hu=>k379 hu p7 p8
   let p10:=nn (fun hu=>k399 hu a1 a3 a0 p9 a5 a4)
   let p11:=fun hu=>k86 p10 hu
   let p12:=nn (fun hu=>k49 hu p3 p11)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k396 hu p13 p3 a3 a4
   let p15:=nn (fun hu=>k41 a0 p14 hu)
   let p16:=fun hu=>k268 p15 hu
   let p17:=nn (fun hu=>k45 p13 hu p16)
   let p18:=fun hu=>k377 hu p16 a0
   let p19:=fun hu=>k127 p10 hu
   let p20:=nn (fun hu=>k55 p18 hu p19)
   k224 p17 p20
  have k442:c 35 = 1 → c 5 ≠ 1 → c 34 ≠ 2 → c 45 ≠ 2 → c 44 = 1 → c 50 ≠ 1 → c 15 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a3)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k165 hu a0
   let p4:=nn (fun hu=>k23 a6 p3 hu)
   let p5:=fun hu=>k265 hu p4
   let p6:=nn (fun hu=>k22 p2 hu p5)
   let p7:=fun hu=>k99 hu a4
   let p8:=nn (fun hu=>k428 a4 p7 p2 a5 a1 hu a2 a7)
   k155 p6 p8
  have k443:c 35 ≠ 1 → c 35 ≠ 0 → c 25 ≠ 1 → c 15 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k375 hu a3 a0 a4
   let p1:=nn (fun hu=>k51 a1 a0 hu)
   let p2:=fun hu=>k109 hu p1
   k37 p0 a2 p2
  have k444:c 6 = 0 → c 50 ≠ 1 → c 41 = 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 hu a2
   let p1:=fun hu=>k198 hu a3
   let p2:=fun hu=>k439 hu a1 p0 p1
   let p3:=fun hu=>k411 a4 hu a3
   let p4:=nn (fun hu=>k72 hu p2 p3)
   let p5:=fun hu=>k119 hu a2
   let p6:=fun hu=>k440 hu a0 p4 p5 a3 a4
   let p7:=fun hu=>k190 hu p4
   let p8:=fun hu=>k231 hu a3
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k99 hu p9
   let p11:=fun hu=>k320 hu a3
   let p12:=nn (fun hu=>k443 hu p6 p10 p5 p11)
   let p13:=fun hu=>k324 p12 hu
   let p14:=nn (fun hu=>k441 hu a0 p4 p5 a3 a4)
   let p15:=fun hu=>k260 p14 hu
   let p16:=fun hu=>k357 hu
   let p17:=nn (fun hu=>k58 p15 p16 hu)
   let p18:=fun hu=>k218 p17 hu
   let p19:=nn (fun hu=>k64 hu p13 p18)
   let p20:=fun hu=>k116 hu p19
   let p21:=fun hu=>k165 hu p12
   let p22:=nn (fun hu=>k23 p5 p21 hu)
   let p23:=fun hu=>k265 hu p22
   let p24:=nn (fun hu=>k22 p20 hu p23)
   let p25:=nn (fun hu=>k433 p24 p18 hu)
   let p26:=fun hu=>k199 p25 hu
   let p27:=fun hu=>k155 p24 hu
   let p28:=nn (fun hu=>k39 p0 p27 hu)
   let p29:=fun hu=>k159 p28 hu
   k69 p26 a1 p29
  have k445:c 50 ≠ 1 → c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k438 hu a1 a2 a3)
   let p1:=fun hu=>k286 hu p0
   let p2:=fun hu=>k198 hu a2
   let p3:=fun hu=>k439 hu a0 p1 p2
   let p4:=fun hu=>k411 a3 hu a2
   let p5:=nn (fun hu=>k72 hu p3 p4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k231 hu a2
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k444 hu a0 p0 a2 a3
   let p10:=fun hu=>k178 hu p0
   let p11:=nn (fun hu=>k12 p10 a1 hu)
   let p12:=fun hu=>k134 hu p11
   let p13:=nn (fun hu=>k11 p9 hu p12)
   let p14:=fun hu=>k114 hu p13
   let p15:=fun hu=>k87 hu p5
   let p16:=nn (fun hu=>k19 p15 hu p2)
   let p17:=fun hu=>k233 hu p16
   let p18:=fun hu=>k137 hu a2
   let p19:=nn (fun hu=>k380 p0 p9 p17 hu p18)
   let p20:=fun hu=>k209 p19 hu
   let p21:=fun hu=>k424 p8 hu p14 p20
   let p22:=fun hu=>k99 hu p8
   let p23:=fun hu=>k119 hu p0
   let p24:=fun hu=>k320 hu a2
   let p25:=nn (fun hu=>k443 hu p21 p22 p23 p24)
   let p26:=nn (fun hu=>k442 p25 p14 p20 hu p8 a0 p23 p4)
   let p27:=fun hu=>k152 hu p8
   let p28:=nn (fun hu=>k49 hu p27 p20)
   let p29:=fun hu=>k235 hu p28
   let p30:=fun hu=>k84 hu p28
   let p31:=nn (fun hu=>k9 p30 p14 hu)
   let p32:=fun hu=>k127 p31 hu
   k402 p26 p22 p29 p32
  have k446:c 7 ≠ 1 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k445 hu a0 a1 a2)
   let p1:=nn (fun hu=>k438 hu a0 a1 a2)
   let p2:=fun hu=>k93 hu p1
   let p3:=fun hu=>k144 hu p0
   let p4:=fun hu=>k198 hu a1
   let p5:=nn (fun hu=>k19 hu p3 p4)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k411 a2 hu a1
   let p8:=nn (fun hu=>k72 p6 hu p7)
   let p9:=fun hu=>k291 hu p8
   let p10:=nn (fun hu=>k34 p2 p9 hu)
   let p11:=fun hu=>k209 p10 hu
   let p12:=nn (fun hu=>k407 p0 hu p4)
   let p13:=fun hu=>k137 hu a1
   let p14:=nn (fun hu=>k406 p12 hu p13)
   let p15:=fun hu=>k273 hu p14
   let p16:=fun hu=>k178 hu p1
   let p17:=nn (fun hu=>k12 p16 a0 hu)
   let p18:=fun hu=>k134 hu p17
   let p19:=nn (fun hu=>k11 hu p15 p18)
   let p20:=fun hu=>k113 hu p19
   let p21:=fun hu=>k231 hu a1
   k436 p0 p11 p20 p7 p21 p4 p13
  have k447:c 50 = 1 → c 24 ≠ 0 → c 6 ≠ 1 → c 52 ≠ 2 → c 44 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a5)
   let p2:=fun hu=>k87 p1 hu
   let p3:=nn (fun hu=>k72 p2 hu a3)
   let p4:=fun hu=>k291 hu p3
   let p5:=nn (fun hu=>k34 a1 p4 hu)
   let p6:=fun hu=>k209 p5 hu
   let p7:=nn (fun hu=>k436 a0 p6 hu a3 a4 a5 a6)
   let p8:=fun hu=>k131 hu p5
   let p9:=nn (fun hu=>k11 hu a2 p8)
   k113 p7 p9
  have k448:c 41 = 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k446 hu a1 a2)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k411 a2 hu a1
   let p4:=fun hu=>k231 hu a1
   let p5:=fun hu=>k198 hu a1
   let p6:=fun hu=>k137 hu a1
   let p7:=fun hu=>k447 hu p0 p2 p3 p4 p5 p6
   let p8:=fun hu=>k444 hu p7 a0 a1 a2
   let p9:=nn (fun hu=>k11 p8 p2 hu)
   let p10:=fun hu=>k178 hu a0
   let p11:=nn (fun hu=>k378 p9 p10 hu p6)
   let p12:=fun hu=>k286 hu a0
   let p13:=fun hu=>k439 hu p7 p12 p5
   let p14:=nn (fun hu=>k72 hu p13 p3)
   let p15:=fun hu=>k87 hu p14
   let p16:=nn (fun hu=>k19 p15 hu p5)
   k233 p11 p16
  have k449:c 52 = 0 → c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 hu a1 a2
   let p1:=nn (fun hu=>k446 hu a1 a2)
   let p2:=fun hu=>k179 p1 hu
   let p3:=nn (fun hu=>k59 p0 p2 hu)
   let p4:=fun hu=>k13 hu p1
   let p5:=fun hu=>k320 hu a1
   let p6:=nn (fun hu=>k410 p3 hu p4 p5)
   let p7:=fun hu=>k190 hu a0
   let p8:=fun hu=>k231 hu a1
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k87 hu a0
   let p11:=fun hu=>k198 hu a1
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k233 hu p12
   let p14:=fun hu=>k95 hu p3
   let p15:=nn (fun hu=>k374 p3 p9 hu p13 a2 p14 a1)
   k165 p6 p15
  have k450:c 53 = 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k449 hu a0 a1
   let p3:=fun hu=>k411 a1 hu a0
   let p4:=nn (fun hu=>k72 p2 hu p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k448 hu a0 a1
   let p7:=nn (fun hu=>k446 hu a0 a1)
   let p8:=fun hu=>k179 p7 hu
   let p9:=nn (fun hu=>k59 p6 p8 hu)
   let p10:=fun hu=>k95 hu p9
   let p11:=nn (fun hu=>k34 hu p5 p10)
   let p12:=fun hu=>k129 hu p11
   let p13:=fun hu=>k312 hu p7
   let p14:=fun hu=>k320 hu a0
   let p15:=nn (fun hu=>k3 hu p13 p14)
   let p16:=fun hu=>k187 p15 hu
   let p17:=nn (fun hu=>k398 p12 p8 p16 hu p10 a0)
   let p18:=fun hu=>k78 p17 hu
   let p19:=nn (fun hu=>k33 p1 p18 hu)
   let p20:=fun hu=>k128 hu p19
   let p21:=nn (fun hu=>k27 hu p0 p20)
   let p22:=fun hu=>k112 hu p21
   let p23:=fun hu=>k88 hu p4
   let p24:=fun hu=>k198 hu a0
   let p25:=nn (fun hu=>k19 hu p23 p24)
   let p26:=fun hu=>k143 p25 hu
   let p27:=fun hu=>k124 p19 hu
   let p28:=nn (fun hu=>k69 p26 hu p27)
   let p29:=fun hu=>k200 hu p28
   let p30:=fun hu=>k343 hu p4
   let p31:=fun hu=>k288 hu p9
   let p32:=nn (fun hu=>k39 hu p30 p31)
   let p33:=fun hu=>k154 hu p32
   let p34:=fun hu=>k13 hu p7
   let p35:=nn (fun hu=>k410 p9 hu p34 p14)
   let p36:=fun hu=>k264 hu p35
   let p37:=nn (fun hu=>k22 p33 p36 hu)
   let p38:=fun hu=>k331 hu p37
   k2 p22 p29 p38
  have k451:c 41 = 2 → c 24 ≠ 2 → c 14 ≠ 2 → c 0 ≠ 0 → c 26 ≠ 1 → c 53 = 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k39 hu a4 p0)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k22 p2 hu a2)
   let p4:=fun hu=>k264 p3 hu
   let p5:=fun hu=>k121 hu a0
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k164 p6 hu
   let p8:=nn (fun hu=>k433 p3 hu a3)
   let p9:=fun hu=>k325 hu p8
   let p10:=nn (fun hu=>k51 p7 hu p9)
   let p11:=fun hu=>k108 hu p10
   let p12:=fun hu=>k187 hu p6
   let p13:=fun hu=>k319 hu a5
   let p14:=nn (fun hu=>k3 p12 p13 hu)
   let p15:=fun hu=>k256 p14 hu
   let p16:=nn (fun hu=>k37 hu p11 p15)
   let p17:=fun hu=>k339 p16 hu
   let p18:=fun hu=>k401 hu p8 p11
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k236 p19 hu
   let p21:=fun hu=>k98 p16 hu
   let p22:=fun hu=>k230 hu a5
   let p23:=nn (fun hu=>k63 p21 p22 hu)
   let p24:=fun hu=>k153 hu p23
   let p25:=nn (fun hu=>k49 hu p20 p24)
   let p26:=fun hu=>k207 hu p25
   let p27:=fun hu=>k192 p23 hu
   let p28:=nn (fun hu=>k72 a6 hu p27)
   let p29:=fun hu=>k291 hu p28
   k34 p26 p29 a1
  have k452:c 15 = 0 → c 45 = 2 → c 34 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=fun hu=>k325 hu a1
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k187 hu a0
   let p5:=fun hu=>k319 hu a3
   let p6:=nn (fun hu=>k3 p4 p5 hu)
   let p7:=fun hu=>k256 p6 hu
   let p8:=nn (fun hu=>k37 hu p3 p7)
   let p9:=fun hu=>k339 p8 hu
   let p10:=fun hu=>k401 hu a1 p3
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k236 p11 hu
   let p13:=fun hu=>k98 p8 hu
   let p14:=fun hu=>k230 hu a3
   let p15:=nn (fun hu=>k63 p13 p14 hu)
   let p16:=fun hu=>k153 hu p15
   k49 a2 p12 p16
  have k453:c 7 = 2 → c 6 ≠ 0 → c 10 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k134 hu a0
   let p1:=nn (fun hu=>k11 a1 hu p0)
   let p2:=fun hu=>k169 a0 hu
   let p3:=nn (fun hu=>k406 a2 hu p2)
   k273 p1 p3
  have k454:c 24 = 0 → c 41 ≠ 2 → c 14 ≠ 2 → c 10 = 1 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k179 hu p1
   let p4:=fun hu=>k129 hu a0
   let p5:=fun hu=>k453 hu p4 a3
   let p6:=nn (fun hu=>k12 hu p3 p5)
   let p7:=fun hu=>k311 hu p6
   let p8:=fun hu=>k319 hu a4
   let p9:=nn (fun hu=>k3 p7 p8 hu)
   let p10:=fun hu=>k189 p9 hu
   let p11:=nn (fun hu=>k23 hu p2 p10)
   let p12:=fun hu=>k263 hu p11
   let p13:=nn (fun hu=>k22 p12 hu a2)
   let p14:=fun hu=>k207 a0 hu
   let p15:=fun hu=>k452 p11 hu p14 a4
   let p16:=fun hu=>k354 hu
   let p17:=fun hu=>k358 hu
   let p18:=fun hu=>k78 a3 hu
   let p19:=nn (fun hu=>k33 p17 p18 hu)
   let p20:=fun hu=>k128 hu p19
   let p21:=nn (fun hu=>k27 hu p16 p20)
   let p22:=fun hu=>k112 hu p21
   k433 p13 p15 p22
  have k455:c 24 ≠ 2 → c 14 ≠ 2 → c 26 ≠ 1 → c 10 = 1 → c 53 = 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k78 a3 hu
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=fun hu=>k128 hu p3
   let p5:=nn (fun hu=>k27 hu p0 p4)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k451 hu a0 a1 p6 a2 a4 a5
   let p8:=fun hu=>k454 hu p7 a1 a3 a4
   let p9:=nn (fun hu=>k34 p8 hu a0)
   let p10:=fun hu=>k94 p9 hu
   let p11:=nn (fun hu=>k59 hu p10 p7)
   let p12:=fun hu=>k286 hu p11
   let p13:=fun hu=>k291 p9 hu
   let p14:=nn (fun hu=>k72 a5 p13 hu)
   let p15:=fun hu=>k344 hu p14
   k39 p12 a2 p15
  have k456:c 6 ≠ 0 → c 7 ≠ 0 → c 6 ≠ 2 → c 10 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k11 a0 hu a2)
   let p1:=fun hu=>k133 p0 hu
   let p2:=fun hu=>k453 hu a0 a3
   k12 a1 p1 p2
  have k457:c 41 = 0 → c 34 ≠ 2 → c 6 ≠ 2 → c 10 = 1 → c 53 = 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k178 hu a0
   let p2:=nn (fun hu=>k456 hu p1 a2 a3)
   let p3:=fun hu=>k113 hu p2
   let p4:=fun hu=>k359 hu
   let p5:=fun hu=>k356 hu
   let p6:=fun hu=>k302 a3 hu
   let p7:=nn (fun hu=>k31 p5 p6 hu)
   let p8:=fun hu=>k249 hu p7
   let p9:=nn (fun hu=>k26 hu p4 p8)
   let p10:=fun hu=>k77 p9 hu
   let p11:=fun hu=>k272 p2 hu
   let p12:=fun hu=>k161 p7 hu
   let p13:=nn (fun hu=>k46 p11 hu p12)
   let p14:=fun hu=>k297 hu p13
   let p15:=nn (fun hu=>k29 p10 p14 hu)
   let p16:=fun hu=>k92 hu p15
   let p17:=nn (fun hu=>k9 p3 hu p16)
   let p18:=fun hu=>k85 p17 hu
   let p19:=nn (fun hu=>k49 hu p18 a1)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k216 hu p15
   let p22:=nn (fun hu=>k8 hu a5 p21)
   let p23:=fun hu=>k219 p22 hu
   let p24:=fun hu=>k126 p17 hu
   let p25:=nn (fun hu=>k55 p23 p24 hu)
   let p26:=fun hu=>k225 hu p25
   let p27:=nn (fun hu=>k45 p20 hu p26)
   let p28:=fun hu=>k340 hu p27
   let p29:=fun hu=>k151 p19 hu
   let p30:=fun hu=>k230 hu a4
   let p31:=nn (fun hu=>k63 p29 p30 hu)
   let p32:=fun hu=>k100 hu p31
   let p33:=nn (fun hu=>k37 hu p28 p32)
   let p34:=fun hu=>k107 p33 hu
   let p35:=nn (fun hu=>k394 p16 p18 a5 p20 p10 hu)
   let p36:=fun hu=>k240 p35 hu
   let p37:=nn (fun hu=>k51 p34 hu p36)
   let p38:=fun hu=>k165 hu p37
   let p39:=fun hu=>k254 hu p33
   let p40:=fun hu=>k319 hu a4
   let p41:=nn (fun hu=>k3 p39 p40 hu)
   let p42:=fun hu=>k189 p41 hu
   k23 p0 p38 p42
  have k458:c 6 = 0 → c 7 ≠ 1 → c 52 ≠ 2 → c 34 ≠ 2 → c 24 ≠ 0 → c 50 = 1 → c 10 = 1 → c 1 ≠ 1 → c 12 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k132 a0 hu
   let p2:=nn (fun hu=>k12 p1 a1 hu)
   let p3:=fun hu=>k169 p2 hu
   let p4:=nn (fun hu=>k430 a6 hu p3)
   let p5:=fun hu=>k92 hu p4
   let p6:=nn (fun hu=>k9 p0 hu p5)
   let p7:=fun hu=>k85 p6 hu
   let p8:=nn (fun hu=>k49 hu p7 a3)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k313 hu p2
   let p11:=nn (fun hu=>k3 hu a7 p10)
   let p12:=fun hu=>k254 p11 hu
   let p13:=nn (fun hu=>k436 a5 a3 p0 a2 hu a8 p3)
   let p14:=fun hu=>k100 hu p13
   let p15:=nn (fun hu=>k37 p12 hu p14)
   let p16:=fun hu=>k340 p15 hu
   let p17:=fun hu=>k216 hu p4
   let p18:=nn (fun hu=>k8 hu a9 p17)
   let p19:=fun hu=>k219 p18 hu
   let p20:=fun hu=>k126 p6 hu
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k225 hu p21
   k45 p9 p16 p22
  have k459:c 10 = 1 → c 12 = 0 → c 12 ≠ 2 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k78 a0 hu
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=fun hu=>k128 hu p3
   let p5:=nn (fun hu=>k27 hu p0 p4)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k143 a1 hu
   let p8:=fun hu=>k124 p3 hu
   let p9:=nn (fun hu=>k69 p7 hu p8)
   let p10:=fun hu=>k200 hu p9
   let p11:=nn (fun hu=>k2 p6 p10 hu)
   let p12:=fun hu=>k331 p11 hu
   let p13:=fun hu=>k158 hu p9
   let p14:=fun hu=>k196 a1 hu
   let p15:=fun hu=>k450 hu a4
   let p16:=nn (fun hu=>k73 p14 hu p15)
   let p17:=nn (fun hu=>k455 hu p12 p13 a0 p16 a3)
   let p18:=fun hu=>k209 p17 hu
   let p19:=fun hu=>k131 hu p17
   let p20:=fun hu=>k457 hu p18 p19 a0 p16 a4
   let p21:=fun hu=>k95 p17 hu
   let p22:=nn (fun hu=>k59 p20 hu p21)
   let p23:=fun hu=>k120 hu p22
   let p24:=fun hu=>k179 hu p22
   let p25:=fun hu=>k292 p17 hu
   let p26:=fun hu=>k35 hu p17
   let p27:=fun hu=>k319 hu p16
   let p28:=fun hu=>k458 hu p24 p25 p18 p26 p9 a0 p27 a2 a4
   let p29:=nn (fun hu=>k456 p28 hu p19 a0)
   let p30:=fun hu=>k311 hu p29
   let p31:=nn (fun hu=>k3 p30 p27 hu)
   let p32:=fun hu=>k189 p31 hu
   let p33:=nn (fun hu=>k23 hu p23 p32)
   let p34:=fun hu=>k263 hu p33
   let p35:=nn (fun hu=>k22 p34 hu p12)
   let p36:=nn (fun hu=>k433 p35 hu p6)
   let p37:=fun hu=>k164 p33 hu
   let p38:=fun hu=>k325 hu p36
   let p39:=nn (fun hu=>k51 p37 hu p38)
   let p40:=fun hu=>k108 hu p39
   let p41:=nn (fun hu=>k452 p33 p36 hu p16)
   let p42:=fun hu=>k235 hu p41
   let p43:=fun hu=>k84 hu p41
   let p44:=nn (fun hu=>k11 p28 hu p19)
   let p45:=fun hu=>k114 hu p44
   let p46:=nn (fun hu=>k9 p43 p45 hu)
   let p47:=fun hu=>k127 p46 hu
   k402 p36 p40 p42 p47
  have k460:c 24 = 2 → c 7 ≠ 0 → c 0 ≠ 2 → c 26 ≠ 2 → c 50 ≠ 1 → c 1 ≠ 1 → c 44 ≠ 1 → c 12 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k72 a8 hu p0)
   let p2:=nn (fun hu=>k439 p1 a4 hu a7)
   let p3:=fun hu=>k286 p2 hu
   let p4:=fun hu=>k95 a0 hu
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k12 a1 p6 hu)
   let p8:=fun hu=>k313 hu p7
   let p9:=nn (fun hu=>k3 hu a5 p8)
   let p10:=fun hu=>k187 p9 hu
   let p11:=nn (fun hu=>k381 p5 p10 hu a3)
   let p12:=fun hu=>k117 p11 hu
   let p13:=fun hu=>k330 hu p11
   let p14:=nn (fun hu=>k2 hu p13 a2)
   let p15:=fun hu=>k345 p14 hu
   let p16:=fun hu=>k362 hu
   let p17:=nn (fun hu=>k66 p15 p16 hu)
   let p18:=fun hu=>k150 hu p17
   let p19:=nn (fun hu=>k64 hu p12 p18)
   let p20:=fun hu=>k323 hu p19
   let p21:=fun hu=>k389 hu p6 p3 p20 p8
   let p22:=nn (fun hu=>k443 hu p20 p21 p10 p8)
   let p23:=fun hu=>k239 hu p22
   let p24:=fun hu=>k209 a0 hu
   let p25:=fun hu=>k426 hu p12 p23 p21 p10 a4 p5 p24 p0 a7
   let p26:=fun hu=>k254 p9 hu
   let p27:=nn (fun hu=>k37 p26 p21 hu)
   let p28:=fun hu=>k100 p27 hu
   k63 p25 a6 p28
  have k461:c 25 ≠ 1 → c 34 ≠ 2 → c 1 = 0 → c 24 ≠ 2 → c 6 ≠ 2 → c 7 ≠ 0 → c 0 ≠ 2 → c 26 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k254 a2 hu
   let p1:=nn (fun hu=>k37 p0 a0 hu)
   let p2:=fun hu=>k100 p1 hu
   let p3:=nn (fun hu=>k63 hu a8 p2)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k49 p4 hu a1)
   let p6:=fun hu=>k85 hu p5
   let p7:=fun hu=>k208 hu p5
   let p8:=nn (fun hu=>k34 hu p7 a3)
   let p9:=fun hu=>k93 p8 hu
   let p10:=fun hu=>k129 hu p8
   let p11:=nn (fun hu=>k11 p10 hu a4)
   let p12:=fun hu=>k133 p11 hu
   let p13:=nn (fun hu=>k12 a5 p12 hu)
   let p14:=fun hu=>k180 p13 hu
   let p15:=nn (fun hu=>k59 p9 hu p14)
   let p16:=fun hu=>k187 a2 hu
   let p17:=nn (fun hu=>k381 p15 p16 hu a7)
   let p18:=fun hu=>k117 p17 hu
   let p19:=fun hu=>k330 hu p17
   let p20:=nn (fun hu=>k2 hu p19 a6)
   let p21:=fun hu=>k345 p20 hu
   let p22:=fun hu=>k362 hu
   let p23:=nn (fun hu=>k66 p21 p22 hu)
   let p24:=fun hu=>k150 hu p23
   let p25:=nn (fun hu=>k64 hu p18 p24)
   let p26:=fun hu=>k323 hu p25
   let p27:=nn (fun hu=>k412 p6 hu a0 p26 p8 a3 p2)
   let p28:=fun hu=>k217 hu p25
   let p29:=fun hu=>k357 hu
   let p30:=nn (fun hu=>k58 p28 p29 hu)
   k261 p27 p30
  have k462:c 41 = 1 → c 7 ≠ 1 → c 25 = 1 → c 15 ≠ 0 → c 1 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k159 hu a5
   let p1:=nn (fun hu=>k381 a0 a3 hu p0)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k201 hu a5
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k345 p4 hu
   let p6:=fun hu=>k362 hu
   let p7:=fun hu=>k60 hu a0
   let p8:=nn (fun hu=>k389 a2 a1 p7 hu a4)
   let p9:=fun hu=>k323 p8 hu
   let p10:=fun hu=>k117 p1 hu
   let p11:=nn (fun hu=>k64 p9 p10 hu)
   let p12:=fun hu=>k150 p11 hu
   k66 p5 p6 p12
  have k463:c 41 = 0 → c 34 ≠ 2 → c 24 ≠ 2 → c 50 ≠ 1 → c 44 ≠ 1 → c 12 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a2)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k49 hu p2 a1)
   let p4:=fun hu=>k286 hu a0
   let p5:=fun hu=>k439 hu a3 p4 a5
   let p6:=nn (fun hu=>k72 a6 p5 hu)
   let p7:=fun hu=>k192 hu p6
   let p8:=nn (fun hu=>k63 hu a4 p7)
   k151 p3 p8
  have k464:c 24 = 1 → c 34 ≠ 2 → c 44 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a1)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k291 a0 hu
   let p4:=nn (fun hu=>k72 a3 p3 hu)
   let p5:=fun hu=>k192 hu p4
   k63 p2 a2 p5
  have k465:c 34 ≠ 2 → c 1 = 0 → c 1 ≠ 2 → c 24 ≠ 2 → c 6 ≠ 2 → c 7 ≠ 0 → c 50 = 2 → c 50 ≠ 1 → c 44 ≠ 1 → c 12 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k464 hu a0 a8 a10
   let p1:=nn (fun hu=>k34 hu p0 a3)
   let p2:=fun hu=>k129 hu p1
   let p3:=nn (fun hu=>k11 p2 hu a4)
   let p4:=fun hu=>k133 p3 hu
   let p5:=nn (fun hu=>k12 a5 p4 hu)
   let p6:=fun hu=>k463 hu a0 a3 a7 a8 a9 a10
   let p7:=fun hu=>k201 hu a6
   let p8:=fun hu=>k159 hu a6
   let p9:=nn (fun hu=>k461 hu a0 a1 a3 a4 a5 p7 p8 a8)
   let p10:=fun hu=>k187 a1 hu
   let p11:=fun hu=>k462 hu p4 p9 p10 a2 a6
   let p12:=nn (fun hu=>k59 p6 p11 hu)
   k180 p5 p12
  have k466:c 24 = 0 → c 44 ≠ 2 → c 5 ≠ 2 → c 15 ≠ 0 → c 1 ≠ 2 → c 24 ≠ 2 → c 6 ≠ 2 → c 7 ≠ 0 → c 50 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=fun hu=>k129 hu a0
   let p2:=nn (fun hu=>k11 p1 hu a6)
   let p3:=fun hu=>k133 p2 hu
   let p4:=nn (fun hu=>k12 a7 p3 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=nn (fun hu=>k59 p0 hu p5)
   let p7:=fun hu=>k159 hu a8
   let p8:=nn (fun hu=>k381 p6 a3 hu p7)
   let p9:=fun hu=>k330 hu p8
   let p10:=fun hu=>k201 hu a8
   let p11:=nn (fun hu=>k2 hu p9 p10)
   let p12:=fun hu=>k345 p11 hu
   let p13:=fun hu=>k362 hu
   let p14:=fun hu=>k114 hu p2
   let p15:=nn (fun hu=>k9 hu p14 a2)
   let p16:=fun hu=>k90 p15 hu
   let p17:=fun hu=>k462 p6 p3 hu a3 a4 a8
   let p18:=fun hu=>k416 hu p16 p17 a2 a5 p1 a1 a9
   let p19:=fun hu=>k117 p8 hu
   let p20:=nn (fun hu=>k64 p18 p19 hu)
   let p21:=fun hu=>k150 p20 hu
   k66 p12 p13 p21
  have k467:c 1 ≠ 2 → c 12 = 0 → c 12 ≠ 2 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k196 a1 hu
   let p1:=fun hu=>k450 hu a4
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k319 hu p2
   let p4:=nn (fun hu=>k3 hu p3 a0)
   let p5:=fun hu=>k136 hu p2
   let p6:=fun hu=>k232 hu a1
   let p7:=fun hu=>k459 hu a1 a2 a3 a4
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k106 p8 hu
   let p10:=nn (fun hu=>k17 hu p5 p9)
   let p11:=fun hu=>k167 hu p10
   let p12:=fun hu=>k143 a1 hu
   let p13:=fun hu=>k407 hu p7 a2
   let p14:=nn (fun hu=>k69 p12 p13 hu)
   let p15:=fun hu=>k201 hu p14
   let p16:=fun hu=>k159 hu p14
   let p17:=fun hu=>k230 hu p2
   let p18:=fun hu=>k460 hu p11 p15 p16 p13 p3 p17 a2 a3
   let p19:=fun hu=>k378 hu p11 p7 p9
   let p20:=nn (fun hu=>k465 hu p4 a0 p18 p19 p11 p14 p13 p17 a2 a3)
   let p21:=fun hu=>k153 p20 hu
   let p22:=fun hu=>k86 hu p20
   let p23:=fun hu=>k187 p4 hu
   let p24:=fun hu=>k466 hu p21 p22 p23 a0 p18 p19 p11 p14 a4
   let p25:=nn (fun hu=>k34 p24 hu p18)
   let p26:=fun hu=>k130 hu p25
   let p27:=nn (fun hu=>k11 hu p26 p19)
   let p28:=fun hu=>k379 hu p7 p9
   let p29:=nn (fun hu=>k397 p27 hu p22 p28 a4)
   let p30:=fun hu=>k237 hu p20
   let p31:=nn (fun hu=>k377 p29 p30 hu)
   let p32:=fun hu=>k238 p31 hu
   let p33:=fun hu=>k223 hu p29
   let p34:=nn (fun hu=>k45 p33 hu p30)
   let p35:=fun hu=>k340 hu p34
   let p36:=nn (fun hu=>k443 hu p32 p35 p23 a0)
   let p37:=fun hu=>k324 p36 hu
   let p38:=fun hu=>k56 p29 hu
   let p39:=fun hu=>k402 hu p35 p33 p38
   let p40:=nn (fun hu=>k64 hu p37 p39)
   let p41:=fun hu=>k116 hu p40
   let p42:=fun hu=>k165 hu p36
   let p43:=nn (fun hu=>k23 p23 p42 hu)
   let p44:=fun hu=>k265 hu p43
   let p45:=nn (fun hu=>k22 p41 hu p44)
   let p46:=fun hu=>k94 p25 hu
   let p47:=fun hu=>k410 hu p42 p11 a0
   let p48:=nn (fun hu=>k59 hu p46 p47)
   let p49:=fun hu=>k286 hu p48
   let p50:=nn (fun hu=>k39 p49 hu p16)
   k155 p45 p50
  have k468:c 12 = 0 → c 12 ≠ 2 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=fun hu=>k450 hu a3
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k136 hu p2
   let p5:=fun hu=>k232 hu a0
   let p6:=fun hu=>k459 hu a0 a1 a2 a3
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k106 p7 hu
   let p9:=nn (fun hu=>k17 hu p4 p8)
   let p10:=fun hu=>k167 hu p9
   let p11:=nn (fun hu=>k467 hu a0 a1 a2 a3)
   let p12:=fun hu=>k313 p11 hu
   let p13:=nn (fun hu=>k12 p10 hu p12)
   let p14:=fun hu=>k133 hu p13
   let p15:=fun hu=>k378 hu p10 p6 p8
   let p16:=nn (fun hu=>k11 hu p14 p15)
   let p17:=fun hu=>k129 p16 hu
   let p18:=fun hu=>k143 a0 hu
   let p19:=fun hu=>k407 hu p6 a1
   let p20:=nn (fun hu=>k69 p18 p19 hu)
   let p21:=fun hu=>k201 hu p20
   let p22:=fun hu=>k159 hu p20
   let p23:=fun hu=>k5 hu p11
   let p24:=fun hu=>k460 hu p10 p21 p22 p19 p23 p3 a1 a2
   let p25:=nn (fun hu=>k34 p17 hu p24)
   let p26:=nn (fun hu=>k464 p25 hu p3 a2)
   let p27:=fun hu=>k153 p26 hu
   let p28:=nn (fun hu=>k63 hu p3 p27)
   let p29:=fun hu=>k98 hu p28
   let p30:=fun hu=>k256 p11 hu
   let p31:=nn (fun hu=>k37 p29 hu p30)
   let p32:=fun hu=>k86 hu p26
   let p33:=fun hu=>k379 hu p6 p8
   let p34:=nn (fun hu=>k397 p16 hu p32 p33 a3)
   let p35:=fun hu=>k223 hu p34
   let p36:=fun hu=>k237 hu p26
   let p37:=nn (fun hu=>k45 p35 hu p36)
   k340 p31 p37
  have k469:c 28 = 2 → c 0 ≠ 2 → c 35 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k261 a0 hu
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k217 p3 hu
   let p5:=fun hu=>k240 a0 hu
   let p6:=nn (fun hu=>k51 a2 hu p5)
   let p7:=fun hu=>k324 p6 hu
   let p8:=nn (fun hu=>k64 p4 p7 hu)
   let p9:=fun hu=>k150 p8 hu
   let p10:=nn (fun hu=>k66 hu p0 p9)
   let p11:=fun hu=>k345 hu p10
   let p12:=fun hu=>k165 hu p6
   let p13:=nn (fun hu=>k23 hu p12 a3)
   let p14:=fun hu=>k263 hu p13
   let p15:=fun hu=>k118 hu p8
   let p16:=nn (fun hu=>k22 p14 hu p15)
   let p17:=fun hu=>k330 hu p16
   k2 p11 p17 a1
  have k470:c 20 = 0 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k296 a0 hu
   let p2:=nn (fun hu=>k46 p1 hu a1)
   let p3:=fun hu=>k160 hu p2
   let p4:=fun hu=>k77 hu a0
   let p5:=fun hu=>k359 hu
   let p6:=nn (fun hu=>k26 p4 p5 hu)
   let p7:=fun hu=>k249 p6 hu
   k31 p0 p3 p7
  have k471:c 1 = 2 → c 7 ≠ 0 → c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k37 hu a4 p0)
   let p2:=fun hu=>k107 p1 hu
   let p3:=fun hu=>k339 p1 hu
   let p4:=fun hu=>k313 a0 hu
   let p5:=nn (fun hu=>k12 a1 hu p4)
   let p6:=fun hu=>k168 p5 hu
   let p7:=nn (fun hu=>k17 a5 p6 hu)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k470 hu p8
   let p10:=nn (fun hu=>k394 a2 a3 a8 p3 p9 hu)
   let p11:=fun hu=>k240 p10 hu
   let p12:=nn (fun hu=>k51 p2 hu p11)
   let p13:=fun hu=>k165 hu p12
   let p14:=fun hu=>k189 a0 hu
   let p15:=nn (fun hu=>k23 hu p13 p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=nn (fun hu=>k469 p10 hu p2 p14)
   let p18:=fun hu=>k201 p17 hu
   let p19:=nn (fun hu=>k69 hu a7 p18)
   let p20:=fun hu=>k157 hu p19
   let p21:=nn (fun hu=>k39 p20 hu a6)
   let p22:=fun hu=>k155 hu p21
   let p23:=fun hu=>k331 p17 hu
   k22 p16 p22 p23
  have k472:c 7 ≠ 0 → c 41 ≠ 1 → c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 0 → c 52 = 2 → c 10 ≠ 1 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k344 hu a7
   let p1:=fun hu=>k471 hu a0 a2 a3 a4 a6 p0 a9 a10
   let p2:=nn (fun hu=>k3 a5 hu p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k410 hu p3 a0 p1
   let p5:=nn (fun hu=>k59 hu a1 p4)
   let p6:=fun hu=>k286 hu p5
   let p7:=nn (fun hu=>k39 p6 hu p0)
   let p8:=fun hu=>k155 hu p7
   let p9:=fun hu=>k119 hu p5
   let p10:=nn (fun hu=>k23 p9 p3 hu)
   let p11:=fun hu=>k265 hu p10
   let p12:=nn (fun hu=>k22 hu p8 p11)
   let p13:=fun hu=>k116 p12 hu
   let p14:=fun hu=>k312 p2 hu
   let p15:=nn (fun hu=>k12 a0 p14 hu)
   let p16:=fun hu=>k169 p15 hu
   let p17:=fun hu=>k382 hu a2 p4 a4 p8 a8 a10 a7 p16
   let p18:=nn (fun hu=>k443 hu p17 a4 p9 p1)
   let p19:=fun hu=>k324 p18 hu
   let p20:=fun hu=>k292 hu a7
   let p21:=nn (fun hu=>k380 p5 hu a8 p20 p16)
   let p22:=fun hu=>k379 hu a8 p16
   let p23:=nn (fun hu=>k397 p21 hu a2 p22 a10)
   let p24:=fun hu=>k223 hu p23
   let p25:=fun hu=>k56 p23 hu
   let p26:=fun hu=>k402 hu a4 p24 p25
   k64 p13 p19 p26
  have k473:c 15 = 0 → c 28 = 2 → c 15 ≠ 2 → c 26 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k469 a1 hu p0 a2)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k69 hu a4 p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k263 hu a0
   let p6:=fun hu=>k331 p1 hu
   let p7:=nn (fun hu=>k22 p5 hu p6)
   let p8:=fun hu=>k155 p7 hu
   k39 p4 p8 a3
  have k474:c 28 = 2 → c 15 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k473 hu a0 a1 a4 a5
   let p1:=nn (fun hu=>k23 p0 hu a1)
   let p2:=fun hu=>k165 p1 hu
   let p3:=fun hu=>k240 a0 hu
   let p4:=nn (fun hu=>k51 hu p2 p3)
   let p5:=fun hu=>k107 hu p4
   let p6:=fun hu=>k188 hu p1
   let p7:=nn (fun hu=>k3 a3 p6 hu)
   let p8:=fun hu=>k256 p7 hu
   k37 p5 a2 p8
  have k475:c 24 = 1 → c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 0 → c 52 = 2 → c 10 ≠ 1 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=nn (fun hu=>k472 hu p0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k132 hu p1
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k11 p2 p3 hu)
   let p5:=fun hu=>k274 p4 hu
   let p6:=fun hu=>k470 hu p5
   let p7:=fun hu=>k178 p1 hu
   let p8:=nn (fun hu=>k59 p7 p0 hu)
   let p9:=fun hu=>k121 hu p8
   let p10:=fun hu=>k344 hu a6
   let p11:=fun hu=>k474 hu p9 a3 a4 p10 a8
   let p12:=nn (fun hu=>k394 a1 a2 a9 hu p6 p11)
   let p13:=fun hu=>k339 hu p12
   let p14:=nn (fun hu=>k37 p13 a3 hu)
   let p15:=fun hu=>k36 a0 hu
   let p16:=nn (fun hu=>k392 p14 p6 p2 p11 hu a9 p15)
   let p17:=fun hu=>k164 hu p16
   let p18:=fun hu=>k256 hu p14
   let p19:=nn (fun hu=>k3 a4 hu p18)
   let p20:=fun hu=>k188 p19 hu
   k23 p17 p20 p9
  have k476:c 20 = 0 → c 38 ≠ 0 → c 5 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a0
   let p1:=fun hu=>k30 a0 hu
   let p2:=fun hu=>k373 hu p1 a1 a3
   k9 p0 p2 a2
  have k477:c 15 ≠ 0 → c 45 ≠ 0 → c 15 ≠ 1 → c 41 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k23 a0 a2 hu)
   let p1:=fun hu=>k121 p0 hu
   let p2:=nn (fun hu=>k59 a3 hu p1)
   let p3:=nn (fun hu=>k381 p2 a0 hu a4)
   let p4:=fun hu=>k330 hu p3
   let p5:=fun hu=>k287 hu p2
   let p6:=nn (fun hu=>k39 hu p5 a4)
   let p7:=fun hu=>k157 p6 hu
   let p8:=nn (fun hu=>k69 p7 a5 hu)
   let p9:=fun hu=>k201 hu p8
   let p10:=nn (fun hu=>k2 hu p4 p9)
   let p11:=fun hu=>k362 hu
   let p12:=fun hu=>k117 p3 hu
   let p13:=nn (fun hu=>k64 a1 p12 hu)
   let p14:=fun hu=>k150 p13 hu
   let p15:=nn (fun hu=>k66 hu p11 p14)
   k345 p10 p15
  have k478:c 31 = 0 → c 6 ≠ 0 → c 41 ≠ 0 → c 5 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=fun hu=>k476 hu p0 a3 a10
   let p2:=fun hu=>k416 hu p1 a4 a3 a7 a1 a8 a10
   let p3:=fun hu=>k339 hu a0
   let p4:=nn (fun hu=>k37 p3 a4 hu)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k3 a5 hu p5)
   let p7:=fun hu=>k188 p6 hu
   let p8:=nn (fun hu=>k477 hu p2 p7 a2 a6 a9)
   let p9:=fun hu=>k164 p8 hu
   let p10:=nn (fun hu=>k392 p4 p1 a1 hu p9 a10 a7)
   let p11:=fun hu=>k24 p8 hu
   k473 p8 p10 p11 a6 a9
  have k479:c 20 ≠ 0 → c 6 ≠ 0 → c 41 ≠ 0 → c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k478 hu a1 a2 a3 a5 a6 a7 a8 a9 a10 a11
   let p1:=nn (fun hu=>k394 a3 a4 a11 p0 a0 hu)
   let p2:=nn (fun hu=>k474 p1 hu a5 a6 a7 a10)
   let p3:=fun hu=>k24 hu p2
   let p4:=fun hu=>k416 hu a0 a5 a3 a8 a1 a9 a11
   let p5:=fun hu=>k25 hu p2
   k477 p3 p4 p5 a2 a7 a10
  have k480:c 6 ≠ 0 → c 41 ≠ 0 → c 4 ≠ 1 → c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k479 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a2)
   let p1:=fun hu=>k90 hu p0
   let p2:=nn (fun hu=>k9 p1 hu a3)
   let p3:=fun hu=>k114 p2 hu
   let p4:=nn (fun hu=>k470 p0 hu)
   let p5:=fun hu=>k274 hu p4
   k11 a0 p3 p5
  have k481:c 5 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 0 → c 52 = 2 → c 10 ≠ 1 → c 50 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k475 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
   let p1:=fun hu=>k292 hu a5
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k129 hu p2
   let p4:=fun hu=>k93 p2 hu
   let p5:=fun hu=>k344 hu a5
   let p6:=fun hu=>k192 hu a5
   k480 p3 p4 a8 a0 a1 a2 a3 p5 p1 p6 a7
  have k482:c 32 ≠ 2 → c 32 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k470 hu a0
   let p1:=nn (fun hu=>k46 a1 hu a0)
   let p2:=fun hu=>k297 hu p1
   k29 p0 p2 a2
  have k483:c 12 = 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k450 hu a2
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k88 a0 hu
   let p5:=nn (fun hu=>k72 a1 p4 hu)
   let p6:=fun hu=>k192 hu p5
   let p7:=nn (fun hu=>k63 p3 hu p6)
   let p8:=fun hu=>k152 hu p7
   let p9:=fun hu=>k99 hu p7
   let p10:=fun hu=>k318 hu p2
   let p11:=fun hu=>k135 hu p2
   let p12:=fun hu=>k233 hu a0
   let p13:=fun hu=>k144 a0 hu
   let p14:=nn (fun hu=>k481 hu p8 p9 p10 p11 p5 p12 p13 a2)
   let p15:=fun hu=>k292 hu p5
   let p16:=nn (fun hu=>k370 p14 hu p8 p15)
   let p17:=fun hu=>k132 p16 hu
   let p18:=fun hu=>k272 p16 hu
   let p19:=fun hu=>k92 p14 hu
   let p20:=nn (fun hu=>k482 hu p18 p19)
   let p21:=fun hu=>k148 hu p20
   let p22:=nn (fun hu=>k17 p11 hu p21)
   let p23:=fun hu=>k168 hu p22
   let p24:=nn (fun hu=>k12 p17 p23 hu)
   let p25:=fun hu=>k180 p24 hu
   let p26:=fun hu=>k313 hu p24
   let p27:=nn (fun hu=>k376 p14 p25 p8 p9 hu p15 p26)
   let p28:=fun hu=>k324 p27 hu
   let p29:=fun hu=>k86 p14 hu
   let p30:=nn (fun hu=>k49 hu p8 p29)
   let p31:=fun hu=>k235 hu p30
   let p32:=fun hu=>k127 p14 hu
   let p33:=fun hu=>k402 hu p9 p31 p32
   let p34:=nn (fun hu=>k64 hu p28 p33)
   let p35:=fun hu=>k116 hu p34
   let p36:=fun hu=>k129 p16 hu
   let p37:=nn (fun hu=>k34 p36 hu p15)
   let p38:=fun hu=>k94 p37 hu
   let p39:=nn (fun hu=>k59 hu p38 p25)
   let p40:=fun hu=>k286 hu p39
   let p41:=fun hu=>k344 hu p5
   let p42:=nn (fun hu=>k39 p40 hu p41)
   let p43:=fun hu=>k155 hu p42
   let p44:=fun hu=>k119 hu p39
   let p45:=fun hu=>k165 hu p27
   let p46:=nn (fun hu=>k23 p44 p45 hu)
   let p47:=fun hu=>k265 hu p46
   k22 p35 p43 p47
  have k484:c 12 ≠ 2 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k468 hu a0 a1 a2
   let p1:=fun hu=>k483 hu a1 a2
   k19 p0 p1 a0
  have k485:c 14 = 0 → c 45 ≠ 2 → c 25 = 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k375 a2 p0 hu a3)
   let p2:=fun hu=>k116 a0 hu
   let p3:=nn (fun hu=>k64 p2 hu a1)
   k324 p1 p3
  have k486:c 14 = 2 → c 26 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k39 hu a1 p0)
   let p2:=fun hu=>k157 p1 hu
   let p3:=nn (fun hu=>k69 p2 hu a2)
   let p4:=fun hu=>k200 hu p3
   let p5:=fun hu=>k331 hu a0
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k112 p6 hu
   let p8:=fun hu=>k354 hu
   let p9:=fun hu=>k358 hu
   let p10:=fun hu=>k123 hu p3
   let p11:=nn (fun hu=>k33 p9 p10 hu)
   let p12:=fun hu=>k128 hu p11
   k27 p7 p8 p12
  have k487:c 0 = 0 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k199 a0 hu
   let p2:=nn (fun hu=>k69 p1 hu a1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k112 a0 hu
   let p5:=fun hu=>k354 hu
   let p6:=nn (fun hu=>k27 p4 p5 hu)
   let p7:=fun hu=>k128 p6 hu
   k33 p0 p3 p7
  have k488:c 6 = 0 → c 5 = 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 44 ≠ 1 → c 10 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=fun hu=>k92 a1 hu
   let p2:=nn (fun hu=>k482 hu p0 p1)
   let p3:=fun hu=>k47 hu p2
   let p4:=fun hu=>k148 hu p2
   let p5:=fun hu=>k406 hu p3 p4
   let p6:=nn (fun hu=>k16 hu p5 a5)
   let p7:=fun hu=>k104 p6 hu
   let p8:=nn (fun hu=>k17 p7 hu p4)
   let p9:=fun hu=>k136 p8 hu
   let p10:=nn (fun hu=>k73 hu p9 a6)
   let p11:=fun hu=>k318 hu p10
   let p12:=fun hu=>k132 a0 hu
   let p13:=fun hu=>k168 hu p8
   let p14:=nn (fun hu=>k12 p12 p13 hu)
   let p15:=fun hu=>k313 hu p14
   let p16:=nn (fun hu=>k3 p11 hu p15)
   let p17:=fun hu=>k255 p16 hu
   let p18:=fun hu=>k229 hu p10
   let p19:=nn (fun hu=>k63 p18 a4 hu)
   let p20:=fun hu=>k100 hu p19
   let p21:=nn (fun hu=>k37 hu p17 p20)
   let p22:=fun hu=>k339 p21 hu
   let p23:=fun hu=>k127 a1 hu
   let p24:=fun hu=>k402 hu p17 p22 p23
   let p25:=fun hu=>k485 hu p24 p21 p15
   let p26:=fun hu=>k433 hu p24 a2
   k22 p25 p26 a3
  have k489:c 1 ≠ 2 → c 31 ≠ 0 → c 25 ≠ 1 → c 45 ≠ 2 → c 14 = 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k485 a4 a3 hu a0
   let p1:=nn (fun hu=>k37 p0 a2 hu)
   let p2:=fun hu=>k341 p1 hu
   let p3:=fun hu=>k116 a4 hu
   let p4:=nn (fun hu=>k64 p3 hu a3)
   let p5:=fun hu=>k324 hu p4
   let p6:=fun hu=>k263 a4 hu
   let p7:=nn (fun hu=>k443 p5 hu a2 p6 a0)
   let p8:=fun hu=>k238 hu p7
   let p9:=fun hu=>k377 hu p2 p8
   let p10:=nn (fun hu=>k45 a1 hu p2)
   let p11:=fun hu=>k224 p10 hu
   k55 p9 p11 a5
  have k490:c 1 = 2 → c 41 ≠ 2 → c 15 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=nn (fun hu=>k12 hu a3 p0)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k189 a0 hu
   let p4:=nn (fun hu=>k23 a2 hu p3)
   let p5:=fun hu=>k120 p4 hu
   k59 p2 p5 a1
  have k491:c 53 = 1 → c 1 ≠ 2 → c 6 ≠ 0 → c 6 ≠ 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 hu a0
   let p1:=nn (fun hu=>k3 hu p0 a1)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k456 a2 p2 a3 hu
   let p4:=nn (fun hu=>k16 hu p3 a4)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k136 hu a0
   let p7:=nn (fun hu=>k11 a2 hu a3)
   let p8:=fun hu=>k133 p7 hu
   let p9:=nn (fun hu=>k12 p2 p8 hu)
   let p10:=fun hu=>k169 p9 hu
   k17 p5 p6 p10
  have k492:c 14 = 0 → c 6 ≠ 0 → c 38 ≠ 2 → c 6 ≠ 2 → c 26 ≠ 1 → c 44 ≠ 1 → c 10 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k39 p0 a4 hu)
   let p2:=fun hu=>k288 p1 hu
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k11 a1 hu a3)
   let p5:=fun hu=>k133 p4 hu
   let p6:=fun hu=>k490 hu p2 p3 p5
   let p7:=fun hu=>k491 hu p6 a1 a3 a6
   let p8:=nn (fun hu=>k73 hu p7 a7)
   let p9:=fun hu=>k318 hu p8
   let p10:=nn (fun hu=>k3 p9 hu p6)
   let p11:=fun hu=>k255 p10 hu
   let p12:=fun hu=>k229 hu p8
   let p13:=nn (fun hu=>k63 p12 a5 hu)
   let p14:=fun hu=>k100 hu p13
   let p15:=nn (fun hu=>k37 hu p11 p14)
   let p16:=fun hu=>k339 p15 hu
   let p17:=fun hu=>k402 hu p11 p16 a2
   k485 a0 p17 p15 p6
  have k493:c 1 ≠ 2 → c 45 = 2 → c 6 ≠ 0 → c 38 ≠ 2 → c 6 ≠ 2 → c 44 ≠ 1 → c 10 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k491 hu a0 a2 a4 a6
   let p1:=nn (fun hu=>k73 hu p0 a7)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k3 p2 hu a0)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k229 hu p1
   let p6:=nn (fun hu=>k63 p5 a5 hu)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k37 hu p4 p7)
   let p9:=nn (fun hu=>k402 a1 p4 hu a3)
   k339 p8 p9
  have k494:c 5 = 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 26 ≠ 1 → c 44 ≠ 1 → c 10 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k488 hu a0 a1 a2 a4 a5 a6
   let p1:=fun hu=>k127 a0 hu
   let p2:=fun hu=>k115 a0 hu
   let p3:=fun hu=>k492 hu p0 p1 p2 a3 a4 a5 a6
   let p4:=nn (fun hu=>k22 p3 hu a2)
   let p5:=fun hu=>k264 p4 hu
   let p6:=nn (fun hu=>k433 p4 hu a1)
   let p7:=nn (fun hu=>k493 hu p6 p0 p1 p2 a4 a5 a6)
   let p8:=fun hu=>k189 p7 hu
   let p9:=nn (fun hu=>k23 hu p5 p8)
   let p10:=fun hu=>k164 p9 hu
   let p11:=fun hu=>k325 hu p6
   let p12:=nn (fun hu=>k51 p10 hu p11)
   let p13:=fun hu=>k108 hu p12
   let p14:=fun hu=>k256 p7 hu
   let p15:=nn (fun hu=>k37 hu p13 p14)
   let p16:=nn (fun hu=>k402 p6 p13 hu p1)
   k339 p15 p16
  have k495:c 25 ≠ 1 → c 45 = 2 → c 34 ≠ 0 → c 25 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k37 hu a0 a3)
   let p1:=fun hu=>k339 p0 hu
   let p2:=fun hu=>k401 hu a1 a0
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k236 p3 hu
   let p5:=fun hu=>k98 p0 hu
   let p6:=nn (fun hu=>k63 p5 a4 hu)
   let p7:=fun hu=>k153 hu p6
   k49 a2 p4 p7
  have k496:c 15 ≠ 0 → c 7 ≠ 1 → c 1 = 2 → c 14 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 a2 hu
   let p1:=nn (fun hu=>k23 a0 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=nn (fun hu=>k22 hu p2 a3)
   let p4:=nn (fun hu=>k490 a2 hu a0 a1)
   let p5:=fun hu=>k288 hu p4
   let p6:=nn (fun hu=>k39 hu a4 p5)
   k154 p3 p6
  have k497:c 6 = 1 → c 1 = 2 → c 5 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 26 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k496 hu p0 a1 a4 a5)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k263 hu p1
   let p4:=nn (fun hu=>k22 p3 hu a4)
   let p5:=nn (fun hu=>k433 p4 hu a3)
   let p6:=fun hu=>k114 hu a0
   let p7:=nn (fun hu=>k9 hu p6 a2)
   let p8:=fun hu=>k84 p7 hu
   let p9:=fun hu=>k256 a1 hu
   let p10:=nn (fun hu=>k495 hu p5 p8 p9 a6)
   let p11:=fun hu=>k108 p10 hu
   let p12:=fun hu=>k325 hu p5
   k51 p2 p11 p12
  have k498:c 14 = 1 → c 34 ≠ 0 → c 1 = 2 → c 0 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=fun hu=>k189 a2 hu
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k164 p2 hu
   let p4:=nn (fun hu=>k433 a0 hu a3)
   let p5:=fun hu=>k256 a2 hu
   let p6:=nn (fun hu=>k495 hu p4 a1 p5 a4)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k325 hu p4
   k51 p3 p7 p8
  have k499:c 24 = 0 → c 1 = 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 26 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=fun hu=>k207 a0 hu
   let p2:=fun hu=>k498 hu p1 a1 a2 a5
   let p3:=nn (fun hu=>k22 hu p2 a3)
   let p4:=fun hu=>k263 p3 hu
   let p5:=fun hu=>k189 a1 hu
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k120 p6 hu
   let p8:=fun hu=>k154 p3 hu
   let p9:=nn (fun hu=>k39 p8 a4 hu)
   let p10:=fun hu=>k288 p9 hu
   k59 p0 p7 p10
  have k500:c 32 = 2 → c 11 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k47 hu a0
   let p1:=fun hu=>k148 hu a0
   let p2:=fun hu=>k406 hu p0 p1
   let p3:=nn (fun hu=>k16 hu p2 a2)
   let p4:=nn (fun hu=>k17 hu a1 p1)
   k104 p3 p4
  have k501:c 1 = 2 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k484 hu a1 a2)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k487 hu p1
   let p3:=fun hu=>k89 p0 hu
   let p4:=nn (fun hu=>k72 a1 hu p3)
   let p5:=fun hu=>k343 hu p4
   let p6:=fun hu=>k486 hu p5 p1
   let p7:=fun hu=>k191 hu p4
   let p8:=fun hu=>k234 hu p0
   let p9:=fun hu=>k320 a0 hu
   let p10:=fun hu=>k494 hu p2 p6 p5 p7 p8 p9
   let p11:=fun hu=>k497 hu a0 p10 p2 p6 p5 p7
   let p12:=fun hu=>k499 hu a0 p2 p6 p5 p7
   let p13:=fun hu=>k291 hu p4
   let p14:=nn (fun hu=>k34 p12 p13 hu)
   let p15:=fun hu=>k131 hu p14
   let p16:=nn (fun hu=>k11 hu p11 p15)
   let p17:=fun hu=>k132 p16 hu
   let p18:=fun hu=>k313 a0 hu
   let p19:=nn (fun hu=>k12 p17 hu p18)
   let p20:=fun hu=>k179 p19 hu
   let p21:=fun hu=>k95 p14 hu
   let p22:=nn (fun hu=>k59 hu p20 p21)
   let p23:=fun hu=>k119 hu p22
   let p24:=fun hu=>k189 a0 hu
   let p25:=nn (fun hu=>k23 p23 hu p24)
   let p26:=fun hu=>k165 p25 hu
   let p27:=fun hu=>k113 hu p16
   let p28:=nn (fun hu=>k9 p27 hu p10)
   let p29:=fun hu=>k85 p28 hu
   let p30:=fun hu=>k209 p14 hu
   let p31:=nn (fun hu=>k49 hu p29 p30)
   let p32:=fun hu=>k235 hu p31
   let p33:=fun hu=>k168 p19 hu
   let p34:=fun hu=>k500 hu p33 p8
   let p35:=fun hu=>k470 hu p34
   let p36:=nn (fun hu=>k394 p10 p29 a2 p32 p35 hu)
   let p37:=fun hu=>k240 p36 hu
   let p38:=nn (fun hu=>k51 hu p26 p37)
   let p39:=fun hu=>k107 hu p38
   let p40:=fun hu=>k268 p36 hu
   let p41:=nn (fun hu=>k45 p32 hu p40)
   let p42:=fun hu=>k340 hu p41
   let p43:=fun hu=>k256 a0 hu
   k37 p39 p42 p43
  have k502:c 34 = 0 → c 7 = 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 hu a0
   let p1:=fun hu=>k312 hu a1
   let p2:=fun hu=>k501 hu a2 a3
   let p3:=nn (fun hu=>k3 hu p1 p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k151 a0 hu
   let p6:=nn (fun hu=>k484 hu a2 a3)
   let p7:=fun hu=>k89 p6 hu
   let p8:=nn (fun hu=>k72 a2 hu p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=nn (fun hu=>k63 p5 p9 hu)
   let p11:=fun hu=>k100 hu p10
   let p12:=nn (fun hu=>k37 p4 hu p11)
   let p13:=fun hu=>k340 p12 hu
   let p14:=fun hu=>k145 p6 hu
   let p15:=fun hu=>k487 hu p14
   let p16:=fun hu=>k343 hu p8
   let p17:=fun hu=>k486 hu p16 p14
   let p18:=fun hu=>k234 hu p6
   let p19:=fun hu=>k450 hu a3
   let p20:=fun hu=>k494 hu p15 p17 p16 p9 p18 p19
   let p21:=fun hu=>k50 a0 hu
   let p22:=fun hu=>k168 a1 hu
   let p23:=fun hu=>k500 hu p22 p18
   let p24:=fun hu=>k470 hu p23
   let p25:=nn (fun hu=>k394 p20 p21 a3 p0 p24 hu)
   let p26:=fun hu=>k268 p25 hu
   k45 p0 p13 p26
  have k503:c 24 ≠ 2 → c 53 = 1 → c 41 ≠ 1 → c 0 ≠ 0 → c 14 ≠ 2 → c 26 ≠ 1 → c 24 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k34 hu a6 a0)
   let p1:=fun hu=>k93 p0 hu
   let p2:=fun hu=>k451 hu a0 a4 a3 a5 a1 a7
   k59 p1 a2 p2
  have k504:c 7 = 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k312 hu a0
   let p1:=fun hu=>k501 hu a1 a2
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k318 p2 hu
   let p4:=fun hu=>k450 hu a2
   let p5:=nn (fun hu=>k73 p3 hu p4)
   let p6:=fun hu=>k179 a0 hu
   let p7:=nn (fun hu=>k484 hu a1 a2)
   let p8:=fun hu=>k145 p7 hu
   let p9:=fun hu=>k487 hu p8
   let p10:=fun hu=>k89 p7 hu
   let p11:=nn (fun hu=>k72 a1 hu p10)
   let p12:=fun hu=>k343 hu p11
   let p13:=fun hu=>k486 hu p12 p8
   let p14:=fun hu=>k291 hu p11
   let p15:=nn (fun hu=>k503 hu p5 p6 p9 p13 p12 p14 a1)
   let p16:=fun hu=>k131 hu p15
   let p17:=fun hu=>k234 hu p7
   let p18:=nn (fun hu=>k491 p5 p1 hu p16 p17)
   let p19:=fun hu=>k113 hu p18
   let p20:=fun hu=>k502 hu a0 a1 a2
   let p21:=fun hu=>k209 p15 hu
   let p22:=nn (fun hu=>k49 p20 hu p21)
   let p23:=fun hu=>k85 hu p22
   let p24:=fun hu=>k191 hu p11
   let p25:=fun hu=>k494 hu p9 p13 p12 p24 p17 p4
   k9 p19 p23 p25
  have k505:c 53 = 1 → c 11 ≠ 2 → c 41 = 0 → c 34 ≠ 2 → c 6 ≠ 2 → c 10 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k457 a2 a3 a4 hu a0 a6
   let p1:=nn (fun hu=>k16 hu p0 a5)
   let p2:=fun hu=>k136 hu a0
   let p3:=nn (fun hu=>k17 hu p2 a1)
   k104 p1 p3
  have k506:c 45 ≠ 2 → c 25 = 0 → c 1 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k485 hu a0 a1 a2
   let p1:=fun hu=>k433 hu a0 a3
   k22 p0 p1 a4
  have k507:c 24 = 2 → c 41 ≠ 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=nn (fun hu=>k59 hu a1 p0)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k504 hu a2 a3
   let p4:=nn (fun hu=>k12 p2 p3 hu)
   let p5:=fun hu=>k169 p4 hu
   let p6:=fun hu=>k209 a0 hu
   let p7:=fun hu=>k131 hu a0
   let p8:=nn (fun hu=>k484 hu a2 a3)
   let p9:=fun hu=>k234 hu p8
   let p10:=fun hu=>k505 hu p5 p1 p6 p7 p9 a3
   let p11:=fun hu=>k450 hu a3
   let p12:=nn (fun hu=>k73 hu p10 p11)
   let p13:=fun hu=>k318 hu p12
   let p14:=fun hu=>k501 hu a2 a3
   let p15:=nn (fun hu=>k3 p13 hu p14)
   let p16:=fun hu=>k255 p15 hu
   let p17:=fun hu=>k229 hu p12
   let p18:=fun hu=>k292 a0 hu
   let p19:=nn (fun hu=>k72 a2 hu p18)
   let p20:=fun hu=>k191 hu p19
   let p21:=nn (fun hu=>k63 p17 p20 hu)
   let p22:=fun hu=>k100 hu p21
   let p23:=nn (fun hu=>k37 hu p16 p22)
   let p24:=fun hu=>k145 p8 hu
   let p25:=fun hu=>k487 hu p24
   let p26:=fun hu=>k343 hu p19
   let p27:=fun hu=>k486 hu p26 p24
   let p28:=nn (fun hu=>k506 hu p23 p14 p25 p27)
   let p29:=nn (fun hu=>k495 p16 p28 hu p22 p20)
   let p30:=fun hu=>k84 hu p29
   let p31:=fun hu=>k494 hu p25 p27 p26 p20 p9 p11
   let p32:=nn (fun hu=>k9 p30 hu p31)
   let p33:=fun hu=>k339 p23 hu
   let p34:=nn (fun hu=>k402 p28 p16 p33 hu)
   let p35:=fun hu=>k56 hu p34
   let p36:=fun hu=>k135 hu p12
   let p37:=nn (fun hu=>k17 p36 hu p5)
   let p38:=fun hu=>k147 p37 hu
   let p39:=fun hu=>k397 hu p35 p31 p38 a3
   let p40:=nn (fun hu=>k11 p39 hu p7)
   k114 p32 p40
  have k508:c 41 ≠ 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k507 hu a0 a1 a2
   let p1:=nn (fun hu=>k484 hu a1 a2)
   let p2:=fun hu=>k145 p1 hu
   let p3:=fun hu=>k487 hu p2
   let p4:=fun hu=>k89 p1 hu
   let p5:=nn (fun hu=>k72 a1 hu p4)
   let p6:=fun hu=>k343 hu p5
   let p7:=fun hu=>k486 hu p6 p2
   let p8:=fun hu=>k291 hu p5
   let p9:=fun hu=>k503 p0 hu a0 p3 p7 p6 p8 a1
   let p10:=fun hu=>k450 hu a2
   let p11:=nn (fun hu=>k73 hu p9 p10)
   let p12:=fun hu=>k318 hu p11
   let p13:=fun hu=>k501 hu a1 a2
   let p14:=nn (fun hu=>k3 p12 hu p13)
   let p15:=fun hu=>k255 p14 hu
   let p16:=nn (fun hu=>k34 hu p8 p0)
   let p17:=fun hu=>k207 p16 hu
   let p18:=fun hu=>k229 hu p11
   let p19:=fun hu=>k191 hu p5
   let p20:=nn (fun hu=>k63 p18 p19 hu)
   let p21:=fun hu=>k100 hu p20
   let p22:=fun hu=>k495 p15 hu p17 p21 p19
   let p23:=fun hu=>k506 p22 hu p13 p3 p7
   k37 p23 p15 p21
  have k509:c 25 ≠ 2 → c 25 ≠ 1 → c 34 ≠ 0 → c 1 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k495 a1 hu a2 a0 a6
   let p1:=nn (fun hu=>k37 hu a1 a0)
   k506 p0 p1 a3 a4 a5
  have k510:c 6 = 0 → c 34 ≠ 0 → c 5 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a2)
   let p2:=fun hu=>k85 p1 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k34 p3 a3 hu)
   let p5:=fun hu=>k209 p4 hu
   k49 a1 p2 p5
  have k511:c 53 = 0 → c 34 ≠ 0 → c 1 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k63 p0 a5 hu)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k318 hu a0
   let p4:=nn (fun hu=>k3 p3 hu a2)
   let p5:=fun hu=>k255 p4 hu
   k509 p2 p5 a1 a2 a3 a4 a5
  have k512:c 34 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 2 → c 5 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → c 24 ≠ 1 → c 44 ≠ 1 → c 10 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k511 hu a0 a2 a4 a5 a7
   let p1:=nn (fun hu=>k73 p0 hu a9)
   let p2:=fun hu=>k319 hu p1
   let p3:=nn (fun hu=>k3 hu p2 a2)
   let p4:=fun hu=>k311 p3 hu
   let p5:=fun hu=>k510 hu a0 a3 a6
   let p6:=nn (fun hu=>k491 p1 a2 p5 hu a8)
   let p7:=fun hu=>k134 p6 hu
   k12 p4 a1 p7
  have k513:c 53 = 1 → c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k504 hu a1 a2
   let p1:=fun hu=>k501 hu a1 a2
   let p2:=nn (fun hu=>k484 hu a1 a2)
   let p3:=fun hu=>k145 p2 hu
   let p4:=fun hu=>k487 hu p3
   let p5:=nn (fun hu=>k508 hu a1 a2)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k486 hu p6 p3
   let p8:=fun hu=>k230 hu a0
   let p9:=fun hu=>k234 hu p2
   let p10:=fun hu=>k74 a0 hu
   let p11:=fun hu=>k494 hu p4 p7 p6 p8 p9 p10
   let p12:=fun hu=>k94 hu p5
   let p13:=nn (fun hu=>k512 hu p0 p1 p11 p4 p7 p12 p8 p9 p10)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k319 hu a0
   let p16:=nn (fun hu=>k3 hu p15 p1)
   let p17:=fun hu=>k254 p16 hu
   let p18:=fun hu=>k151 p13 hu
   let p19:=nn (fun hu=>k63 p18 p8 hu)
   let p20:=fun hu=>k100 hu p19
   let p21:=nn (fun hu=>k37 p17 hu p20)
   let p22:=fun hu=>k340 p21 hu
   let p23:=fun hu=>k50 p13 hu
   let p24:=fun hu=>k136 hu a0
   let p25:=fun hu=>k500 hu p24 p9
   let p26:=fun hu=>k470 hu p25
   let p27:=nn (fun hu=>k394 p11 p23 a2 p14 p26 hu)
   let p28:=fun hu=>k268 p27 hu
   k45 p14 p22 p28
  have k514:c 52 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k513 hu a0 a1
   let p1:=fun hu=>k450 hu a1
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k135 hu p2
   let p4:=fun hu=>k501 hu a0 a1
   let p5:=nn (fun hu=>k484 hu a0 a1)
   let p6:=fun hu=>k145 p5 hu
   let p7:=fun hu=>k487 hu p6
   let p8:=nn (fun hu=>k508 hu a0 a1)
   let p9:=fun hu=>k287 hu p8
   let p10:=fun hu=>k486 hu p9 p6
   let p11:=fun hu=>k89 p5 hu
   let p12:=nn (fun hu=>k72 a0 hu p11)
   let p13:=fun hu=>k191 hu p12
   let p14:=nn (fun hu=>k511 p2 hu p4 p7 p10 p13)
   let p15:=fun hu=>k84 hu p14
   let p16:=fun hu=>k234 hu p5
   let p17:=fun hu=>k494 hu p7 p10 p9 p13 p16 p1
   let p18:=nn (fun hu=>k9 p15 hu p17)
   let p19:=fun hu=>k114 p18 hu
   let p20:=fun hu=>k207 hu p14
   let p21:=fun hu=>k94 hu p8
   let p22:=nn (fun hu=>k34 p20 p21 hu)
   let p23:=fun hu=>k131 hu p22
   let p24:=nn (fun hu=>k11 hu p19 p23)
   let p25:=fun hu=>k132 p24 hu
   let p26:=fun hu=>k504 hu a0 a1
   let p27:=nn (fun hu=>k12 p25 p26 hu)
   let p28:=fun hu=>k169 p27 hu
   let p29:=nn (fun hu=>k17 p3 hu p28)
   let p30:=fun hu=>k318 hu p2
   let p31:=nn (fun hu=>k3 p30 hu p4)
   let p32:=fun hu=>k255 p31 hu
   let p33:=fun hu=>k229 hu p2
   let p34:=nn (fun hu=>k63 p33 p13 hu)
   let p35:=fun hu=>k100 hu p34
   let p36:=nn (fun hu=>k37 hu p32 p35)
   let p37:=nn (fun hu=>k506 hu p36 p4 p7 p10)
   let p38:=fun hu=>k235 hu p14
   let p39:=nn (fun hu=>k402 p37 p32 p38 hu)
   let p40:=fun hu=>k56 hu p39
   let p41:=nn (fun hu=>k397 p24 p40 p17 hu a1)
   k147 p29 p41
  have k515:c 41 = 2 → c 28 = 2 → c 25 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k39 a4 hu p0)
   let p2:=fun hu=>k121 hu a0
   let p3:=nn (fun hu=>k474 a1 p2 a2 a3 p0 hu)
   k158 p1 p3
  have k516:c 41 = 0 → c 6 ≠ 0 → c 34 ≠ 1 → c 11 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k105 hu a3
   let p2:=fun hu=>k18 a3 hu
   let p3:=fun hu=>k378 hu p0 p1 p2
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k114 hu p4
   let p6:=nn (fun hu=>k9 hu p5 a4)
   let p7:=nn (fun hu=>k380 a0 a1 p1 hu p2)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k49 hu a2 p8)
   k84 p6 p9
  have k517:c 45 = 2 → c 11 = 1 → c 25 = 0 → c 5 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k339 a2 hu
   let p1:=fun hu=>k401 hu a0 a4
   let p2:=nn (fun hu=>k45 p0 hu p1)
   let p3:=fun hu=>k236 p2 hu
   let p4:=nn (fun hu=>k514 hu a6)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k402 a0 a4 p0 hu)
   let p7:=fun hu=>k56 hu p6
   let p8:=fun hu=>k147 a1 hu
   let p9:=fun hu=>k397 hu p7 a3 p8 a6
   let p10:=fun hu=>k516 hu p9 p3 a1 a3
   let p11:=fun hu=>k357 hu
   let p12:=fun hu=>k218 hu a0
   let p13:=nn (fun hu=>k58 hu p11 p12)
   let p14:=fun hu=>k260 hu p13
   let p15:=fun hu=>k107 a2 hu
   let p16:=fun hu=>k325 hu a0
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k239 hu p17
   let p19:=nn (fun hu=>k41 p14 p18 hu)
   let p20:=fun hu=>k342 hu p4
   let p21:=fun hu=>k515 hu p19 a4 a5 p20
   let p22:=nn (fun hu=>k59 p10 hu p21)
   let p23:=fun hu=>k94 hu p22
   let p24:=nn (fun hu=>k34 p5 p23 hu)
   let p25:=fun hu=>k209 p24 hu
   let p26:=nn (fun hu=>k49 hu p3 p25)
   let p27:=fun hu=>k84 hu p26
   let p28:=fun hu=>k131 hu p24
   let p29:=nn (fun hu=>k11 p9 hu p28)
   let p30:=fun hu=>k114 hu p29
   k9 p27 p30 a3
  have k518:c 14 = 2 → c 25 = 0 → c 5 ≠ 2 → c 15 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k23 hu a3 p0)
   let p2:=fun hu=>k119 p1 hu
   let p3:=nn (fun hu=>k514 hu a5)
   let p4:=fun hu=>k342 hu p3
   let p5:=fun hu=>k156 a0 hu
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k287 p6 hu
   let p8:=nn (fun hu=>k59 p2 p7 hu)
   let p9:=nn (fun hu=>k410 p8 a3 hu a4)
   let p10:=fun hu=>k132 hu p9
   let p11:=fun hu=>k290 hu p3
   let p12:=fun hu=>k95 hu p8
   let p13:=nn (fun hu=>k34 p11 hu p12)
   let p14:=fun hu=>k130 hu p13
   let p15:=nn (fun hu=>k11 p10 p14 hu)
   let p16:=fun hu=>k208 p13 hu
   let p17:=fun hu=>k339 a1 hu
   let p18:=fun hu=>k331 hu a0
   let p19:=fun hu=>k107 a1 hu
   let p20:=fun hu=>k469 hu p18 p19 p0
   let p21:=nn (fun hu=>k394 a2 p16 a5 p17 hu p20)
   let p22:=nn (fun hu=>k470 p21 hu)
   k274 p15 p22
  have k519:c 45 ≠ 2 → c 14 ≠ 2 → c 25 = 0 → c 1 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k485 hu a0 a2 a3
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k155 p1 hu
   let p3:=nn (fun hu=>k39 a4 p2 hu)
   let p4:=nn (fun hu=>k506 a0 a2 a3 hu a1)
   let p5:=nn (fun hu=>k487 p4 hu)
   k159 p3 p5
  have k520:c 25 = 0 → c 5 ≠ 2 → c 53 = 0 → c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 a0 hu
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k3 p1 hu a3)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k518 hu a0 a1 p3 a3 a4
   let p5:=nn (fun hu=>k514 hu a4)
   let p6:=fun hu=>k342 hu p5
   let p7:=nn (fun hu=>k519 hu p4 a0 a3 p6)
   let p8:=fun hu=>k38 a0 hu
   let p9:=fun hu=>k401 hu p7 p8
   let p10:=nn (fun hu=>k45 p0 hu p9)
   let p11:=fun hu=>k236 p10 hu
   let p12:=fun hu=>k290 hu p5
   let p13:=fun hu=>k312 p2 hu
   let p14:=fun hu=>k135 hu a2
   let p15:=fun hu=>k517 p7 hu a0 a1 p8 p1 a4
   let p16:=nn (fun hu=>k17 p14 p15 hu)
   let p17:=fun hu=>k169 hu p16
   let p18:=nn (fun hu=>k12 hu p13 p17)
   let p19:=fun hu=>k178 p18 hu
   let p20:=fun hu=>k357 hu
   let p21:=fun hu=>k218 hu p7
   let p22:=nn (fun hu=>k58 hu p20 p21)
   let p23:=fun hu=>k260 hu p22
   let p24:=fun hu=>k107 a0 hu
   let p25:=fun hu=>k325 hu p7
   let p26:=nn (fun hu=>k51 p24 hu p25)
   let p27:=fun hu=>k239 hu p26
   let p28:=nn (fun hu=>k41 p23 p27 hu)
   let p29:=fun hu=>k515 hu p28 p8 p1 p6
   let p30:=nn (fun hu=>k59 p19 hu p29)
   let p31:=fun hu=>k94 hu p30
   let p32:=nn (fun hu=>k34 p12 p31 hu)
   let p33:=fun hu=>k209 p32 hu
   let p34:=nn (fun hu=>k49 hu p11 p33)
   let p35:=fun hu=>k84 hu p34
   let p36:=fun hu=>k132 hu p18
   let p37:=fun hu=>k131 hu p32
   let p38:=nn (fun hu=>k11 p36 hu p37)
   let p39:=fun hu=>k114 hu p38
   k9 p35 p39 a1
  have k521:c 24 = 2 → c 6 ≠ 0 → c 34 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k49 hu a2 p0)
   let p2:=fun hu=>k84 hu p1
   let p3:=fun hu=>k131 hu a0
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k114 hu p4
   k9 p2 p5 a3
  have k522:c 7 = 0 → c 20 ≠ 0 → c 25 = 2 → c 5 ≠ 2 → c 25 ≠ 1 → c 15 ≠ 1 → c 1 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k514 hu a7)
   let p1:=fun hu=>k342 hu p0
   let p2:=fun hu=>k178 a0 hu
   let p3:=fun hu=>k290 hu p0
   let p4:=fun hu=>k132 hu a0
   let p5:=fun hu=>k190 hu p0
   let p6:=fun hu=>k100 a2 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k152 hu p7
   let p9:=fun hu=>k521 hu p4 p8 a3
   let p10:=nn (fun hu=>k34 p3 hu p9)
   let p11:=fun hu=>k94 p10 hu
   let p12:=nn (fun hu=>k59 p2 p11 hu)
   let p13:=fun hu=>k288 hu p12
   let p14:=nn (fun hu=>k39 p1 hu p13)
   let p15:=nn (fun hu=>k480 p4 p2 a7 a3 p8 a4 a6 p13 p9 p6 hu)
   k158 p14 p15
  have k523:c 38 ≠ 0 → c 25 = 2 → c 5 ≠ 2 → c 7 ≠ 1 → c 25 ≠ 1 → c 15 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k514 hu a8)
   let p1:=fun hu=>k290 hu p0
   let p2:=fun hu=>k476 hu a0 a2 a8
   let p3:=fun hu=>k522 hu p2 a1 a2 a4 a5 a6 a8
   let p4:=nn (fun hu=>k12 p3 a3 hu)
   let p5:=fun hu=>k169 p4 hu
   let p6:=nn (fun hu=>k17 a7 hu p5)
   let p7:=fun hu=>k147 p6 hu
   let p8:=fun hu=>k397 hu a0 a2 p7 a8
   let p9:=fun hu=>k190 hu p0
   let p10:=fun hu=>k100 a1 hu
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=fun hu=>k152 hu p11
   let p13:=fun hu=>k521 hu p8 p12 a2
   let p14:=nn (fun hu=>k34 p1 hu p13)
   let p15:=fun hu=>k516 hu p8 p12 p6 a2
   let p16:=fun hu=>k180 p4 hu
   let p17:=nn (fun hu=>k59 p15 hu p16)
   k94 p14 p17
  have k524:c 14 = 1 → c 45 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k39 a2 p0 hu)
   let p2:=nn (fun hu=>k433 a0 a1 hu)
   let p3:=nn (fun hu=>k487 p2 hu)
   k159 p1 p3
  have k525:c 5 ≠ 2 → c 53 = 0 → c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 hu a1
   let p1:=nn (fun hu=>k3 p0 hu a2)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k520 hu a0 a1 a2 a3
   let p4:=fun hu=>k255 p1 hu
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k312 p1 hu
   let p7:=fun hu=>k135 hu a1
   let p8:=nn (fun hu=>k523 hu p5 a0 p6 p4 p2 p0 p7 a3)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k56 p8 hu
   let p11:=fun hu=>k402 hu p4 p9 p10
   let p12:=fun hu=>k489 a2 p9 p4 p11 hu p10
   let p13:=nn (fun hu=>k514 hu a3)
   let p14:=fun hu=>k342 hu p13
   let p15:=fun hu=>k524 hu p11 p14
   let p16:=nn (fun hu=>k22 p12 p15 hu)
   let p17:=fun hu=>k265 p16 hu
   let p18:=nn (fun hu=>k23 hu p2 p17)
   let p19:=fun hu=>k119 p18 hu
   let p20:=fun hu=>k156 p16 hu
   let p21:=nn (fun hu=>k39 p14 hu p20)
   let p22:=fun hu=>k287 p21 hu
   let p23:=nn (fun hu=>k59 p19 p22 hu)
   let p24:=fun hu=>k125 hu p8
   let p25:=nn (fun hu=>k9 p24 hu a0)
   let p26:=fun hu=>k114 p25 hu
   let p27:=fun hu=>k229 hu a1
   let p28:=fun hu=>k100 p5 hu
   let p29:=nn (fun hu=>k63 p27 hu p28)
   let p30:=fun hu=>k152 hu p29
   let p31:=fun hu=>k341 p5 hu
   let p32:=nn (fun hu=>k377 p8 p31 hu)
   let p33:=fun hu=>k42 p32 hu
   let p34:=nn (fun hu=>k394 a0 p30 a3 p9 hu p33)
   let p35:=nn (fun hu=>k470 p34 hu)
   let p36:=fun hu=>k274 hu p35
   let p37:=nn (fun hu=>k11 hu p26 p36)
   let p38:=fun hu=>k132 p37 hu
   k410 p23 p2 p38 a2
  have k526:c 41 = 2 → c 6 ≠ 2 → c 15 ≠ 1 → c 1 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k410 a0 a2 hu a3)
   let p1:=fun hu=>k132 hu p0
   let p2:=fun hu=>k95 hu a0
   let p3:=nn (fun hu=>k34 a4 hu p2)
   let p4:=fun hu=>k130 hu p3
   k11 p1 p4 a1
  have k527:c 34 ≠ 0 → c 0 ≠ 0 → c 14 ≠ 2 → c 34 ≠ 2 → c 53 = 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k49 a0 hu a3)
   let p1:=fun hu=>k152 p0 hu
   k511 a4 a0 a5 a1 a2 p1
  have k528:c 26 = 1 → c 41 ≠ 2 → c 38 ≠ 2 → c 34 ≠ 2 → c 53 = 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k155 hu a0
   let p1:=fun hu=>k287 a0 hu
   let p2:=nn (fun hu=>k59 hu p1 a1)
   let p3:=fun hu=>k119 hu p2
   let p4:=fun hu=>k318 hu a4
   let p5:=nn (fun hu=>k3 p4 hu a5)
   let p6:=fun hu=>k188 p5 hu
   let p7:=nn (fun hu=>k23 p3 p6 hu)
   let p8:=fun hu=>k265 hu p7
   let p9:=nn (fun hu=>k22 hu p0 p8)
   let p10:=fun hu=>k329 hu p9
   let p11:=nn (fun hu=>k527 hu p10 p8 a3 a4 a5)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k255 p5 hu
   let p14:=fun hu=>k402 hu p13 p12 a2
   k489 a5 p12 p13 p14 p9 a2
  have k529:c 53 = 0 → c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a2)
   let p1:=fun hu=>k342 hu p0
   let p2:=nn (fun hu=>k525 hu a0 a1 a2)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k318 hu a0
   let p5:=nn (fun hu=>k3 p4 hu a1)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k290 hu p0
   let p8:=fun hu=>k526 hu p3 p6 a1 p7
   let p9:=fun hu=>k127 p2 hu
   let p10:=fun hu=>k86 p2 hu
   let p11:=fun hu=>k528 hu p8 p9 p10 a0 a1
   let p12:=nn (fun hu=>k39 p1 p11 hu)
   let p13:=fun hu=>k159 p12 hu
   let p14:=fun hu=>k487 hu p13
   let p15:=fun hu=>k156 hu p12
   let p16:=nn (fun hu=>k527 hu p14 p15 p10 a0 a1)
   let p17:=fun hu=>k235 hu p16
   let p18:=fun hu=>k255 p5 hu
   let p19:=fun hu=>k402 hu p18 p17 p9
   let p20:=fun hu=>k489 a1 p17 p18 p19 hu p9
   let p21:=fun hu=>k433 hu p19 p14
   k22 p20 p21 p15
  have k530:c 5 = 2 → c 10 ≠ 2 → c 53 = 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k136 hu a2
   let p1:=fun hu=>k500 hu p0 a1
   let p2:=fun hu=>k115 a0 hu
   let p3:=nn (fun hu=>k491 a2 a3 hu p2 a1)
   let p4:=fun hu=>k272 p3 hu
   let p5:=fun hu=>k92 a0 hu
   k482 p1 p4 p5
  have k531:c 34 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a2)
   let p1:=fun hu=>k87 hu p0
   let p2:=fun hu=>k529 hu a1 a2
   let p3:=fun hu=>k450 hu a2
   let p4:=nn (fun hu=>k73 p2 hu p3)
   let p5:=fun hu=>k197 hu p4
   let p6:=nn (fun hu=>k19 p1 p5 hu)
   let p7:=fun hu=>k234 hu p6
   let p8:=fun hu=>k530 hu p7 p4 a1
   let p9:=fun hu=>k190 hu p0
   let p10:=fun hu=>k230 hu p4
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k153 hu p11
   let p13:=nn (fun hu=>k49 hu a0 p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k136 hu p4
   let p16:=fun hu=>k500 hu p15 p7
   let p17:=fun hu=>k470 hu p16
   let p18:=fun hu=>k319 hu p4
   let p19:=nn (fun hu=>k3 hu p18 a1)
   let p20:=fun hu=>k254 p19 hu
   let p21:=fun hu=>k100 hu p11
   let p22:=nn (fun hu=>k37 p20 hu p21)
   let p23:=fun hu=>k340 p22 hu
   let p24:=nn (fun hu=>k45 p14 p23 hu)
   let p25:=fun hu=>k268 hu p24
   k394 p8 a0 a2 p14 p17 p25
  have k532:c 1 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k529 hu a0 a1
   let p1:=fun hu=>k450 hu a1
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=nn (fun hu=>k514 hu a1)
   let p4:=fun hu=>k290 hu p3
   let p5:=nn (fun hu=>k531 hu a0 a1)
   let p6:=fun hu=>k208 hu p5
   let p7:=nn (fun hu=>k34 p4 p6 hu)
   let p8:=fun hu=>k131 hu p7
   let p9:=fun hu=>k87 hu p3
   let p10:=fun hu=>k197 hu p2
   let p11:=nn (fun hu=>k19 p9 p10 hu)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k491 p2 a0 hu p8 p12)
   let p14:=fun hu=>k50 hu p5
   let p15:=nn (fun hu=>k510 p13 p14 hu p6)
   k530 p15 p12 p2 a0
  have k533:c 34 = 1 → c 34 ≠ 0 → c 5 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k510 hu a1 a2 p0
   let p2:=nn (fun hu=>k514 hu a3)
   let p3:=fun hu=>k290 hu p2
   let p4:=nn (fun hu=>k34 p3 p0 hu)
   let p5:=fun hu=>k131 hu p4
   let p6:=nn (fun hu=>k11 p1 hu p5)
   let p7:=nn (fun hu=>k532 hu a3)
   let p8:=fun hu=>k342 hu p2
   let p9:=fun hu=>k95 p4 hu
   let p10:=fun hu=>k133 p6 hu
   let p11:=nn (fun hu=>k490 p7 p9 hu p10)
   let p12:=fun hu=>k119 p11 hu
   let p13:=nn (fun hu=>k59 p12 hu p9)
   let p14:=fun hu=>k287 hu p13
   let p15:=nn (fun hu=>k39 p8 p14 hu)
   let p16:=fun hu=>k159 p15 hu
   let p17:=fun hu=>k487 hu p16
   let p18:=fun hu=>k156 hu p15
   let p19:=fun hu=>k152 a0 hu
   k497 p6 p7 a2 p17 p18 p14 p19
  have k534:c 28 = 2 → c 34 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a2)
   let p1:=fun hu=>k290 hu p0
   let p2:=fun hu=>k209 hu a1
   let p3:=nn (fun hu=>k34 p1 hu p2)
   let p4:=fun hu=>k94 p3 hu
   let p5:=fun hu=>k190 hu p0
   let p6:=fun hu=>k153 a1 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k99 hu p7
   let p9:=nn (fun hu=>k532 hu a2)
   let p10:=fun hu=>k4 hu p9
   let p11:=fun hu=>k342 hu p0
   let p12:=fun hu=>k515 hu a0 p8 p10 p11
   let p13:=nn (fun hu=>k59 hu p4 p12)
   let p14:=fun hu=>k119 hu p13
   let p15:=fun hu=>k189 p9 hu
   let p16:=nn (fun hu=>k23 p14 hu p15)
   let p17:=fun hu=>k256 p9 hu
   let p18:=nn (fun hu=>k37 hu p8 p17)
   let p19:=fun hu=>k107 p18 hu
   let p20:=fun hu=>k240 a0 hu
   let p21:=nn (fun hu=>k51 p19 hu p20)
   k165 p16 p21
  have k535:c 34 ≠ 0 → c 5 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a2)
   let p1:=fun hu=>k290 hu p0
   let p2:=fun hu=>k533 hu a0 a1 a2
   let p3:=nn (fun hu=>k49 a0 p2 hu)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k34 p1 hu p4)
   let p6:=fun hu=>k130 hu p5
   let p7:=fun hu=>k190 hu p0
   let p8:=fun hu=>k153 p3 hu
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k99 hu p9
   let p11:=nn (fun hu=>k532 hu a2)
   let p12:=fun hu=>k256 p11 hu
   let p13:=nn (fun hu=>k37 hu p10 p12)
   let p14:=fun hu=>k339 p13 hu
   let p15:=fun hu=>k534 hu p3 a2
   let p16:=nn (fun hu=>k394 a1 p2 a2 p14 hu p15)
   let p17:=nn (fun hu=>k470 p16 hu)
   let p18:=fun hu=>k274 hu p17
   let p19:=nn (fun hu=>k11 hu p6 p18)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k230 p9 hu
   let p22:=fun hu=>k450 hu a2
   let p23:=nn (fun hu=>k73 hu p21 p22)
   let p24:=fun hu=>k135 hu p23
   let p25:=fun hu=>k148 hu p17
   let p26:=nn (fun hu=>k17 p24 hu p25)
   let p27:=fun hu=>k168 hu p26
   let p28:=fun hu=>k313 p11 hu
   k12 p20 p27 p28
  have k536:c 32 = 2 → c 6 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a2)
   let p1:=fun hu=>k87 hu p0
   let p2:=fun hu=>k274 hu a0
   let p3:=nn (fun hu=>k11 hu a1 p2)
   let p4:=fun hu=>k132 p3 hu
   let p5:=nn (fun hu=>k532 hu a2)
   let p6:=fun hu=>k313 p5 hu
   let p7:=nn (fun hu=>k12 p4 hu p6)
   let p8:=fun hu=>k168 p7 hu
   let p9:=nn (fun hu=>k500 a0 p8 hu)
   let p10:=fun hu=>k234 p9 hu
   let p11:=nn (fun hu=>k19 p1 hu p10)
   let p12:=fun hu=>k148 hu a0
   let p13:=nn (fun hu=>k17 hu p8 p12)
   let p14:=fun hu=>k135 p13 hu
   let p15:=fun hu=>k450 hu a2
   let p16:=nn (fun hu=>k73 p14 hu p15)
   k197 p11 p16
  have k537:c 5 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k535 hu a0 a1)
   let p1:=fun hu=>k207 hu p0
   let p2:=fun hu=>k235 hu p0
   let p3:=fun hu=>k50 p0 hu
   let p4:=fun hu=>k84 hu p0
   let p5:=nn (fun hu=>k9 p4 hu a0)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k536 hu p6 a1
   let p8:=fun hu=>k470 hu p7
   let p9:=nn (fun hu=>k394 a0 p3 a1 p2 p8 hu)
   let p10:=fun hu=>k268 p9 hu
   let p11:=nn (fun hu=>k45 p2 hu p10)
   let p12:=fun hu=>k340 hu p11
   let p13:=nn (fun hu=>k532 hu a1)
   let p14:=fun hu=>k256 p13 hu
   let p15:=nn (fun hu=>k37 hu p12 p14)
   let p16:=fun hu=>k107 p15 hu
   let p17:=fun hu=>k240 p9 hu
   let p18:=nn (fun hu=>k51 p16 hu p17)
   let p19:=fun hu=>k165 hu p18
   let p20:=fun hu=>k189 p13 hu
   let p21:=nn (fun hu=>k23 hu p19 p20)
   let p22:=fun hu=>k119 p21 hu
   let p23:=fun hu=>k4 hu p13
   let p24:=nn (fun hu=>k514 hu a1)
   let p25:=fun hu=>k342 hu p24
   let p26:=fun hu=>k515 hu p9 p12 p23 p25
   let p27:=nn (fun hu=>k59 p22 hu p26)
   let p28:=fun hu=>k94 hu p27
   let p29:=nn (fun hu=>k34 p1 p28 hu)
   let p30:=fun hu=>k179 hu p27
   let p31:=fun hu=>k313 p13 hu
   let p32:=nn (fun hu=>k12 hu p30 p31)
   let p33:=fun hu=>k132 hu p32
   k521 p29 p33 p3 a0
  have k538:c 6 = 1 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k532 hu a1)
   let p1:=nn (fun hu=>k514 hu a1)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k130 a0 hu
   let p4:=nn (fun hu=>k34 p2 p3 hu)
   let p5:=fun hu=>k95 p4 hu
   let p6:=fun hu=>k133 a0 hu
   let p7:=nn (fun hu=>k490 p0 p5 hu p6)
   let p8:=fun hu=>k164 p7 hu
   let p9:=fun hu=>k263 hu p7
   let p10:=fun hu=>k342 hu p1
   let p11:=fun hu=>k313 p0 hu
   let p12:=nn (fun hu=>k12 hu p6 p11)
   let p13:=fun hu=>k178 p12 hu
   let p14:=nn (fun hu=>k59 p13 hu p5)
   let p15:=fun hu=>k287 hu p14
   let p16:=nn (fun hu=>k39 p10 p15 hu)
   let p17:=fun hu=>k156 hu p16
   let p18:=nn (fun hu=>k22 p9 hu p17)
   let p19:=fun hu=>k159 p16 hu
   let p20:=fun hu=>k487 hu p19
   let p21:=nn (fun hu=>k433 p18 hu p20)
   let p22:=fun hu=>k325 hu p21
   let p23:=nn (fun hu=>k51 p8 hu p22)
   let p24:=fun hu=>k108 hu p23
   let p25:=fun hu=>k256 p0 hu
   let p26:=nn (fun hu=>k37 hu p24 p25)
   let p27:=nn (fun hu=>k537 hu a1)
   let p28:=fun hu=>k127 p27 hu
   let p29:=nn (fun hu=>k402 p21 p24 hu p28)
   k339 p26 p29
  have k539:c 4 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k538 hu a0
   let p1:=fun hu=>k536 hu p0 a0
   let p2:=nn (fun hu=>k537 hu a0)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k11 hu p0 p3)
   let p5:=fun hu=>k272 p4 hu
   let p6:=fun hu=>k92 p2 hu
   k482 p1 p5 p6
  have k540:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k289 hu a0
   k539 p0
  have k541:c 39 = 2 → c 33 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k277 hu a2
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k206 hu a2
   let p4:=nn (fun hu=>k415 p2 a0 hu p3)
   let p5:=fun hu=>k284 hu p4
   let p6:=fun hu=>k186 hu a0
   let p7:=nn (fun hu=>k44 hu p5 p6)
   let p8:=fun hu=>k299 p7 hu
   let p9:=fun hu=>k211 hu p4
   let p10:=nn (fun hu=>k61 hu p9 p3)
   let p11:=fun hu=>k81 hu p10
   let p12:=nn (fun hu=>k48 p11 hu a1)
   let p13:=fun hu=>k353 hu
   let p14:=fun hu=>k214 a0 hu
   let p15:=nn (fun hu=>k67 hu p13 p14)
   let p16:=fun hu=>k141 hu p15
   let p17:=nn (fun hu=>k367 p12 hu p16)
   let p18:=fun hu=>k195 p17 hu
   let p19:=nn (fun hu=>k68 p8 hu p18)
   let p20:=fun hu=>k182 hu p19
   let p21:=fun hu=>k328 hu a0
   let p22:=nn (fun hu=>k6 hu p20 p21)
   let p23:=fun hu=>k350 p22 hu
   let p24:=fun hu=>k241 p2 hu
   let p25:=fun hu=>k247 p19 hu
   let p26:=nn (fun hu=>k71 p24 p25 hu)
   let p27:=fun hu=>k172 hu p26
   let p28:=nn (fun hu=>k52 p23 hu p27)
   let p29:=fun hu=>k333 hu p28
   let p30:=fun hu=>k338 hu a0
   let p31:=nn (fun hu=>k14 hu p29 p30)
   let p32:=fun hu=>k293 p31 hu
   let p33:=fun hu=>k348 hu p12
   let p34:=fun hu=>k321 p2 hu
   let p35:=fun hu=>k174 p28 hu
   let p36:=nn (fun hu=>k54 p34 p35 hu)
   let p37:=fun hu=>k103 hu p36
   k20 p32 p33 p37
  have k542:c 33 = 1 → c 3 ≠ 0 → c 13 ≠ 1 → c 39 = 1 → c 29 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu a3
   let p1:=fun hu=>k337 hu a3
   let p2:=fun hu=>k252 hu a3
   let p3:=fun hu=>k244 hu a0
   let p4:=nn (fun hu=>k7 a1 p3 hu)
   let p5:=fun hu=>k271 p4 hu
   let p6:=nn (fun hu=>k40 hu p2 p5)
   let p7:=fun hu=>k309 hu p6
   let p8:=nn (fun hu=>k20 p7 a2 hu)
   let p9:=fun hu=>k295 hu p8
   let p10:=nn (fun hu=>k14 hu p1 p9)
   let p11:=fun hu=>k332 p10 hu
   let p12:=fun hu=>k321 a4 hu
   let p13:=fun hu=>k103 p8 hu
   let p14:=nn (fun hu=>k54 p12 hu p13)
   let p15:=fun hu=>k174 hu p14
   let p16:=nn (fun hu=>k52 p11 p15 hu)
   let p17:=fun hu=>k352 hu p16
   let p18:=nn (fun hu=>k6 hu p0 p17)
   let p19:=fun hu=>k181 p18 hu
   let p20:=fun hu=>k241 a4 hu
   let p21:=fun hu=>k172 p16 hu
   let p22:=nn (fun hu=>k71 p20 hu p21)
   let p23:=fun hu=>k247 hu p22
   let p24:=nn (fun hu=>k367 a0 hu a1)
   let p25:=fun hu=>k195 p24 hu
   k68 p19 p23 p25
  have k543:c 33 = 0 → c 13 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k277 hu a2
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k81 a0 hu
   let p5:=fun hu=>k206 hu a2
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k139 hu p6
   let p8:=fun hu=>k347 hu a0
   let p9:=nn (fun hu=>k20 p8 a1 hu)
   let p10:=fun hu=>k103 p9 hu
   k54 p3 p7 p10
  have k544:c 13 ≠ 1 → c 33 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k203 hu a2
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k541 hu a1 a2
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k327 hu p5
   let p7:=fun hu=>k543 hu a0 a2
   let p8:=nn (fun hu=>k48 p7 hu a1)
   let p9:=fun hu=>k258 hu p8
   let p10:=fun hu=>k540 hu
   let p11:=fun hu=>k277 hu a2
   let p12:=nn (fun hu=>k43 hu p10 p11)
   let p13:=nn (fun hu=>k542 p8 hu a0 p5 p12)
   let p14:=fun hu=>k221 p13 hu
   let p15:=fun hu=>k360 hu
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k97 hu p16
   let p18:=nn (fun hu=>k28 hu p9 p17)
   let p19:=fun hu=>k193 p18 hu
   let p20:=fun hu=>k241 p12 hu
   let p21:=fun hu=>k177 p16 hu
   let p22:=nn (fun hu=>k71 p20 hu p21)
   let p23:=fun hu=>k247 hu p22
   let p24:=nn (fun hu=>k68 p19 p23 hu)
   let p25:=fun hu=>k183 hu p24
   let p26:=nn (fun hu=>k6 hu p6 p25)
   let p27:=fun hu=>k171 hu p22
   let p28:=fun hu=>k269 p13 hu
   let p29:=fun hu=>k252 hu p5
   let p30:=nn (fun hu=>k40 p28 p29 hu)
   let p31:=fun hu=>k310 hu p30
   let p32:=nn (fun hu=>k20 hu a0 p31)
   let p33:=fun hu=>k293 hu p32
   let p34:=fun hu=>k337 hu p5
   let p35:=nn (fun hu=>k14 p33 p34 hu)
   let p36:=fun hu=>k334 p35 hu
   let p37:=nn (fun hu=>k52 hu p27 p36)
   k350 p26 p37
  have k545:c 33 ≠ 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k203 hu a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k541 hu a0 a1
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k327 hu p5
   let p7:=fun hu=>k185 hu p5
   let p8:=fun hu=>k227 p5 hu
   let p9:=fun hu=>k316 hu a1
   let p10:=nn (fun hu=>k75 hu p8 p9)
   let p11:=fun hu=>k307 hu p10
   let p12:=nn (fun hu=>k544 hu a0 a1)
   let p13:=fun hu=>k348 p12 hu
   let p14:=nn (fun hu=>k48 hu p13 a0)
   let p15:=fun hu=>k81 p14 hu
   let p16:=fun hu=>k206 hu a1
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k211 p17 hu
   let p19:=nn (fun hu=>k62 p11 p18 hu)
   let p20:=fun hu=>k285 hu p19
   let p21:=nn (fun hu=>k44 hu p7 p20)
   let p22:=fun hu=>k299 p21 hu
   let p23:=fun hu=>k257 hu p14
   let p24:=fun hu=>k363 hu p23 p20 p18
   let p25:=nn (fun hu=>k68 p22 p24 hu)
   let p26:=fun hu=>k183 hu p25
   let p27:=nn (fun hu=>k6 hu p6 p26)
   let p28:=fun hu=>k350 p27 hu
   let p29:=fun hu=>k540 hu
   let p30:=fun hu=>k277 hu a1
   let p31:=nn (fun hu=>k43 hu p29 p30)
   let p32:=fun hu=>k241 p31 hu
   let p33:=fun hu=>k248 p25 hu
   let p34:=nn (fun hu=>k71 p32 hu p33)
   let p35:=fun hu=>k171 hu p34
   let p36:=fun hu=>k321 p31 hu
   let p37:=fun hu=>k102 p12 hu
   let p38:=nn (fun hu=>k54 p36 p37 hu)
   let p39:=fun hu=>k175 hu p38
   k52 p28 p35 p39
  have k546:c 49 = 0 → c 43 ≠ 0 → c 30 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 hu a0
   let p1:=nn (fun hu=>k28 p0 hu a3)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k299 hu a0
   let p4:=nn (fun hu=>k44 p3 a2 hu)
   let p5:=fun hu=>k285 p4 hu
   k62 a1 p2 p5
  have k547:c 49 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k194 hu a0
   let p1:=nn (fun hu=>k545 hu a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=nn (fun hu=>k28 hu p0 p2)
   let p4:=fun hu=>k96 p3 hu
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k540 hu
   let p7:=fun hu=>k277 hu a1
   let p8:=nn (fun hu=>k43 hu p6 p7)
   let p9:=fun hu=>k241 p8 hu
   let p10:=fun hu=>k247 a0 hu
   let p11:=nn (fun hu=>k71 p9 p10 hu)
   let p12:=fun hu=>k177 hu p11
   k32 p4 p5 p12
  have k548:c 49 = 0 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k203 hu a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k540 hu
   let p5:=fun hu=>k277 hu a1
   let p6:=nn (fun hu=>k43 hu p4 p5)
   let p7:=fun hu=>k193 hu a0
   let p8:=nn (fun hu=>k545 hu a1)
   let p9:=fun hu=>k259 hu p8
   let p10:=nn (fun hu=>k28 p7 hu p9)
   let p11:=fun hu=>k281 p10 hu
   let p12:=fun hu=>k206 hu a1
   let p13:=fun hu=>k415 p6 hu p11 p12
   let p14:=nn (fun hu=>k57 p3 hu p13)
   let p15:=fun hu=>k185 hu p14
   let p16:=nn (fun hu=>k546 a0 hu p15 p9)
   let p17:=fun hu=>k227 p14 hu
   let p18:=fun hu=>k316 hu a1
   let p19:=nn (fun hu=>k75 hu p17 p18)
   k307 p16 p19
  have k549:c 13 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k277 hu a1
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k548 hu a1
   let p5:=fun hu=>k547 hu a1
   let p6:=nn (fun hu=>k68 p4 p5 hu)
   let p7:=fun hu=>k248 p6 hu
   let p8:=nn (fun hu=>k71 p3 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k321 p2 hu
   let p11:=fun hu=>k102 a0 hu
   let p12:=nn (fun hu=>k54 p10 p11 hu)
   let p13:=fun hu=>k175 hu p12
   let p14:=nn (fun hu=>k52 hu p9 p13)
   let p15:=fun hu=>k350 hu p14
   let p16:=fun hu=>k183 hu p6
   let p17:=nn (fun hu=>k6 p15 hu p16)
   let p18:=fun hu=>k361 hu
   let p19:=fun hu=>k203 hu a1
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k162 hu p20
   let p22:=nn (fun hu=>k413 a0 p9 p10 hu)
   let p23:=fun hu=>k338 p22 hu
   let p24:=nn (fun hu=>k57 p21 hu p23)
   k327 p17 p24
  have k550:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k203 hu a0
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=nn (fun hu=>k545 hu a0)
   let p5:=fun hu=>k549 hu a0
   let p6:=fun hu=>k366 p4 p5 hu
   let p7:=nn (fun hu=>k57 p3 hu p6)
   let p8:=fun hu=>k327 hu p7
   let p9:=fun hu=>k548 hu a0
   let p10:=fun hu=>k547 hu a0
   let p11:=nn (fun hu=>k68 p9 p10 hu)
   let p12:=fun hu=>k183 hu p11
   let p13:=nn (fun hu=>k6 hu p8 p12)
   let p14:=fun hu=>k350 p13 hu
   let p15:=fun hu=>k540 hu
   let p16:=fun hu=>k277 hu a0
   let p17:=nn (fun hu=>k43 hu p15 p16)
   let p18:=fun hu=>k241 p17 hu
   let p19:=fun hu=>k248 p11 hu
   let p20:=nn (fun hu=>k71 p18 hu p19)
   let p21:=fun hu=>k171 hu p20
   let p22:=fun hu=>k349 hu p4
   let p23:=nn (fun hu=>k20 hu p5 p22)
   let p24:=fun hu=>k293 hu p23
   let p25:=fun hu=>k337 hu p7
   let p26:=nn (fun hu=>k14 p24 p25 hu)
   let p27:=fun hu=>k334 p26 hu
   k52 p14 p21 p27
  have k551:c 19 = 2 → c 29 = 0 → c 33 ≠ 0 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k48 a2 hu p0)
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k97 a0 hu
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k221 hu p4
   k542 p1 p5 a3 a4 a1
  have k552:c 37 = 2 → c 36 = 0 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k322 hu a0
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k550 hu
   let p5:=nn (fun hu=>k76 p3 hu p4)
   let p6:=fun hu=>k205 hu p5
   let p7:=fun hu=>k140 a0 hu
   let p8:=nn (fun hu=>k61 hu p6 p7)
   let p9:=fun hu=>k210 p8 hu
   let p10:=fun hu=>k185 hu a3
   let p11:=fun hu=>k103 hu a0
   let p12:=nn (fun hu=>k20 hu a2 p11)
   let p13:=fun hu=>k347 p12 hu
   let p14:=fun hu=>k551 hu p2 p13 a2 a3
   let p15:=fun hu=>k546 hu p9 p10 p14
   let p16:=fun hu=>k350 hu a1
   let p17:=fun hu=>k327 hu a3
   let p18:=nn (fun hu=>k6 p16 p17 hu)
   let p19:=fun hu=>k183 p18 hu
   let p20:=nn (fun hu=>k68 p15 hu p19)
   let p21:=fun hu=>k194 hu p20
   let p22:=nn (fun hu=>k28 hu p21 p14)
   let p23:=fun hu=>k96 p22 hu
   let p24:=fun hu=>k360 hu
   let p25:=fun hu=>k170 a1 hu
   let p26:=fun hu=>k247 p20 hu
   let p27:=nn (fun hu=>k71 p25 p26 hu)
   let p28:=fun hu=>k177 hu p27
   k32 p23 p24 p28
  have k553:c 49 = 1 → c 36 = 0 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k170 a1 hu
   let p2:=fun hu=>k247 a0 hu
   let p3:=nn (fun hu=>k71 p1 p2 hu)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k32 hu p0 p4)
   let p6:=fun hu=>k96 hu p5
   let p7:=fun hu=>k194 hu a0
   let p8:=fun hu=>k540 hu
   let p9:=fun hu=>k242 hu p3
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k332 hu a1
   let p12:=fun hu=>k337 hu a3
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k295 p13 hu
   let p15:=nn (fun hu=>k20 hu a2 p14)
   let p16:=fun hu=>k347 p15 hu
   let p17:=fun hu=>k551 hu p10 p16 a2 a3
   k28 p6 p7 p17
  have k554:c 19 ≠ 2 → c 49 = 0 → c 42 ≠ 1 → c 33 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 hu a1
   let p1:=nn (fun hu=>k28 p0 hu a0)
   let p2:=fun hu=>k258 p1 hu
   let p3:=nn (fun hu=>k48 a3 p2 hu)
   let p4:=nn (fun hu=>k546 a1 hu a4 a0)
   let p5:=fun hu=>k210 hu p4
   let p6:=nn (fun hu=>k61 p5 a2 hu)
   k83 p3 p6
  have k555:c 36 = 0 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k553 hu a0 a1 a2
   let p2:=fun hu=>k350 hu a0
   let p3:=fun hu=>k327 hu a2
   let p4:=nn (fun hu=>k6 p2 p3 hu)
   let p5:=fun hu=>k183 p4 hu
   let p6:=nn (fun hu=>k68 hu p1 p5)
   let p7:=fun hu=>k173 a0 hu
   let p8:=fun hu=>k552 hu a0 a1 a2
   let p9:=nn (fun hu=>k54 p7 hu p8)
   let p10:=fun hu=>k139 p9 hu
   let p11:=fun hu=>k332 hu a0
   let p12:=fun hu=>k337 hu a2
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k295 p13 hu
   let p15:=nn (fun hu=>k20 hu a1 p14)
   let p16:=fun hu=>k347 p15 hu
   let p17:=fun hu=>k185 hu a2
   let p18:=nn (fun hu=>k554 hu p6 p10 p16 p17)
   let p19:=fun hu=>k97 p18 hu
   let p20:=nn (fun hu=>k32 hu p0 p19)
   let p21:=fun hu=>k221 hu p20
   let p22:=fun hu=>k259 p18 hu
   let p23:=nn (fun hu=>k48 p16 hu p22)
   let p24:=fun hu=>k244 hu p23
   let p25:=fun hu=>k309 p15 hu
   let p26:=fun hu=>k252 hu a2
   let p27:=nn (fun hu=>k40 p25 p26 hu)
   let p28:=fun hu=>k271 hu p27
   k7 p21 p24 p28
  have k556:c 49 = 0 → c 36 = 1 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k246 a0 hu
   let p2:=fun hu=>k171 a1 hu
   let p3:=nn (fun hu=>k71 p1 p2 hu)
   let p4:=fun hu=>k242 hu p3
   let p5:=nn (fun hu=>k43 hu p0 p4)
   let p6:=fun hu=>k276 p5 hu
   let p7:=fun hu=>k548 a0 hu
   let p8:=nn (fun hu=>k76 p6 hu p7)
   let p9:=fun hu=>k205 hu p8
   let p10:=fun hu=>k321 p5 hu
   let p11:=fun hu=>k174 a1 hu
   let p12:=nn (fun hu=>k54 p10 p11 hu)
   let p13:=fun hu=>k140 p12 hu
   let p14:=nn (fun hu=>k61 hu p9 p13)
   let p15:=fun hu=>k210 p14 hu
   let p16:=fun hu=>k185 hu a3
   let p17:=nn (fun hu=>k546 a0 p15 p16 hu)
   let p18:=fun hu=>k81 hu p14
   k551 p17 p5 p18 a2 a3
  have k557:c 51 = 2 → c 19 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k177 hu a0
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k248 hu a0
   let p5:=nn (fun hu=>k68 a2 hu p4)
   let p6:=fun hu=>k194 hu p5
   k28 p3 p6 a1
  have k558:c 19 ≠ 2 → c 36 = 1 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k227 a3 hu
   let p1:=fun hu=>k185 hu a3
   let p2:=fun hu=>k556 hu a1 a2 a3
   let p3:=fun hu=>k252 hu a3
   let p4:=fun hu=>k174 a1 hu
   let p5:=fun hu=>k171 a1 hu
   let p6:=fun hu=>k557 hu a0 p2
   let p7:=nn (fun hu=>k71 hu p5 p6)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k540 hu
   let p10:=nn (fun hu=>k43 p8 p9 hu)
   let p11:=fun hu=>k322 p10 hu
   let p12:=nn (fun hu=>k54 hu p4 p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k20 p13 a2 hu)
   let p15:=fun hu=>k310 p14 hu
   let p16:=nn (fun hu=>k40 hu p3 p15)
   let p17:=fun hu=>k269 hu p16
   let p18:=fun hu=>k367 hu a0 p17
   let p19:=fun hu=>k349 p14 hu
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k257 hu p20
   let p22:=nn (fun hu=>k28 p21 hu a0)
   let p23:=fun hu=>k194 p22 hu
   let p24:=nn (fun hu=>k68 p2 p23 hu)
   let p25:=fun hu=>k301 hu p24
   let p26:=nn (fun hu=>k44 hu p1 p25)
   let p27:=fun hu=>k283 p26 hu
   let p28:=fun hu=>k281 p22 hu
   let p29:=nn (fun hu=>k62 p27 p28 hu)
   let p30:=fun hu=>k308 p29 hu
   let p31:=nn (fun hu=>k75 hu p0 p30)
   let p32:=fun hu=>k314 p31 hu
   let p33:=fun hu=>k138 p12 hu
   let p34:=fun hu=>k212 hu p29
   let p35:=nn (fun hu=>k61 p33 hu p34)
   let p36:=fun hu=>k205 p35 hu
   let p37:=fun hu=>k550 hu
   k76 p32 p36 p37
  have k559:c 36 = 1 → c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k558 hu a0 a1 a2)
   let p1:=fun hu=>k540 hu
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k97 p0 hu
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k171 a0 hu
   let p7:=nn (fun hu=>k71 p5 p6 hu)
   let p8:=fun hu=>k242 hu p7
   let p9:=nn (fun hu=>k43 hu p1 p8)
   let p10:=nn (fun hu=>k551 p0 p9 hu a1 a2)
   let p11:=fun hu=>k347 hu p10
   let p12:=fun hu=>k321 p9 hu
   let p13:=fun hu=>k174 a0 hu
   let p14:=nn (fun hu=>k54 p12 p13 hu)
   let p15:=fun hu=>k103 hu p14
   k20 p11 a1 p15
  have k560:c 19 = 2 → c 49 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k97 a0 hu
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k176 p2 hu
   let p4:=fun hu=>k195 a0 hu
   let p5:=nn (fun hu=>k68 a1 hu p4)
   let p6:=fun hu=>k247 p5 hu
   k71 p3 p6 a2
  have k561:c 13 ≠ 1 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k227 a1 hu
   let p1:=fun hu=>k185 hu a1
   let p2:=fun hu=>k327 hu a1
   let p3:=fun hu=>k555 hu a0 a1
   let p4:=fun hu=>k559 hu a0 a1
   let p5:=nn (fun hu=>k52 p3 p4 hu)
   let p6:=fun hu=>k352 hu p5
   let p7:=nn (fun hu=>k6 hu p2 p6)
   let p8:=fun hu=>k181 p7 hu
   let p9:=fun hu=>k172 p5 hu
   let p10:=fun hu=>k560 hu p8 p9
   let p11:=fun hu=>k252 hu a1
   let p12:=fun hu=>k337 hu a1
   let p13:=fun hu=>k334 hu p5
   let p14:=nn (fun hu=>k14 hu p12 p13)
   let p15:=fun hu=>k293 p14 hu
   let p16:=nn (fun hu=>k20 p15 a0 hu)
   let p17:=fun hu=>k310 p16 hu
   let p18:=nn (fun hu=>k40 hu p11 p17)
   let p19:=fun hu=>k269 hu p18
   let p20:=fun hu=>k367 hu p10 p19
   let p21:=fun hu=>k349 p16 hu
   let p22:=nn (fun hu=>k48 hu p20 p21)
   let p23:=fun hu=>k257 hu p22
   let p24:=nn (fun hu=>k28 p23 hu p10)
   let p25:=fun hu=>k194 p24 hu
   let p26:=nn (fun hu=>k68 p8 p25 hu)
   let p27:=fun hu=>k301 hu p26
   let p28:=nn (fun hu=>k44 hu p1 p27)
   let p29:=fun hu=>k283 p28 hu
   let p30:=fun hu=>k281 p24 hu
   let p31:=nn (fun hu=>k62 p29 p30 hu)
   let p32:=fun hu=>k308 p31 hu
   let p33:=nn (fun hu=>k75 hu p0 p32)
   let p34:=fun hu=>k314 p33 hu
   let p35:=fun hu=>k81 p22 hu
   let p36:=fun hu=>k212 hu p31
   let p37:=nn (fun hu=>k61 p35 hu p36)
   let p38:=fun hu=>k205 p37 hu
   let p39:=fun hu=>k550 hu
   k76 p34 p38 p39
  have k562:c 43 = 2 → c 42 ≠ 0 → c 55 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=nn (fun hu=>k75 hu a2 p0)
   let p2:=fun hu=>k314 p1 hu
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k61 a1 hu p3)
   let p5:=fun hu=>k205 p4 hu
   let p6:=fun hu=>k550 hu
   k76 p2 p5 p6
  have k563:c 43 = 1 → c 42 ≠ 0 → c 19 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k257 p1 hu
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k61 a1 p3 hu)
   let p5:=fun hu=>k83 hu p4
   k48 p2 a3 p5
  have k564:c 36 = 2 → c 19 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu a2
   let p1:=fun hu=>k352 hu a0
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k561 hu a2)
   let p5:=fun hu=>k53 hu a0
   let p6:=fun hu=>k334 hu a0
   let p7:=nn (fun hu=>k413 p4 p5 hu p6)
   let p8:=fun hu=>k138 p7 hu
   let p9:=fun hu=>k348 p4 hu
   let p10:=fun hu=>k563 hu p8 a1 p9
   let p11:=fun hu=>k227 a2 hu
   let p12:=fun hu=>k562 hu p8 p11
   let p13:=nn (fun hu=>k62 hu p10 p12)
   let p14:=fun hu=>k280 hu p13
   let p15:=nn (fun hu=>k28 p14 hu a1)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k283 hu p13
   let p18:=fun hu=>k185 hu a2
   let p19:=nn (fun hu=>k44 p17 p18 hu)
   let p20:=fun hu=>k301 p19 hu
   k68 p3 p16 p20
  have k565:c 43 = 0 → c 51 ≠ 2 → c 19 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k280 hu a0
   let p2:=nn (fun hu=>k28 p1 hu a2)
   let p3:=fun hu=>k194 p2 hu
   let p4:=fun hu=>k283 hu a0
   let p5:=fun hu=>k185 hu a3
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k301 p6 hu
   let p8:=nn (fun hu=>k68 hu p3 p7)
   let p9:=fun hu=>k246 p8 hu
   let p10:=nn (fun hu=>k71 p9 hu a1)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k564 hu a2 a3
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=nn (fun hu=>k561 hu a3)
   let p16:=fun hu=>k102 p15 hu
   let p17:=nn (fun hu=>k54 p14 p16 hu)
   let p18:=fun hu=>k322 hu p17
   let p19:=nn (fun hu=>k43 hu p0 p18)
   let p20:=fun hu=>k276 p19 hu
   let p21:=fun hu=>k210 hu a0
   let p22:=fun hu=>k140 p17 hu
   let p23:=nn (fun hu=>k61 p21 hu p22)
   let p24:=fun hu=>k205 p23 hu
   let p25:=fun hu=>k550 hu
   k76 p20 p24 p25
  have k566:c 42 ≠ 0 → c 43 ≠ 0 → c 19 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k227 a3 hu
   let p1:=fun hu=>k562 hu a0 p0
   let p2:=nn (fun hu=>k62 a1 hu p1)
   let p3:=nn (fun hu=>k561 hu a3)
   let p4:=fun hu=>k348 p3 hu
   k563 p2 a0 a2 p4
  have k567:c 51 ≠ 2 → c 19 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k565 hu a0 a1 a2
   let p2:=nn (fun hu=>k566 hu p1 a1 a2)
   let p3:=fun hu=>k138 hu p2
   let p4:=nn (fun hu=>k561 hu a2)
   let p5:=fun hu=>k102 p4 hu
   let p6:=nn (fun hu=>k54 p3 p5 hu)
   let p7:=fun hu=>k322 hu p6
   let p8:=nn (fun hu=>k43 hu p0 p7)
   let p9:=fun hu=>k241 p8 hu
   let p10:=nn (fun hu=>k71 p9 hu a0)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k564 hu a1 a2
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k350 hu p13
   let p15:=fun hu=>k327 hu a2
   let p16:=fun hu=>k185 hu a2
   let p17:=fun hu=>k546 hu p1 p16 a1
   let p18:=fun hu=>k247 hu p10
   let p19:=nn (fun hu=>k68 p17 p18 hu)
   let p20:=fun hu=>k183 hu p19
   k6 p14 p15 p20
  have k568:c 19 ≠ 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k567 hu a0 a1)
   let p1:=nn (fun hu=>k557 p0 a0 hu)
   let p2:=fun hu=>k185 hu a1
   let p3:=nn (fun hu=>k546 p1 hu p2 a0)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k540 hu
   let p6:=fun hu=>k242 hu p0
   let p7:=nn (fun hu=>k43 hu p5 p6)
   let p8:=fun hu=>k276 p7 hu
   let p9:=fun hu=>k550 hu
   let p10:=nn (fun hu=>k76 p8 hu p9)
   let p11:=fun hu=>k205 hu p10
   let p12:=fun hu=>k321 p7 hu
   let p13:=nn (fun hu=>k561 hu a1)
   let p14:=fun hu=>k102 p13 hu
   let p15:=nn (fun hu=>k54 p12 p14 hu)
   let p16:=fun hu=>k140 p15 hu
   k61 p4 p11 p16
  have k569:c 29 = 0 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k561 hu a1)
   let p1:=fun hu=>k348 p0 hu
   let p2:=nn (fun hu=>k568 hu a1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k48 hu p1 p3)
   let p5:=fun hu=>k81 p4 hu
   let p6:=fun hu=>k276 a0 hu
   let p7:=fun hu=>k550 hu
   let p8:=nn (fun hu=>k76 p6 hu p7)
   let p9:=fun hu=>k205 hu p8
   let p10:=fun hu=>k321 a0 hu
   let p11:=fun hu=>k102 p0 hu
   let p12:=nn (fun hu=>k54 p10 p11 hu)
   let p13:=fun hu=>k140 p12 hu
   k61 p5 p9 p13
  have k570:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k561 hu a0)
   let p1:=fun hu=>k102 p0 hu
   let p2:=fun hu=>k569 hu a0
   let p3:=fun hu=>k540 hu
   let p4:=nn (fun hu=>k43 p2 p3 hu)
   let p5:=fun hu=>k322 p4 hu
   let p6:=nn (fun hu=>k54 hu p1 p5)
   let p7:=fun hu=>k173 hu p6
   let p8:=fun hu=>k360 hu
   let p9:=nn (fun hu=>k568 hu a0)
   let p10:=fun hu=>k97 p9 hu
   let p11:=nn (fun hu=>k32 hu p8 p10)
   let p12:=fun hu=>k176 p11 hu
   let p13:=fun hu=>k242 p4 hu
   let p14:=nn (fun hu=>k71 p12 hu p13)
   let p15:=fun hu=>k171 hu p14
   let p16:=nn (fun hu=>k560 p9 hu p13)
   let p17:=fun hu=>k181 hu p16
   let p18:=fun hu=>k327 hu a0
   let p19:=nn (fun hu=>k6 p17 p18 hu)
   let p20:=fun hu=>k352 p19 hu
   k52 p7 p15 p20
  have k571:c 19 = 2 → c 39 = 0 → c 37 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu a1
   let p1:=fun hu=>k173 hu a2
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k97 a0 hu
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k321 hu a2
   let p7:=fun hu=>k540 hu
   let p8:=nn (fun hu=>k43 p6 p7 hu)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k71 p5 hu p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=nn (fun hu=>k52 p1 p11 hu)
   let p13:=fun hu=>k334 hu p12
   let p14:=nn (fun hu=>k14 p0 hu p13)
   let p15:=fun hu=>k101 hu a2
   let p16:=fun hu=>k251 hu a1
   let p17:=fun hu=>k221 hu p4
   let p18:=fun hu=>k213 a1 hu
   let p19:=fun hu=>k353 hu
   let p20:=nn (fun hu=>k67 p18 p19 hu)
   let p21:=fun hu=>k142 hu p20
   let p22:=nn (fun hu=>k7 p17 hu p21)
   let p23:=fun hu=>k270 p22 hu
   let p24:=nn (fun hu=>k40 p16 p23 hu)
   let p25:=fun hu=>k310 hu p24
   let p26:=nn (fun hu=>k20 p15 hu p25)
   k294 p14 p26
  have k572:c 43 = 0 → c 55 ≠ 1 → c 33 ≠ 2 → c 37 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a3
   let p1:=fun hu=>k570 hu
   let p2:=fun hu=>k307 a0 hu
   let p3:=nn (fun hu=>k75 p2 a1 hu)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k57 hu p1 p4)
   let p6:=fun hu=>k336 hu p5
   let p7:=fun hu=>k101 hu a3
   let p8:=fun hu=>k251 hu p5
   let p9:=fun hu=>k280 hu a0
   let p10:=fun hu=>k571 hu p5 a3
   let p11:=nn (fun hu=>k28 p9 hu p10)
   let p12:=fun hu=>k258 p11 hu
   let p13:=nn (fun hu=>k48 hu p12 a2)
   let p14:=fun hu=>k243 hu p13
   let p15:=fun hu=>k213 p5 hu
   let p16:=fun hu=>k353 hu
   let p17:=nn (fun hu=>k67 p15 p16 hu)
   let p18:=fun hu=>k142 hu p17
   let p19:=nn (fun hu=>k7 p14 hu p18)
   let p20:=fun hu=>k270 p19 hu
   let p21:=nn (fun hu=>k40 p8 p20 hu)
   let p22:=fun hu=>k310 hu p21
   let p23:=nn (fun hu=>k20 p7 hu p22)
   let p24:=fun hu=>k294 hu p23
   let p25:=nn (fun hu=>k14 p6 p24 hu)
   let p26:=fun hu=>k334 p25 hu
   let p27:=nn (fun hu=>k52 p0 hu p26)
   let p28:=fun hu=>k171 p27 hu
   let p29:=fun hu=>k321 hu a3
   let p30:=fun hu=>k540 hu
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k242 p31 hu
   let p33:=nn (fun hu=>k71 hu p28 p32)
   let p34:=fun hu=>k246 hu p33
   let p35:=fun hu=>k194 p11 hu
   let p36:=fun hu=>k326 hu p5
   let p37:=fun hu=>k351 hu p27
   let p38:=nn (fun hu=>k6 p36 p37 hu)
   let p39:=fun hu=>k183 p38 hu
   k68 p34 p35 p39
  have k573:c 19 ≠ 2 → c 43 = 1 → c 43 ≠ 0 → c 37 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k568 a0 hu
   let p1:=nn (fun hu=>k563 a1 a4 a0 hu)
   let p2:=nn (fun hu=>k367 p1 a0 hu)
   let p3:=fun hu=>k141 p2 hu
   let p4:=fun hu=>k353 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k214 hu p5
   let p7:=nn (fun hu=>k57 hu p0 p6)
   let p8:=fun hu=>k326 hu p7
   let p9:=fun hu=>k284 hu a1
   let p10:=fun hu=>k546 hu a2 p9 a0
   let p11:=fun hu=>k184 hu p7
   let p12:=nn (fun hu=>k44 p11 p9 hu)
   let p13:=fun hu=>k301 p12 hu
   let p14:=nn (fun hu=>k68 p10 hu p13)
   let p15:=fun hu=>k182 hu p14
   let p16:=fun hu=>k173 hu a3
   let p17:=fun hu=>k336 hu p7
   let p18:=fun hu=>k101 hu a3
   let p19:=fun hu=>k348 hu p1
   let p20:=nn (fun hu=>k20 p18 p19 hu)
   let p21:=fun hu=>k295 hu p20
   let p22:=nn (fun hu=>k14 p17 hu p21)
   let p23:=fun hu=>k333 p22 hu
   let p24:=nn (fun hu=>k52 p16 p23 hu)
   let p25:=fun hu=>k352 hu p24
   k6 p8 p15 p25
  have k574:c 43 ≠ 0 → c 43 ≠ 2 → c 37 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k62 a0 hu a1)
   let p1:=nn (fun hu=>k573 hu p0 a0 a2 a3)
   let p2:=fun hu=>k321 hu a2
   let p3:=fun hu=>k540 hu
   let p4:=nn (fun hu=>k43 p2 p3 hu)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k560 p1 hu p5)
   let p7:=fun hu=>k299 hu p6
   let p8:=fun hu=>k284 hu p0
   let p9:=fun hu=>k571 p1 hu a2
   let p10:=fun hu=>k570 hu
   let p11:=nn (fun hu=>k57 p9 p10 hu)
   let p12:=fun hu=>k186 hu p11
   k44 p7 p8 p12
  have k575:c 42 = 2 → c 37 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k173 hu a1
   let p1:=fun hu=>k570 hu
   let p2:=fun hu=>k212 a0 hu
   let p3:=nn (fun hu=>k574 hu p2 a1 a2)
   let p4:=fun hu=>k83 hu a0
   let p5:=nn (fun hu=>k572 p3 hu p4 a1)
   let p6:=fun hu=>k315 p5 hu
   let p7:=fun hu=>k206 a0 hu
   let p8:=nn (fun hu=>k76 hu p6 p7)
   let p9:=fun hu=>k202 hu p8
   let p10:=fun hu=>k361 hu
   let p11:=nn (fun hu=>k65 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k57 hu p1 p12)
   let p14:=fun hu=>k336 hu p13
   let p15:=fun hu=>k101 hu a1
   let p16:=fun hu=>k251 hu p13
   let p17:=fun hu=>k280 hu p3
   let p18:=fun hu=>k571 hu p13 a1
   let p19:=nn (fun hu=>k28 p17 hu p18)
   let p20:=fun hu=>k258 p19 hu
   let p21:=nn (fun hu=>k48 hu p20 p4)
   let p22:=fun hu=>k243 hu p21
   let p23:=fun hu=>k213 p13 hu
   let p24:=fun hu=>k353 hu
   let p25:=nn (fun hu=>k67 p23 p24 hu)
   let p26:=fun hu=>k142 hu p25
   let p27:=nn (fun hu=>k7 p22 hu p26)
   let p28:=fun hu=>k270 p27 hu
   let p29:=nn (fun hu=>k40 p16 p28 hu)
   let p30:=fun hu=>k310 hu p29
   let p31:=nn (fun hu=>k20 p15 hu p30)
   let p32:=fun hu=>k294 hu p31
   let p33:=nn (fun hu=>k14 p14 p32 hu)
   let p34:=fun hu=>k334 p33 hu
   let p35:=nn (fun hu=>k52 p0 hu p34)
   let p36:=fun hu=>k171 p35 hu
   let p37:=fun hu=>k321 hu a1
   let p38:=fun hu=>k540 hu
   let p39:=nn (fun hu=>k43 p37 p38 hu)
   let p40:=fun hu=>k242 p39 hu
   let p41:=nn (fun hu=>k71 hu p36 p40)
   let p42:=fun hu=>k246 hu p41
   let p43:=fun hu=>k194 p19 hu
   let p44:=fun hu=>k326 hu p13
   let p45:=fun hu=>k351 hu p35
   let p46:=nn (fun hu=>k6 p44 p45 hu)
   let p47:=fun hu=>k183 p46 hu
   k68 p42 p43 p47
  have k576:c 13 = 2 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k82 hu a1
   let p1:=fun hu=>k349 a0 hu
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k21 hu a0
   let p5:=fun hu=>k561 p4 hu
   let p6:=fun hu=>k205 a1 hu
   let p7:=fun hu=>k545 p1 hu
   let p8:=nn (fun hu=>k76 hu p6 p7)
   let p9:=fun hu=>k202 hu p8
   let p10:=fun hu=>k361 hu
   let p11:=nn (fun hu=>k65 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k57 hu p5 p12)
   let p14:=fun hu=>k251 hu p13
   let p15:=fun hu=>k310 a0 hu
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k270 hu p16
   let p18:=fun hu=>k213 p13 hu
   let p19:=fun hu=>k353 hu
   let p20:=nn (fun hu=>k67 p18 p19 hu)
   let p21:=fun hu=>k142 hu p20
   k7 p3 p17 p21
  have k577:c 49 = 1 → c 19 ≠ 2 → c 30 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k300 hu a0
   let p4:=nn (fun hu=>k44 a2 p3 hu)
   let p5:=fun hu=>k285 p4 hu
   k62 p2 a3 p5
  have k578:c 37 = 0 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k570 hu
   let p2:=fun hu=>k575 hu a0 a1
   let p3:=nn (fun hu=>k61 a1 hu p2)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k550 hu
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k202 hu p6
   let p8:=fun hu=>k361 hu
   let p9:=nn (fun hu=>k65 p7 p8 hu)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k57 hu p1 p10)
   let p12:=fun hu=>k336 hu p11
   let p13:=fun hu=>k101 hu a0
   let p14:=fun hu=>k576 hu p3
   let p15:=nn (fun hu=>k20 p13 hu p14)
   let p16:=fun hu=>k294 hu p15
   let p17:=nn (fun hu=>k14 p12 p16 hu)
   let p18:=fun hu=>k334 p17 hu
   let p19:=nn (fun hu=>k52 p0 hu p18)
   let p20:=fun hu=>k171 p19 hu
   let p21:=fun hu=>k321 hu a0
   let p22:=fun hu=>k540 hu
   let p23:=nn (fun hu=>k43 p21 p22 hu)
   let p24:=fun hu=>k242 p23 hu
   let p25:=nn (fun hu=>k71 hu p20 p24)
   let p26:=fun hu=>k246 hu p25
   let p27:=fun hu=>k571 hu p11 a0
   let p28:=fun hu=>k184 hu p11
   let p29:=fun hu=>k211 p3 hu
   let p30:=fun hu=>k577 hu p27 p28 p29
   let p31:=fun hu=>k326 hu p11
   let p32:=fun hu=>k351 hu p19
   let p33:=nn (fun hu=>k6 p31 p32 hu)
   let p34:=fun hu=>k183 p33 hu
   k68 p26 p30 p34
  have k579:c 42 = 1 → c 37 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=fun hu=>k550 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k276 hu p2
   let p4:=fun hu=>k540 hu
   let p5:=fun hu=>k139 hu a0
   let p6:=nn (fun hu=>k54 a1 p5 hu)
   let p7:=fun hu=>k322 hu p6
   k43 p3 p4 p7
  have k580:c 33 = 0 → c 39 = 0 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu a0
   let p1:=fun hu=>k213 a1 hu
   let p2:=fun hu=>k353 hu
   let p3:=nn (fun hu=>k67 p1 p2 hu)
   let p4:=fun hu=>k142 hu p3
   let p5:=nn (fun hu=>k7 p0 hu p4)
   let p6:=fun hu=>k251 hu a1
   let p7:=fun hu=>k347 hu a0
   let p8:=nn (fun hu=>k20 p7 a2 hu)
   let p9:=fun hu=>k310 p8 hu
   let p10:=nn (fun hu=>k40 p6 hu p9)
   k270 p5 p10
  have k581:c 49 = 1 → c 56 = 0 → c 36 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k570 hu
   let p1:=fun hu=>k202 hu a1
   let p2:=fun hu=>k361 hu
   let p3:=nn (fun hu=>k65 p1 p2 hu)
   let p4:=fun hu=>k163 hu p3
   let p5:=nn (fun hu=>k57 hu p0 p4)
   let p6:=fun hu=>k326 hu p5
   let p7:=fun hu=>k182 hu a0
   let p8:=nn (fun hu=>k6 p6 p7 hu)
   let p9:=fun hu=>k247 a0 hu
   let p10:=fun hu=>k276 hu a1
   let p11:=fun hu=>k540 hu
   let p12:=nn (fun hu=>k43 p10 p11 hu)
   let p13:=fun hu=>k242 p12 hu
   let p14:=nn (fun hu=>k71 hu p9 p13)
   let p15:=fun hu=>k170 hu p14
   let p16:=nn (fun hu=>k52 p15 a2 hu)
   k352 p8 p16
  have k582:c 19 ≠ 2 → c 56 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k568 a0 hu
   let p1:=fun hu=>k202 hu a1
   let p2:=fun hu=>k361 hu
   let p3:=nn (fun hu=>k65 p1 p2 hu)
   let p4:=fun hu=>k163 hu p3
   let p5:=nn (fun hu=>k57 hu p0 p4)
   let p6:=fun hu=>k184 hu p5
   let p7:=fun hu=>k578 hu a2
   let p8:=fun hu=>k579 hu p7
   let p9:=nn (fun hu=>k61 a2 p8 hu)
   let p10:=fun hu=>k140 hu p9
   let p11:=nn (fun hu=>k54 p7 hu p10)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k580 hu p5 p12
   let p14:=fun hu=>k83 hu p9
   let p15:=nn (fun hu=>k48 p13 hu p14)
   let p16:=fun hu=>k258 hu p15
   let p17:=nn (fun hu=>k28 hu p16 a0)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k212 p9 hu
   let p20:=nn (fun hu=>k62 p18 hu p19)
   let p21:=fun hu=>k284 hu p20
   let p22:=fun hu=>k193 p17 hu
   let p23:=fun hu=>k174 hu p11
   let p24:=fun hu=>k581 hu a1 p23
   let p25:=nn (fun hu=>k68 p22 p24 hu)
   let p26:=fun hu=>k301 hu p25
   k44 p6 p21 p26
  have k583:c 56 = 0 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k360 hu
   let p1:=nn (fun hu=>k582 hu a0 a1)
   let p2:=fun hu=>k97 p1 hu
   let p3:=nn (fun hu=>k32 hu p0 p2)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k570 hu
   let p6:=fun hu=>k202 hu a0
   let p7:=fun hu=>k361 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k163 hu p8
   let p10:=nn (fun hu=>k57 hu p5 p9)
   let p11:=fun hu=>k578 hu a1
   let p12:=fun hu=>k579 hu p11
   let p13:=nn (fun hu=>k61 a1 p12 hu)
   let p14:=fun hu=>k140 hu p13
   let p15:=nn (fun hu=>k54 p11 hu p14)
   let p16:=fun hu=>k102 hu p15
   let p17:=fun hu=>k580 hu p10 p16
   let p18:=fun hu=>k83 hu p13
   let p19:=nn (fun hu=>k48 p17 hu p18)
   let p20:=fun hu=>k244 hu p19
   let p21:=fun hu=>k213 p10 hu
   let p22:=fun hu=>k353 hu
   let p23:=nn (fun hu=>k67 p21 p22 hu)
   let p24:=fun hu=>k142 hu p23
   k7 p4 p20 p24
  have k584:c 19 = 2 → c 3 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k583 hu a2
   let p1:=fun hu=>k259 a0 hu
   let p2:=fun hu=>k545 p1 hu
   let p3:=nn (fun hu=>k76 p0 hu p2)
   let p4:=fun hu=>k315 hu p3
   let p5:=fun hu=>k353 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k97 a0 hu
   let p8:=nn (fun hu=>k32 hu p6 p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=nn (fun hu=>k7 p9 a1 hu)
   let p11:=fun hu=>k142 p10 hu
   let p12:=nn (fun hu=>k67 hu p5 p11)
   let p13:=fun hu=>k213 hu p12
   let p14:=fun hu=>k570 hu
   let p15:=nn (fun hu=>k57 p13 p14 hu)
   let p16:=fun hu=>k228 p15 hu
   let p17:=nn (fun hu=>k75 hu p4 p16)
   let p18:=fun hu=>k307 hu p17
   let p19:=fun hu=>k282 a0 hu
   let p20:=nn (fun hu=>k62 p18 hu p19)
   let p21:=fun hu=>k284 hu p20
   let p22:=fun hu=>k186 hu p15
   let p23:=nn (fun hu=>k44 hu p21 p22)
   let p24:=fun hu=>k299 p23 hu
   let p25:=fun hu=>k195 a0 hu
   let p26:=nn (fun hu=>k68 p24 hu p25)
   let p27:=fun hu=>k182 hu p26
   let p28:=fun hu=>k328 hu p15
   let p29:=nn (fun hu=>k6 hu p27 p28)
   let p30:=fun hu=>k578 hu a2
   let p31:=fun hu=>k579 hu p30
   let p32:=nn (fun hu=>k61 a2 p31 hu)
   let p33:=fun hu=>k140 hu p32
   let p34:=nn (fun hu=>k54 p30 hu p33)
   let p35:=fun hu=>k174 hu p34
   let p36:=nn (fun hu=>k560 a0 p24 hu)
   let p37:=fun hu=>k172 hu p36
   let p38:=nn (fun hu=>k52 hu p35 p37)
   k350 p29 p38
  have k585:c 33 = 1 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k258 hu a0
   let p1:=fun hu=>k244 hu a0
   let p2:=fun hu=>k584 hu p1 a1
   let p3:=nn (fun hu=>k28 hu p0 p2)
   let p4:=fun hu=>k193 p3 hu
   let p5:=fun hu=>k348 hu a0
   let p6:=fun hu=>k561 p5 hu
   let p7:=nn (fun hu=>k367 a0 p2 hu)
   let p8:=fun hu=>k141 p7 hu
   let p9:=fun hu=>k353 hu
   let p10:=nn (fun hu=>k67 p8 p9 hu)
   let p11:=fun hu=>k214 hu p10
   let p12:=nn (fun hu=>k57 hu p6 p11)
   let p13:=fun hu=>k184 hu p12
   let p14:=fun hu=>k280 p3 hu
   let p15:=fun hu=>k82 a0 hu
   let p16:=nn (fun hu=>k61 a1 p15 hu)
   let p17:=fun hu=>k212 p16 hu
   let p18:=nn (fun hu=>k62 p14 hu p17)
   let p19:=fun hu=>k284 hu p18
   let p20:=nn (fun hu=>k44 p13 p19 hu)
   let p21:=fun hu=>k301 p20 hu
   let p22:=nn (fun hu=>k68 p4 hu p21)
   let p23:=fun hu=>k247 p22 hu
   let p24:=fun hu=>k557 hu p2 p4
   let p25:=nn (fun hu=>k71 hu p23 p24)
   let p26:=fun hu=>k170 hu p25
   let p27:=fun hu=>k578 hu a1
   let p28:=fun hu=>k140 hu p16
   let p29:=nn (fun hu=>k54 p27 hu p28)
   let p30:=fun hu=>k174 hu p29
   let p31:=fun hu=>k326 hu p12
   let p32:=fun hu=>k182 hu p22
   let p33:=nn (fun hu=>k6 p31 p32 hu)
   let p34:=fun hu=>k352 p33 hu
   k52 p26 p30 p34
  have k586:c 42 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k583 hu a0
   let p1:=fun hu=>k550 hu
   let p2:=nn (fun hu=>k76 p0 hu p1)
   let p3:=fun hu=>k315 hu p2
   let p4:=fun hu=>k585 hu a0
   let p5:=fun hu=>k578 hu a0
   let p6:=fun hu=>k579 hu p5
   let p7:=nn (fun hu=>k61 a0 p6 hu)
   let p8:=fun hu=>k83 hu p7
   let p9:=nn (fun hu=>k48 hu p4 p8)
   let p10:=fun hu=>k140 hu p7
   let p11:=nn (fun hu=>k54 p5 hu p10)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k580 p9 hu p12
   let p14:=fun hu=>k570 hu
   let p15:=nn (fun hu=>k57 p13 p14 hu)
   let p16:=fun hu=>k228 p15 hu
   let p17:=nn (fun hu=>k75 hu p3 p16)
   let p18:=fun hu=>k307 hu p17
   let p19:=fun hu=>k212 p7 hu
   let p20:=nn (fun hu=>k62 p18 hu p19)
   let p21:=fun hu=>k284 hu p20
   let p22:=fun hu=>k186 hu p15
   let p23:=nn (fun hu=>k44 hu p21 p22)
   let p24:=fun hu=>k299 p23 hu
   let p25:=nn (fun hu=>k563 p20 a0 hu p4)
   let p26:=fun hu=>k195 p25 hu
   let p27:=nn (fun hu=>k68 p24 hu p26)
   let p28:=fun hu=>k182 hu p27
   let p29:=fun hu=>k328 hu p15
   let p30:=nn (fun hu=>k6 hu p28 p29)
   let p31:=fun hu=>k174 hu p11
   let p32:=nn (fun hu=>k560 p25 p24 hu)
   let p33:=fun hu=>k172 hu p32
   let p34:=nn (fun hu=>k52 hu p31 p33)
   k350 p30 p34
  have k587:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k81 a0 hu
   k586 p0
  have k588:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k138 a0 hu
   k578 a0 p0
  have k589:c 56 = 0 → False :=fun a0=>
   let p0:=fun hu=>k204 hu a0
   k583 a0 p0
  have k590:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k210 hu a0
   k586 p0
  have k591:c 56 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k589 hu
   let p1:=fun hu=>k550 hu
   k76 p0 a0 p1
  have k592:c 55 = 1 → False :=fun a0=>
   let p0:=fun hu=>k315 a0 hu
   k591 p0
  have k593:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k590 hu
   let p1:=fun hu=>k282 a0 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k284 hu p2
   let p4:=fun hu=>k353 hu
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k97 a0 hu
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k221 hu p7
   let p9:=fun hu=>k587 hu
   let p10:=fun hu=>k259 a0 hu
   let p11:=nn (fun hu=>k48 p9 hu p10)
   let p12:=fun hu=>k244 hu p11
   let p13:=nn (fun hu=>k7 p8 p12 hu)
   let p14:=fun hu=>k142 p13 hu
   let p15:=nn (fun hu=>k67 hu p4 p14)
   let p16:=fun hu=>k213 hu p15
   let p17:=fun hu=>k570 hu
   let p18:=nn (fun hu=>k57 p16 p17 hu)
   let p19:=fun hu=>k186 hu p18
   let p20:=nn (fun hu=>k44 hu p3 p19)
   let p21:=fun hu=>k299 p20 hu
   let p22:=fun hu=>k195 a0 hu
   let p23:=nn (fun hu=>k68 p21 hu p22)
   let p24:=fun hu=>k182 hu p23
   let p25:=fun hu=>k328 hu p18
   let p26:=nn (fun hu=>k6 hu p24 p25)
   let p27:=fun hu=>k350 p26 hu
   let p28:=nn (fun hu=>k560 a0 p21 hu)
   let p29:=fun hu=>k172 hu p28
   let p30:=nn (fun hu=>k52 p27 hu p29)
   let p31:=fun hu=>k333 hu p30
   let p32:=fun hu=>k338 hu p18
   let p33:=nn (fun hu=>k14 hu p31 p32)
   let p34:=fun hu=>k293 p33 hu
   let p35:=fun hu=>k348 hu p11
   let p36:=fun hu=>k588 hu
   let p37:=fun hu=>k174 p30 hu
   let p38:=nn (fun hu=>k54 p36 p37 hu)
   let p39:=fun hu=>k103 hu p38
   k20 p34 p35 p39
  have k594:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k588 hu
   let p2:=fun hu=>k587 hu
   let p3:=fun hu=>k593 hu
   let p4:=fun hu=>k353 hu
   let p5:=fun hu=>k214 a0 hu
   let p6:=nn (fun hu=>k67 hu p4 p5)
   let p7:=fun hu=>k141 hu p6
   let p8:=fun hu=>k367 hu p3 p7
   let p9:=nn (fun hu=>k48 p2 p8 hu)
   let p10:=nn (fun hu=>k366 p9 hu a0)
   let p11:=fun hu=>k102 p10 hu
   let p12:=nn (fun hu=>k54 p1 p11 hu)
   let p13:=fun hu=>k322 hu p12
   let p14:=nn (fun hu=>k43 hu p0 p13)
   let p15:=fun hu=>k338 hu a0
   let p16:=nn (fun hu=>k413 p10 hu p1 p15)
   let p17:=fun hu=>k171 p16 hu
   let p18:=fun hu=>k351 hu p16
   let p19:=fun hu=>k328 hu a0
   let p20:=nn (fun hu=>k6 hu p18 p19)
   let p21:=fun hu=>k181 p20 hu
   let p22:=fun hu=>k557 hu p3 p21
   let p23:=nn (fun hu=>k71 hu p17 p22)
   k241 p14 p23
  have k595:c 39 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k570 hu
   let p1:=fun hu=>k594 hu
   k57 a0 p0 p1
  have k596:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k184 a0 hu
   k595 p0
  have k597:c 55 = 0 → False :=fun a0=>
   let p0:=fun hu=>k226 hu a0
   k595 p0
  have k598:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k326 a0 hu
   k595 p0
  have k599:c 55 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k597 hu
   let p1:=fun hu=>k592 hu
   k75 p0 p1 a0
  have k600:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k308 a0 hu
   k599 p0
  have k601:c 43 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k590 hu
   let p1:=fun hu=>k600 hu
   k62 p0 a0 p1
  have k602:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k281 a0 hu
   k601 p0
  have k603:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k284 a0 hu
   k601 p0
  have k604:c 19 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k602 hu
   let p1:=fun hu=>k593 hu
   k28 a0 p0 p1
  have k605:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k193 hu a0
   k604 p0
  have k606:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k596 hu
   let p1:=fun hu=>k603 hu
   k44 p0 p1 a0
  have k607:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k96 hu a0
   k604 p0
  have k608:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k607 hu
   let p1:=fun hu=>k360 hu
   let p2:=fun hu=>k177 hu a0
   k32 p0 p1 p2
  have k609:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   k606 p0
  have k610:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k605 hu
   let p1:=fun hu=>k609 hu
   k68 p0 a0 p1
  have k611:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k182 a0 hu
   k610 p0
  have k612:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   k610 p0
  have k613:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k598 hu
   let p1:=fun hu=>k611 hu
   k6 p0 p1 a0
  have k614:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k612 hu
   let p1:=fun hu=>k608 hu
   k71 a0 p0 p1
  have k615:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k352 hu a0
   k613 p0
  have k616:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   k614 p0
  have k617:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k241 a0 hu
   k614 p0
  have k618:c 36 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k616 hu
   let p1:=fun hu=>k615 hu
   k52 p0 a0 p1
  have k619:c 29 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k617 hu
   let p1:=fun hu=>k540 hu
   k43 p0 p1 a0
  have k620:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k174 hu a0
   k618 p0
  have k621:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k322 hu a0
   k619 p0
  have k622:False :=
   let p0:=fun hu=>k588 hu
   let p1:=fun hu=>k620 hu
   let p2:=fun hu=>k621 hu
   k54 p0 p1 p2
  exact k622
