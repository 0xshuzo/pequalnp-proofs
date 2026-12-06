import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27852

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

end PEqualNP.Outside.L_lib_27852

open PEqualNP.Outside.L_lib_27852 in
theorem PEqualNP.Outside.L_lib_27852 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 26), (0, 48), (1, 6), (1, 33), (1, 54), (1, 62), (2, 8), (2, 12), (2, 40), (2, 60), (3, 16), (3, 35), (3, 46), (4, 19), (4, 25), (4, 37), (4, 51), (4, 56), (4, 64), (5, 16), (5, 17), (5, 27), (5, 50), (6, 13), (6, 40), (6, 59), (7, 26), (7, 32), (7, 43), (8, 16), (8, 35), (8, 50), (9, 30), (9, 32), (9, 60), (9, 61), (10, 15), (10, 24), (10, 29), (10, 45), (11, 12), (11, 51), (11, 53), (11, 56), (12, 50), (12, 57), (13, 26), (13, 54), (14, 36), (14, 63), (14, 64), (15, 18), (15, 38), (15, 39), (16, 48), (17, 33), (17, 37), (17, 56), (18, 19), (18, 34), (18, 45), (19, 28), (19, 39), (20, 21), (20, 22), (20, 34), (20, 63), (21, 25), (21, 47), (21, 52), (22, 49), (22, 52), (22, 58), (23, 26), (23, 30), (23, 32), (24, 36), (24, 38), (25, 39), (25, 42), (26, 46), (26, 51), (26, 53), (26, 55), (26, 59), (27, 33), (27, 48), (27, 54), (28, 34), (28, 63), (28, 64), (29, 31), (29, 36), (30, 35), (30, 46), (31, 42), (31, 44), (31, 45), (32, 37), (33, 61), (34, 47), (35, 60), (36, 41), (36, 44), (36, 49), (36, 58), (37, 61), (38, 49), (38, 52), (39, 52), (40, 57), (40, 62), (41, 43), (41, 64), (42, 43), (42, 47), (43, 44), (45, 47), (48, 55), (50, 56), (53, 57), (54, 55), (57, 59), (58, 63), (60, 62), (61, 62)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 7) (col0 26) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 26), (0, 48), (1, 6), (1, 33), (1, 54), (1, 62), (2, 8), (2, 12), (2, 40), (2, 60), (3, 16), (3, 35), (3, 46), (4, 19), (4, 25), (4, 37), (4, 51), (4, 56), (4, 64), (5, 16), (5, 17), (5, 27), (5, 50), (6, 13), (6, 40), (6, 59), (7, 26), (7, 32), (7, 43), (8, 16), (8, 35), (8, 50), (9, 30), (9, 32), (9, 60), (9, 61), (10, 15), (10, 24), (10, 29), (10, 45), (11, 12), (11, 51), (11, 53), (11, 56), (12, 50), (12, 57), (13, 26), (13, 54), (14, 36), (14, 63), (14, 64), (15, 18), (15, 38), (15, 39), (16, 48), (17, 33), (17, 37), (17, 56), (18, 19), (18, 34), (18, 45), (19, 28), (19, 39), (20, 21), (20, 22), (20, 34), (20, 63), (21, 25), (21, 47), (21, 52), (22, 49), (22, 52), (22, 58), (23, 26), (23, 30), (23, 32), (24, 36), (24, 38), (25, 39), (25, 42), (26, 46), (26, 51), (26, 53), (26, 55), (26, 59), (27, 33), (27, 48), (27, 54), (28, 34), (28, 63), (28, 64), (29, 31), (29, 36), (30, 35), (30, 46), (31, 42), (31, 44), (31, 45), (32, 37), (33, 61), (34, 47), (35, 60), (36, 41), (36, 44), (36, 49), (36, 58), (37, 61), (38, 49), (38, 52), (39, 52), (40, 57), (40, 62), (41, 43), (41, 64), (42, 43), (42, 47), (43, 44), (45, 47), (48, 55), (50, 56), (53, 57), (54, 55), (57, 59), (58, 63), (60, 62), (61, 62)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 26) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 7 = 0 := perm_left (col0 7) (col0 26)
  have cv0 : c 26 = 1 := perm_right (col0 7) (col0 26) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e110, h⟩ := peel h
  have ⟨e111, h⟩ := peel h
  have ⟨e112, h⟩ := peel h
  have ⟨e113, h⟩ := peel h
  have ⟨e114, h⟩ := peel h
  have ⟨e115, h⟩ := peel h
  have ⟨e116, h⟩ := peel h
  have ⟨e117, h⟩ := peel h
  have ⟨e118, h⟩ := peel h
  have ⟨e119, h⟩ := peel h
  have ⟨e120, h⟩ := peel h
  have ⟨e121, h⟩ := peel h
  have ⟨e122, h⟩ := peel h
  have ⟨e123, h⟩ := peel h
  have ⟨e124, h⟩ := peel h
  have ⟨e125, h⟩ := peel h
  have e126 := (peel h).1
  have k0 : c 7 ≠ 0 → False := fun h => h cu0
  have k1 : c 26 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k28 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k37 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k39 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k42 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k44 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k48 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k51 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k52 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k54 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k55 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k57 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k58 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k59 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k60 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k62 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k63 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k65 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k66 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k68 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k70 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k71 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k72 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k74 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k75 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k76 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k77 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k78 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k79 : c 47 = 0 → c 47 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k80 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k82 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k83 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k84 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k85 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k86 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k90 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k91 : c 52 = 0 → c 52 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k92 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k93 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k94 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k95 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k96 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k97 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k98 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k99 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k100 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k101 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k102 : c 61 ≠ 0 → c 61 ≠ 1 → c 61 ≠ 2 → False := fun h0 h1 h2 => fc (c 61) h0 h1 h2
  have k103 : c 61 = 0 → c 61 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k104 : c 61 = 1 → c 61 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k105 : c 62 ≠ 0 → c 62 ≠ 1 → c 62 ≠ 2 → False := fun h0 h1 h2 => fc (c 62) h0 h1 h2
  have k106 : c 62 = 1 → c 62 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k107 : c 63 ≠ 0 → c 63 ≠ 1 → c 63 ≠ 2 → False := fun h0 h1 h2 => fc (c 63) h0 h1 h2
  have k108 : c 64 ≠ 0 → c 64 ≠ 1 → c 64 ≠ 2 → False := fun h0 h1 h2 => fc (c 64) h0 h1 h2
  have k109 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k110 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k111 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k112 : c 28 = 0 → c 63 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k113 : c 28 = 1 → c 63 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k114 : c 28 = 2 → c 63 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k115 : c 33 = 0 → c 61 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k116 : c 33 = 1 → c 61 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k117 : c 33 = 2 → c 61 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k118 : c 23 = 2 → c 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k119 : c 14 = 0 → c 36 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k120 : c 14 = 1 → c 36 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k121 : c 14 = 2 → c 36 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k122 : c 4 = 0 → c 37 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k123 : c 4 = 1 → c 37 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k124 : c 4 = 2 → c 37 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k125 : c 19 = 1 → c 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k126 : c 19 = 2 → c 28 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k127 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k128 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k129 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k130 : c 35 = 0 → c 60 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k131 : c 35 = 1 → c 60 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k132 : c 35 = 2 → c 60 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k133 : c 61 = 0 → c 62 = 0 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k134 : c 61 = 1 → c 62 = 1 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k135 : c 61 = 2 → c 62 = 2 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k136 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k137 : c 5 = 0 → c 17 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k138 : c 5 = 1 → c 17 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k139 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k140 : c 8 = 0 → c 16 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k141 : c 8 = 1 → c 16 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k142 : c 8 = 2 → c 16 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k143 : c 26 = 1 → c 59 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k144 : c 8 = 0 → c 50 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k145 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k146 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k147 : c 14 = 0 → c 63 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k148 : c 14 = 1 → c 63 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k149 : c 14 = 2 → c 63 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k150 : c 19 = 0 → c 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k151 : c 19 = 1 → c 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k152 : c 19 = 2 → c 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k153 : c 53 = 0 → c 57 = 0 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k154 : c 53 = 2 → c 57 = 2 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k155 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k156 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k157 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k158 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k159 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k160 : c 23 = 1 → c 26 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k161 : c 0 = 0 → c 48 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k162 : c 0 = 2 → c 48 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k163 : c 20 = 0 → c 34 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k164 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k165 : c 20 = 2 → c 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k166 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k167 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k168 : c 9 = 0 → c 61 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k169 : c 9 = 1 → c 61 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k170 : c 9 = 2 → c 61 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k171 : c 26 = 1 → c 55 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k172 : c 2 = 0 → c 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k173 : c 2 = 1 → c 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k174 : c 2 = 2 → c 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k175 : c 0 = 1 → c 26 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k176 : c 42 = 0 → c 47 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k177 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k178 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k179 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k180 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k181 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k182 : c 6 = 0 → c 59 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k183 : c 6 = 2 → c 59 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k184 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k185 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k186 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 34 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k188 : c 18 = 1 → c 34 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k189 : c 18 = 2 → c 34 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k190 : c 22 = 0 → c 58 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k191 : c 22 = 1 → c 58 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k192 : c 22 = 2 → c 58 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k193 : c 29 = 0 → c 36 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k194 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k195 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k196 : c 18 = 1 → c 19 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 19 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k198 : c 10 = 0 → c 29 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k199 : c 10 = 1 → c 29 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k200 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k201 : c 22 = 0 → c 52 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k202 : c 22 = 1 → c 52 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k203 : c 22 = 2 → c 52 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k204 : c 9 = 1 → c 32 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k205 : c 9 = 2 → c 32 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k206 : c 14 = 1 → c 64 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k207 : c 14 = 2 → c 64 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k208 : c 18 = 0 → c 45 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k209 : c 18 = 1 → c 45 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k210 : c 18 = 2 → c 45 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k211 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k212 : c 10 = 1 → c 24 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k213 : c 10 = 2 → c 24 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k214 : c 38 = 0 → c 52 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k215 : c 38 = 1 → c 52 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k216 : c 38 = 2 → c 52 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k217 : c 11 = 0 → c 12 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k218 : c 11 = 1 → c 12 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k219 : c 11 = 2 → c 12 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k220 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k221 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k222 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k223 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k224 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k225 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k226 : c 17 = 1 → c 33 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k227 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k228 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k229 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k230 : c 26 = 1 → c 51 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k231 : c 5 = 0 → c 27 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k232 : c 5 = 1 → c 27 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k233 : c 5 = 2 → c 27 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k234 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k236 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k237 : c 21 = 0 → c 52 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k238 : c 21 = 1 → c 52 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k239 : c 21 = 2 → c 52 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k240 : c 5 = 0 → c 50 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k241 : c 5 = 1 → c 50 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k242 : c 5 = 2 → c 50 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k243 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k244 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k245 : c 10 = 0 → c 45 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k246 : c 10 = 1 → c 45 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k247 : c 10 = 2 → c 45 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k248 : c 36 = 0 → c 44 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k249 : c 36 = 1 → c 44 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k250 : c 36 = 2 → c 44 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k251 : c 48 = 0 → c 55 = 0 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k252 : c 48 = 2 → c 55 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k253 : c 20 = 0 → c 63 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k254 : c 20 = 1 → c 63 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k255 : c 20 = 2 → c 63 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k256 : c 1 = 0 → c 62 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k257 : c 1 = 1 → c 62 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k258 : c 1 = 2 → c 62 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k259 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k260 : c 16 = 1 → c 48 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k261 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k262 : c 60 = 0 → c 62 = 0 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k263 : c 60 = 1 → c 62 = 1 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k264 : c 60 = 2 → c 62 = 2 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k265 : c 27 = 0 → c 54 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k266 : c 27 = 1 → c 54 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k267 : c 27 = 2 → c 54 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k268 : c 20 = 0 → c 22 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k269 : c 20 = 1 → c 22 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k270 : c 20 = 2 → c 22 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k271 : c 31 = 0 → c 42 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k272 : c 31 = 1 → c 42 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k273 : c 31 = 2 → c 42 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k274 : c 36 = 0 → c 49 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k275 : c 36 = 1 → c 49 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k276 : c 36 = 2 → c 49 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k277 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k278 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k279 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k280 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k281 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k282 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k283 : c 6 = 0 → c 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k284 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k285 : c 12 = 0 → c 57 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k286 : c 12 = 1 → c 57 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k287 : c 12 = 2 → c 57 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k288 : c 10 = 0 → c 15 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k289 : c 10 = 1 → c 15 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k290 : c 10 = 2 → c 15 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k291 : c 2 = 0 → c 60 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k292 : c 2 = 1 → c 60 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k293 : c 2 = 2 → c 60 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k294 : c 25 = 1 → c 42 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k295 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k296 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k297 : c 4 = 2 → c 25 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k298 : c 21 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k299 : c 21 = 2 → c 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k300 : c 17 = 0 → c 56 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k301 : c 17 = 1 → c 56 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k302 : c 17 = 2 → c 56 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k303 : c 1 = 0 → c 54 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k304 : c 1 = 1 → c 54 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k305 : c 1 = 2 → c 54 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k306 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k307 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k308 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k309 : c 11 = 0 → c 56 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k310 : c 11 = 1 → c 56 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k311 : c 11 = 2 → c 56 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k312 : c 12 = 0 → c 50 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k313 : c 12 = 1 → c 50 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k314 : c 12 = 2 → c 50 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k315 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k316 : c 3 = 1 → c 35 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k317 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k318 : c 13 = 0 → c 54 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k319 : c 13 = 2 → c 54 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k320 : c 37 = 0 → c 61 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k321 : c 37 = 1 → c 61 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k322 : c 37 = 2 → c 61 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k323 : c 43 = 1 → c 44 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k324 : c 43 = 2 → c 44 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k325 : c 27 = 0 → c 48 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k326 : c 27 = 1 → c 48 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k327 : c 27 = 2 → c 48 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k328 : c 36 = 0 → c 58 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k329 : c 36 = 1 → c 58 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k330 : c 36 = 2 → c 58 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k331 : c 4 = 0 → c 64 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k332 : c 4 = 2 → c 64 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k333 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k334 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k335 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k336 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k337 : c 39 = 0 → c 52 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k338 : c 39 = 1 → c 52 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k339 : c 39 = 2 → c 52 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k340 : c 5 = 0 → c 16 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k341 : c 5 = 1 → c 16 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k342 : c 5 = 2 → c 16 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k343 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k344 : c 0 = 2 → c 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k345 : c 54 = 0 → c 55 = 0 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k346 : c 54 = 2 → c 55 = 2 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k347 : c 40 = 0 → c 57 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k348 : c 40 = 1 → c 57 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k349 : c 40 = 2 → c 57 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k350 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k351 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k352 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k353 : c 50 = 0 → c 56 = 0 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k354 : c 50 = 1 → c 56 = 1 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k355 : c 50 = 2 → c 56 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k356 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k357 : c 15 = 1 → c 38 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k358 : c 15 = 2 → c 38 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k359 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k360 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k361 : c 28 = 0 → c 34 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k362 : c 28 = 1 → c 34 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k363 : c 28 = 2 → c 34 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k364 : c 26 = 1 → c 53 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k365 : c 28 = 1 → c 64 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k366 : c 28 = 2 → c 64 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k367 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k368 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k369 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k370 : c 22 = 0 → c 49 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k371 : c 22 = 1 → c 49 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k372 : c 22 = 2 → c 49 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k373 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k374 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k375 : c 38 = 2 → c 49 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k376 : c 24 = 0 → c 36 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k377 : c 24 = 1 → c 36 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k378 : c 24 = 2 → c 36 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k379 : c 20 = 0 → c 21 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k380 : c 20 = 1 → c 21 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k381 : c 20 = 2 → c 21 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k382 : c 7 = 0 → c 43 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k383 : c 40 = 0 → c 62 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k384 : c 40 = 1 → c 62 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k385 : c 40 = 2 → c 62 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k386 : c 58 = 0 → c 63 = 0 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k387 : c 58 = 1 → c 63 = 1 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k388 : c 58 = 2 → c 63 = 2 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k389 : c 1 = 0 → c 33 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k390 : c 1 = 1 → c 33 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k391 : c 1 = 2 → c 33 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k392 : c 15 = 0 → c 39 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k393 : c 15 = 1 → c 39 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k394 : c 15 = 2 → c 39 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k395 : c 23 = 0 → c 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k396 : c 3 = 0 → c 16 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k397 : c 3 = 1 → c 16 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k398 : c 3 = 2 → c 16 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k399 : c 21 = 0 → c 47 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k400 : c 21 = 1 → c 47 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k401 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k402 : c 41 = 1 → c 64 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k403 : c 41 = 2 → c 64 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k404 : c 45 = 0 → c 47 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k405 : c 45 = 1 → c 47 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k406 : c 45 = 2 → c 47 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k407 : c 27 = 0 → c 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k408 : c 27 = 1 → c 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k409 : c 27 = 2 → c 33 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k410 : c 3 = 0 → c 46 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k411 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k412 : c 57 = 0 → c 59 = 0 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k413 : c 57 = 2 → c 59 = 2 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k414 : c 4 = 0 → c 51 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k415 : c 4 = 2 → c 51 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k416 : c 7 = 0 → c 32 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k417 : c 8 = 0 → c 35 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k418 : c 8 = 1 → c 35 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k419 : c 8 = 2 → c 35 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k420 : c 9 = 0 → c 60 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k421 : c 9 = 1 → c 60 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k422 : c 9 = 2 → c 60 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k423 : c 30 = 1 → c 35 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k424 : c 30 = 2 → c 35 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k425 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k426 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k427 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k428 : c 4 = 0 → c 19 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k429 : c 4 = 2 → c 19 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k430 : c 26 = 1 → c 46 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k431:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k432:c 59 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k143 p0 a0
  have k433:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k160 a0 p0
  have k434:c 55 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k171 p0 a0
  have k435:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k175 a0 p0
  have k436:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k230 p0 a0
  have k437:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k364 p0 a0
  have k438:c 43 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k382 p0 a0
  have k439:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k416 p0 a0
  have k440:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k430 p0 a0
  have k441:c 55 = 2 → c 16 ≠ 0 → c 5 ≠ 1 → c 27 ≠ 2 → c 54 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k94 a4 hu p0)
   let p2:=fun hu=>k266 hu p1
   let p3:=nn (fun hu=>k43 hu p2 a3)
   let p4:=fun hu=>k325 p3 hu
   let p5:=fun hu=>k252 hu a0
   let p6:=nn (fun hu=>k81 p4 hu p5)
   let p7:=fun hu=>k260 hu p6
   let p8:=fun hu=>k231 hu p3
   let p9:=nn (fun hu=>k10 p8 a2 hu)
   let p10:=fun hu=>k342 p9 hu
   k27 a1 p7 p10
  have k442:c 16 = 1 → c 48 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k397 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a2)
   let p2:=fun hu=>k343 hu p1
   let p3:=fun hu=>k435 hu
   let p4:=fun hu=>k260 a0 hu
   let p5:=nn (fun hu=>k81 a1 p4 hu)
   let p6:=fun hu=>k162 hu p5
   k2 p2 p3 p6
  have k443:c 50 = 1 → c 27 ≠ 2 → c 54 ≠ 0 → c 8 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k145 hu a0
   let p2:=nn (fun hu=>k13 hu p1 a3)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k434 hu
   let p5:=fun hu=>k441 hu p3 p0 a1 a2
   let p6:=nn (fun hu=>k96 hu p4 p5)
   let p7:=fun hu=>k251 hu p6
   let p8:=fun hu=>k417 p2 hu
   let p9:=nn (fun hu=>k59 p8 a4 hu)
   let p10:=fun hu=>k317 hu p9
   let p11:=fun hu=>k442 hu p7 p10
   let p12:=nn (fun hu=>k27 p3 p11 hu)
   let p13:=fun hu=>k342 hu p12
   let p14:=nn (fun hu=>k10 hu p0 p13)
   let p15:=fun hu=>k231 p14 hu
   let p16:=fun hu=>k261 p12 hu
   let p17:=nn (fun hu=>k81 p7 hu p16)
   let p18:=fun hu=>k326 hu p17
   k43 p15 p18 a1
  have k444:c 56 = 1 → c 11 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k414 p1 hu
   let p3:=fun hu=>k436 hu
   let p4:=fun hu=>k310 hu a0
   let p5:=nn (fun hu=>k18 a1 p4 hu)
   let p6:=fun hu=>k229 p5 hu
   k89 p2 p3 p6
  have k445:c 57 = 1 → c 6 ≠ 2 → c 60 = 1 → c 33 ≠ 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k286 hu a0
   let p1:=fun hu=>k348 hu a0
   let p2:=fun hu=>k385 hu a4
   let p3:=nn (fun hu=>k69 hu p1 p2)
   let p4:=fun hu=>k109 hu p3
   let p5:=fun hu=>k292 hu a2
   let p6:=nn (fun hu=>k6 p4 p5 hu)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k19 hu p0 p7)
   let p9:=fun hu=>k217 hu p8
   let p10:=fun hu=>k444 hu p9 a5
   let p11:=fun hu=>k312 p8 hu
   let p12:=fun hu=>k367 hu p3
   let p13:=nn (fun hu=>k11 p12 hu a1)
   let p14:=fun hu=>k426 hu p13
   let p15:=fun hu=>k258 hu a4
   let p16:=nn (fun hu=>k3 hu p14 p15)
   let p17:=fun hu=>k389 p16 hu
   let p18:=nn (fun hu=>k57 p17 a3 hu)
   let p19:=fun hu=>k409 hu p18
   let p20:=fun hu=>k303 p16 hu
   let p21:=fun hu=>k174 p6 hu
   let p22:=fun hu=>k131 hu a2
   let p23:=fun hu=>k443 hu p19 p20 p21 p22
   let p24:=nn (fun hu=>k85 p11 p23 hu)
   let p25:=fun hu=>k355 p24 hu
   let p26:=nn (fun hu=>k97 hu p10 p25)
   let p27:=fun hu=>k300 hu p26
   let p28:=fun hu=>k227 hu p18
   let p29:=nn (fun hu=>k28 p27 hu p28)
   let p30:=fun hu=>k138 hu p29
   let p31:=fun hu=>k242 hu p24
   let p32:=nn (fun hu=>k10 hu p30 p31)
   let p33:=fun hu=>k340 p32 hu
   let p34:=fun hu=>k434 hu
   let p35:=fun hu=>k441 hu p33 p30 p19 p20
   let p36:=nn (fun hu=>k96 hu p34 p35)
   let p37:=fun hu=>k251 hu p36
   let p38:=fun hu=>k231 p32 hu
   let p39:=nn (fun hu=>k43 p38 hu p19)
   let p40:=fun hu=>k326 p39 hu
   let p41:=nn (fun hu=>k81 p37 p40 hu)
   let p42:=fun hu=>k261 hu p41
   let p43:=nn (fun hu=>k27 p33 hu p42)
   let p44:=fun hu=>k141 hu p43
   let p45:=nn (fun hu=>k13 hu p44 p21)
   let p46:=fun hu=>k417 p45 hu
   let p47:=nn (fun hu=>k442 p43 p37 hu)
   let p48:=fun hu=>k317 p47 hu
   k59 p46 p22 p48
  have k446:c 48 = 0 → c 3 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k397 hu p1
   let p3:=fun hu=>k161 hu a0
   let p4:=fun hu=>k435 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k344 p5 hu
   k8 a1 p2 p6
  have k447:c 56 = 0 → c 48 ≠ 2 → c 27 ≠ 0 → c 11 ≠ 2 → c 12 ≠ 0 → c 60 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k131 hu a5
   let p1:=fun hu=>k292 hu a5
   let p2:=fun hu=>k309 hu a0
   let p3:=nn (fun hu=>k18 p2 hu a3)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k19 a4 p4 hu)
   let p6:=fun hu=>k282 hu p5
   let p7:=nn (fun hu=>k6 hu p1 p6)
   let p8:=fun hu=>k172 p7 hu
   let p9:=fun hu=>k353 hu a0
   let p10:=fun hu=>k314 p5 hu
   let p11:=nn (fun hu=>k85 p9 hu p10)
   let p12:=fun hu=>k145 hu p11
   let p13:=nn (fun hu=>k13 p8 p12 hu)
   let p14:=fun hu=>k419 p13 hu
   let p15:=nn (fun hu=>k59 hu p0 p14)
   let p16:=fun hu=>k315 hu p15
   let p17:=fun hu=>k142 p13 hu
   let p18:=fun hu=>k446 hu p16 p17
   let p19:=nn (fun hu=>k81 p18 hu a1)
   let p20:=fun hu=>k260 hu p19
   let p21:=nn (fun hu=>k27 hu p20 p17)
   let p22:=fun hu=>k340 hu p21
   let p23:=fun hu=>k241 hu p11
   let p24:=fun hu=>k326 hu p19
   let p25:=nn (fun hu=>k43 a2 p24 hu)
   let p26:=fun hu=>k233 hu p25
   k10 p22 p23 p26
  have k448:c 17 = 2 → c 56 ≠ 0 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k352 a0 hu
   let p1:=nn (fun hu=>k64 hu a2 p0)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k97 a1 hu p3)
   let p5:=fun hu=>k158 hu p4
   k9 p2 p5 a3
  have k449:c 56 = 1 → c 17 ≠ 2 → c 48 ≠ 2 → c 27 ≠ 0 → c 35 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu a0
   let p1:=fun hu=>k301 hu a0
   let p2:=nn (fun hu=>k28 hu p1 a1)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k225 p2 hu
   let p5:=nn (fun hu=>k57 p4 a5 hu)
   let p6:=fun hu=>k409 hu p5
   let p7:=nn (fun hu=>k43 a3 hu p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=nn (fun hu=>k10 p3 p8 hu)
   let p10:=fun hu=>k242 p9 hu
   let p11:=nn (fun hu=>k85 hu p0 p10)
   let p12:=fun hu=>k144 hu p11
   let p13:=fun hu=>k326 p7 hu
   let p14:=nn (fun hu=>k81 hu p13 a2)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k342 p9 hu
   let p17:=nn (fun hu=>k27 p15 hu p16)
   let p18:=fun hu=>k141 hu p17
   let p19:=nn (fun hu=>k13 p12 p18 hu)
   let p20:=nn (fun hu=>k446 p14 hu p16)
   let p21:=fun hu=>k315 p20 hu
   let p22:=nn (fun hu=>k59 p21 a4 hu)
   k419 p19 p22
  have k450:c 8 = 0 → c 50 ≠ 2 → c 12 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a1)
   let p2:=fun hu=>k313 hu p1
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k6 p3 a3 hu)
   let p5:=fun hu=>k282 p4 hu
   k19 a2 p2 p5
  have k451:c 27 = 1 → c 5 ≠ 0 → c 16 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=nn (fun hu=>k81 hu p0 a3)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k232 hu a0
   let p4:=nn (fun hu=>k10 a1 p3 hu)
   let p5:=fun hu=>k342 p4 hu
   k27 p2 a2 p5
  have k452:c 8 = 1 → c 50 ≠ 2 → c 17 ≠ 2 → c 48 ≠ 2 → c 27 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k240 hu p1
   let p3:=fun hu=>k141 a0 hu
   let p4:=fun hu=>k451 hu p2 p3 a3
   let p5:=nn (fun hu=>k43 a4 p4 hu)
   let p6:=fun hu=>k409 p5 hu
   let p7:=nn (fun hu=>k57 hu a5 p6)
   let p8:=fun hu=>k225 hu p7
   let p9:=fun hu=>k233 hu p5
   let p10:=nn (fun hu=>k10 p2 hu p9)
   let p11:=fun hu=>k138 p10 hu
   k28 p8 p11 a2
  have k453:c 59 = 2 → c 60 = 1 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 hu a2
   let p1:=fun hu=>k183 hu a0
   let p2:=fun hu=>k445 hu p1 a1 p0 a3 a4
   let p3:=fun hu=>k413 hu a0
   let p4:=nn (fun hu=>k98 hu p2 p3)
   let p5:=fun hu=>k347 hu p4
   let p6:=fun hu=>k385 hu a3
   let p7:=nn (fun hu=>k69 p5 hu p6)
   let p8:=fun hu=>k368 hu p7
   let p9:=nn (fun hu=>k11 hu p8 p1)
   let p10:=fun hu=>k425 hu p9
   let p11:=fun hu=>k258 hu a3
   let p12:=nn (fun hu=>k3 p10 hu p11)
   let p13:=fun hu=>k304 p12 hu
   let p14:=fun hu=>k283 p9 hu
   let p15:=fun hu=>k431 hu
   let p16:=nn (fun hu=>k21 p14 p15 hu)
   let p17:=fun hu=>k319 p16 hu
   let p18:=nn (fun hu=>k94 hu p13 p17)
   let p19:=fun hu=>k265 hu p18
   let p20:=fun hu=>k131 hu a1
   let p21:=fun hu=>k345 p18 hu
   let p22:=fun hu=>k434 hu
   let p23:=nn (fun hu=>k96 p21 p22 hu)
   let p24:=fun hu=>k252 hu p23
   let p25:=fun hu=>k153 hu p4
   let p26:=fun hu=>k437 hu
   let p27:=nn (fun hu=>k93 p25 p26 hu)
   let p28:=fun hu=>k336 hu p27
   let p29:=fun hu=>k285 hu p4
   let p30:=fun hu=>k447 hu p24 p19 p28 p29 a1
   let p31:=fun hu=>k321 hu a2
   let p32:=fun hu=>k448 hu p30 p31 a4
   let p33:=fun hu=>k449 hu p32 p24 p19 p20 p0
   let p34:=nn (fun hu=>k97 p30 p33 hu)
   let p35:=fun hu=>k355 hu p34
   let p36:=fun hu=>k292 hu a1
   let p37:=fun hu=>k450 hu p35 p29 p36
   let p38:=fun hu=>k452 hu p35 p32 p24 p19 p0
   let p39:=nn (fun hu=>k13 p37 p38 hu)
   let p40:=fun hu=>k419 p39 hu
   let p41:=nn (fun hu=>k59 hu p20 p40)
   let p42:=fun hu=>k315 hu p41
   let p43:=fun hu=>k142 p39 hu
   let p44:=fun hu=>k446 hu p42 p43
   let p45:=nn (fun hu=>k81 p44 hu p24)
   let p46:=fun hu=>k326 hu p45
   let p47:=nn (fun hu=>k43 p19 p46 hu)
   let p48:=fun hu=>k409 p47 hu
   let p49:=nn (fun hu=>k57 hu p0 p48)
   let p50:=fun hu=>k225 hu p49
   let p51:=fun hu=>k260 hu p45
   let p52:=nn (fun hu=>k27 hu p51 p43)
   let p53:=fun hu=>k340 hu p52
   let p54:=fun hu=>k233 hu p47
   let p55:=nn (fun hu=>k10 p53 hu p54)
   let p56:=fun hu=>k138 p55 hu
   k28 p50 p56 p32
  have k454:c 1 = 1 → c 54 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k94 hu p0 a1)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k431 hu
   let p4:=fun hu=>k426 a0 hu
   let p5:=nn (fun hu=>k11 a2 p4 hu)
   let p6:=fun hu=>k284 p5 hu
   k21 p2 p3 p6
  have k455:c 54 ≠ 2 → c 27 ≠ 0 → c 6 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k454 hu a0 a2
   let p1:=nn (fun hu=>k3 hu p0 a4)
   let p2:=fun hu=>k303 p1 hu
   let p3:=nn (fun hu=>k94 p2 hu a0)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k389 p1 hu
   let p6:=nn (fun hu=>k57 p5 a3 hu)
   let p7:=fun hu=>k409 hu p6
   k43 a1 p4 p7
  have k456:c 27 ≠ 0 → c 48 ≠ 2 → c 6 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu
   let p1:=nn (fun hu=>k455 hu a0 a2 a3 a4)
   let p2:=fun hu=>k346 p1 hu
   let p3:=nn (fun hu=>k96 hu p0 p2)
   let p4:=fun hu=>k251 hu p3
   let p5:=fun hu=>k267 hu p1
   let p6:=nn (fun hu=>k43 a0 hu p5)
   let p7:=fun hu=>k326 p6 hu
   k81 p4 p7 a1
  have k457:c 56 = 2 → c 50 ≠ 1 → c 8 ≠ 1 → c 57 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k355 hu a0
   let p2:=nn (fun hu=>k85 hu a1 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=nn (fun hu=>k13 p3 a2 hu)
   let p5:=fun hu=>k174 hu p4
   let p6:=nn (fun hu=>k6 hu a4 p5)
   let p7:=fun hu=>k109 p6 hu
   let p8:=nn (fun hu=>k69 p7 hu a5)
   let p9:=fun hu=>k348 p8 hu
   let p10:=nn (fun hu=>k98 a3 p9 hu)
   let p11:=fun hu=>k154 hu p10
   let p12:=nn (fun hu=>k93 hu p0 p11)
   let p13:=fun hu=>k335 hu p12
   let p14:=fun hu=>k312 hu p2
   let p15:=fun hu=>k287 hu p10
   let p16:=nn (fun hu=>k19 p14 hu p15)
   let p17:=fun hu=>k218 hu p16
   let p18:=fun hu=>k311 hu a0
   k18 p13 p17 p18
  have k458:c 11 = 0 → c 57 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 a0 hu
   let p1:=fun hu=>k437 hu
   let p2:=nn (fun hu=>k93 p0 p1 hu)
   let p3:=fun hu=>k154 p2 hu
   let p4:=nn (fun hu=>k98 a1 hu p3)
   let p5:=fun hu=>k348 hu p4
   let p6:=nn (fun hu=>k69 hu p5 a3)
   let p7:=fun hu=>k109 hu p6
   let p8:=fun hu=>k217 a0 hu
   let p9:=fun hu=>k286 hu p4
   let p10:=nn (fun hu=>k19 p8 p9 hu)
   let p11:=fun hu=>k282 hu p10
   k6 p7 a2 p11
  have k459:c 57 = 1 → c 12 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k348 hu a0
   let p1:=nn (fun hu=>k69 hu p0 a3)
   let p2:=fun hu=>k109 hu p1
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k19 a1 p3 hu)
   let p5:=fun hu=>k282 hu p4
   k6 p2 a2 p5
  have k460:c 50 ≠ 1 → c 17 ≠ 2 → c 5 ≠ 0 → c 8 ≠ 1 → c 56 ≠ 1 → c 57 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k457 hu a0 a3 a5 a6 a7
   let p1:=nn (fun hu=>k97 hu a4 p0)
   let p2:=fun hu=>k300 hu p1
   let p3:=nn (fun hu=>k28 p2 hu a1)
   let p4:=fun hu=>k138 hu p3
   let p5:=fun hu=>k353 hu p1
   let p6:=nn (fun hu=>k85 p5 a0 hu)
   let p7:=fun hu=>k242 hu p6
   k10 a2 p4 p7
  have k461:c 27 = 0 → c 8 ≠ 1 → c 56 ≠ 1 → c 57 ≠ 0 → c 2 ≠ 1 → c 35 ≠ 1 → c 33 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k407 a0 hu
   let p1:=nn (fun hu=>k57 p0 a6 hu)
   let p2:=fun hu=>k227 hu p1
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k460 hu p2 p3 a1 a2 a3 a4 a7)
   let p5:=fun hu=>k45 a0 hu
   let p6:=fun hu=>k265 a0 hu
   let p7:=nn (fun hu=>k443 p4 p5 p6 hu a5)
   let p8:=fun hu=>k174 hu p7
   let p9:=nn (fun hu=>k6 hu a4 p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=fun hu=>k313 hu p4
   let p12:=nn (fun hu=>k19 p10 p11 hu)
   let p13:=fun hu=>k459 hu p10 a4 a7
   let p14:=nn (fun hu=>k98 a3 p13 hu)
   k287 p12 p14
  have k462:c 12 ≠ 0 → c 12 ≠ 1 → c 57 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k459 hu a0 a3 a4
   let p1:=nn (fun hu=>k19 a0 a1 hu)
   let p2:=fun hu=>k287 p1 hu
   k98 a2 p0 p2
  have k463:c 8 = 0 → c 48 = 2 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=fun hu=>k261 hu a1
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k82 hu a1
   let p4:=fun hu=>k417 a0 hu
   let p5:=nn (fun hu=>k59 p4 a2 hu)
   let p6:=fun hu=>k317 hu p5
   k442 p2 p3 p6
  have k464:c 8 ≠ 1 → c 56 ≠ 1 → c 57 ≠ 0 → c 6 ≠ 0 → c 2 ≠ 1 → c 35 ≠ 1 → c 33 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k385 hu a7
   let p1:=fun hu=>k461 hu a0 a1 a2 a4 a5 a6 p0
   let p2:=fun hu=>k258 hu a7
   let p3:=nn (fun hu=>k456 p1 hu a3 a6 p2)
   let p4:=fun hu=>k463 hu p3 a5
   let p5:=nn (fun hu=>k13 p4 a0 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k6 hu a4 p6)
   let p8:=fun hu=>k280 p7 hu
   let p9:=nn (fun hu=>k462 p8 hu a2 a4 p0)
   let p10:=fun hu=>k313 p9 hu
   let p11:=fun hu=>k146 p5 hu
   let p12:=nn (fun hu=>k85 hu p10 p11)
   let p13:=fun hu=>k457 hu p10 a0 a2 a4 p0
   let p14:=nn (fun hu=>k97 hu a1 p13)
   k353 p12 p14
  have k465:c 50 = 0 → c 56 ≠ 1 → c 57 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k458 hu a2 a3 a4
   let p1:=fun hu=>k312 hu a0
   let p2:=nn (fun hu=>k462 p1 hu a2 a3 a4)
   let p3:=fun hu=>k218 hu p2
   let p4:=fun hu=>k353 a0 hu
   let p5:=nn (fun hu=>k97 p4 a1 hu)
   let p6:=fun hu=>k311 hu p5
   k18 p0 p3 p6
  have k466:c 27 ≠ 0 → c 5 ≠ 2 → c 16 ≠ 1 → c 6 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k456 a0 hu a3 a4 a5)
   let p1:=fun hu=>k261 hu p0
   let p2:=nn (fun hu=>k27 hu a2 p1)
   let p3:=fun hu=>k340 hu p2
   let p4:=nn (fun hu=>k455 hu a0 a3 a4 a5)
   let p5:=fun hu=>k267 hu p4
   let p6:=nn (fun hu=>k43 a0 hu p5)
   let p7:=fun hu=>k232 hu p6
   k10 p3 p7 a1
  have k467:c 60 = 1 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 hu
   let p1:=fun hu=>k453 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k100 hu p0 p1)
   let p3:=fun hu=>k412 hu p2
   let p4:=fun hu=>k292 hu a0
   let p5:=fun hu=>k385 hu a2
   let p6:=fun hu=>k458 hu p3 p4 p5
   let p7:=fun hu=>k444 hu p6 a3
   let p8:=fun hu=>k465 hu p7 p3 p4 p5
   let p9:=fun hu=>k182 hu p2
   let p10:=fun hu=>k131 hu a0
   let p11:=fun hu=>k116 hu a1
   let p12:=nn (fun hu=>k464 hu p7 p3 p9 p4 p10 p11 a2)
   let p13:=fun hu=>k145 p12 hu
   let p14:=nn (fun hu=>k85 p8 p13 hu)
   let p15:=fun hu=>k355 p14 hu
   let p16:=nn (fun hu=>k97 hu p7 p15)
   let p17:=fun hu=>k300 hu p16
   let p18:=fun hu=>k242 hu p14
   let p19:=fun hu=>k141 p12 hu
   let p20:=fun hu=>k258 hu a2
   let p21:=nn (fun hu=>k466 hu p18 p19 p9 p11 p20)
   let p22:=fun hu=>k231 hu p21
   let p23:=nn (fun hu=>k10 p22 hu p18)
   let p24:=fun hu=>k138 p23 hu
   let p25:=fun hu=>k407 p21 hu
   let p26:=nn (fun hu=>k57 p25 p11 hu)
   let p27:=fun hu=>k227 hu p26
   k28 p17 p24 p27
  have k468:c 8 = 1 → c 50 = 2 → c 59 = 0 → c 33 ≠ 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k412 hu a2
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k385 hu a4
   let p3:=fun hu=>k458 hu p0 p1 p2
   let p4:=fun hu=>k444 hu p3 a5
   let p5:=fun hu=>k355 a1 hu
   let p6:=nn (fun hu=>k97 hu p4 p5)
   let p7:=fun hu=>k300 hu p6
   let p8:=fun hu=>k242 hu a1
   let p9:=fun hu=>k141 a0 hu
   let p10:=fun hu=>k182 hu a2
   let p11:=fun hu=>k258 hu a4
   let p12:=nn (fun hu=>k466 hu p8 p9 p10 a3 p11)
   let p13:=fun hu=>k231 hu p12
   let p14:=nn (fun hu=>k10 p13 hu p8)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k407 p12 hu
   let p17:=nn (fun hu=>k57 p16 a3 hu)
   let p18:=fun hu=>k227 hu p17
   k28 p7 p15 p18
  have k469:c 11 = 0 → c 12 ≠ 2 → c 57 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k458 a0 a2 hu a3)
   let p1:=fun hu=>k217 a0 hu
   let p2:=nn (fun hu=>k19 p1 hu a1)
   k281 p0 p2
  have k470:c 27 = 0 → c 17 ≠ 0 → c 5 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k407 a0 hu
   let p4:=nn (fun hu=>k57 p3 a3 hu)
   let p5:=fun hu=>k227 hu p4
   k28 a1 p2 p5
  have k471:c 50 = 2 → c 59 = 0 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 hu a2
   let p1:=fun hu=>k468 hu a0 a1 p0 a3 a4
   let p2:=fun hu=>k146 hu a0
   let p3:=nn (fun hu=>k13 hu p1 p2)
   let p4:=fun hu=>k314 hu a0
   let p5:=fun hu=>k412 hu a1
   let p6:=fun hu=>k385 hu a3
   let p7:=fun hu=>k469 hu p4 p5 p6
   let p8:=fun hu=>k444 hu p7 a4
   let p9:=fun hu=>k355 a0 hu
   let p10:=nn (fun hu=>k97 hu p8 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=fun hu=>k242 hu a0
   let p13:=fun hu=>k470 hu p11 p12 p0
   let p14:=fun hu=>k182 hu a1
   let p15:=fun hu=>k258 hu a3
   let p16:=nn (fun hu=>k456 p13 hu p14 p0 p15)
   let p17:=nn (fun hu=>k463 p3 p16 hu)
   let p18:=fun hu=>k423 hu p17
   let p19:=fun hu=>k467 hu a2 a3 a4
   let p20:=fun hu=>k264 hu a3
   let p21:=nn (fun hu=>k101 hu p19 p20)
   let p22:=fun hu=>k420 hu p21
   let p23:=fun hu=>k169 hu a2
   let p24:=nn (fun hu=>k15 p22 p23 hu)
   let p25:=fun hu=>k308 p24 hu
   let p26:=nn (fun hu=>k53 hu p18 p25)
   let p27:=fun hu=>k243 p26 hu
   let p28:=fun hu=>k440 hu
   let p29:=nn (fun hu=>k466 p13 p12 hu p14 p0 p15)
   let p30:=fun hu=>k82 hu p16
   let p31:=nn (fun hu=>k442 p29 p30 hu)
   let p32:=fun hu=>k411 p31 hu
   k77 p27 p28 p32
  have k472:c 3 = 2 → c 30 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k411 a0 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k317 a0 hu
   let p5:=nn (fun hu=>k59 a2 hu p4)
   let p6:=fun hu=>k423 hu p5
   k53 p3 p6 a1
  have k473:c 27 ≠ 0 → c 59 = 0 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k182 hu a1
   let p1:=fun hu=>k116 hu a2
   let p2:=fun hu=>k258 hu a3
   let p3:=nn (fun hu=>k455 hu a0 p0 p1 p2)
   let p4:=fun hu=>k267 hu p3
   let p5:=fun hu=>k95 hu p3
   let p6:=fun hu=>k467 hu a2 a3 a4
   let p7:=fun hu=>k264 hu a3
   let p8:=nn (fun hu=>k101 hu p6 p7)
   let p9:=fun hu=>k130 hu p8
   let p10:=fun hu=>k435 hu
   let p11:=nn (fun hu=>k456 a0 hu p0 p1 p2)
   let p12:=fun hu=>k162 hu p11
   let p13:=nn (fun hu=>k2 hu p10 p12)
   let p14:=fun hu=>k343 p13 hu
   let p15:=fun hu=>k420 hu p8
   let p16:=fun hu=>k169 hu a2
   let p17:=nn (fun hu=>k15 p15 p16 hu)
   let p18:=fun hu=>k308 p17 hu
   let p19:=fun hu=>k472 hu p18 p9
   let p20:=nn (fun hu=>k8 p14 hu p19)
   let p21:=fun hu=>k316 p20 hu
   let p22:=nn (fun hu=>k59 p9 p21 hu)
   let p23:=fun hu=>k419 hu p22
   let p24:=fun hu=>k443 hu p4 p5 p23 p21
   let p25:=fun hu=>k471 hu a1 a2 a3 a4
   let p26:=nn (fun hu=>k85 hu p24 p25)
   let p27:=fun hu=>k412 hu a1
   let p28:=fun hu=>k463 hu p11 p21
   let p29:=nn (fun hu=>k13 p28 hu p23)
   let p30:=fun hu=>k173 hu p29
   let p31:=fun hu=>k385 hu a3
   let p32:=nn (fun hu=>k465 p26 hu p27 p30 p31)
   let p33:=fun hu=>k458 hu p27 p30 p31
   k444 p32 p33 a4
  have k474:c 35 ≠ 1 → c 54 ≠ 0 → c 27 ≠ 2 → c 50 ≠ 2 → c 57 ≠ 0 → c 35 ≠ 0 → c 40 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k59 a5 a0 hu)
   let p1:=fun hu=>k419 hu p0
   let p2:=fun hu=>k443 hu a2 a1 p1 a0
   let p3:=nn (fun hu=>k85 hu p2 a3)
   let p4:=fun hu=>k144 hu p3
   let p5:=nn (fun hu=>k13 p4 hu p1)
   let p6:=fun hu=>k173 hu p5
   let p7:=nn (fun hu=>k465 p3 hu a4 p6 a6)
   let p8:=fun hu=>k458 hu a4 p6 a6
   k444 p7 p8 a7
  have k475:c 59 = 0 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k473 hu a0 a1 a2 a3)
   let p1:=fun hu=>k265 p0 hu
   let p2:=fun hu=>k45 p0 hu
   let p3:=fun hu=>k471 hu a0 a1 a2 a3
   let p4:=fun hu=>k412 hu a0
   let p5:=fun hu=>k467 hu a1 a2 a3
   let p6:=fun hu=>k264 hu a2
   let p7:=nn (fun hu=>k101 hu p5 p6)
   let p8:=fun hu=>k130 hu p7
   let p9:=fun hu=>k385 hu a2
   let p10:=nn (fun hu=>k474 hu p1 p2 p3 p4 p8 p9 a3)
   let p11:=fun hu=>k418 hu p10
   let p12:=fun hu=>k316 hu p10
   let p13:=fun hu=>k420 hu p7
   let p14:=fun hu=>k169 hu a1
   let p15:=nn (fun hu=>k15 p13 p14 hu)
   let p16:=fun hu=>k308 p15 hu
   let p17:=fun hu=>k472 hu p16 p8
   let p18:=nn (fun hu=>k8 hu p12 p17)
   let p19:=fun hu=>k396 p18 hu
   let p20:=fun hu=>k325 p0 hu
   let p21:=fun hu=>k442 hu p20 p17
   let p22:=nn (fun hu=>k27 p19 p21 hu)
   let p23:=fun hu=>k142 hu p22
   let p24:=nn (fun hu=>k13 hu p11 p23)
   let p25:=fun hu=>k144 p24 hu
   let p26:=fun hu=>k231 hu p0
   let p27:=fun hu=>k342 hu p22
   let p28:=nn (fun hu=>k10 p26 hu p27)
   let p29:=fun hu=>k241 p28 hu
   k85 p25 p29 p3
  have k476:c 27 = 0 → c 50 ≠ 2 → c 35 = 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k418 hu a2
   let p1:=fun hu=>k316 hu a2
   let p2:=nn (fun hu=>k8 hu p1 a3)
   let p3:=fun hu=>k396 p2 hu
   let p4:=fun hu=>k325 a0 hu
   let p5:=fun hu=>k442 hu p4 a3
   let p6:=nn (fun hu=>k27 p3 p5 hu)
   let p7:=fun hu=>k142 hu p6
   let p8:=nn (fun hu=>k13 hu p0 p7)
   let p9:=fun hu=>k144 p8 hu
   let p10:=fun hu=>k231 hu a0
   let p11:=fun hu=>k342 hu p6
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k241 p12 hu
   k85 p9 p13 a1
  have k477:c 50 ≠ 2 → c 35 = 1 → c 57 ≠ 2 → c 3 ≠ 2 → c 2 ≠ 0 → c 33 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k476 hu a0 a1 a3
   let p1:=fun hu=>k316 hu a1
   let p2:=nn (fun hu=>k8 hu p1 a3)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k435 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k258 hu a6
   let p8:=nn (fun hu=>k456 p0 p6 hu a5 p7)
   let p9:=fun hu=>k367 p8 hu
   let p10:=fun hu=>k385 hu a6
   let p11:=nn (fun hu=>k69 p9 hu p10)
   let p12:=fun hu=>k348 p11 hu
   let p13:=nn (fun hu=>k98 hu p12 a2)
   let p14:=fun hu=>k285 hu p13
   let p15:=fun hu=>k110 hu p11
   let p16:=fun hu=>k450 hu a0 p14 p15
   let p17:=fun hu=>k418 hu a1
   let p18:=nn (fun hu=>k6 a4 p15 hu)
   let p19:=fun hu=>k174 p18 hu
   k13 p16 p17 p19
  have k478:c 27 ≠ 0 → c 35 = 1 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k316 hu a1
   let p1:=fun hu=>k131 a1 hu
   let p2:=fun hu=>k264 hu a3
   let p3:=nn (fun hu=>k101 hu p1 p2)
   let p4:=fun hu=>k420 hu p3
   let p5:=fun hu=>k169 hu a2
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k308 p6 hu
   let p8:=fun hu=>k60 hu a1
   let p9:=fun hu=>k472 hu p7 p8
   let p10:=nn (fun hu=>k8 hu p0 p9)
   let p11:=fun hu=>k343 hu p10
   let p12:=fun hu=>k435 hu
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k162 p13 hu
   let p15:=fun hu=>k116 hu a2
   let p16:=fun hu=>k258 hu a3
   let p17:=nn (fun hu=>k456 a0 p14 hu p15 p16)
   let p18:=fun hu=>k367 p17 hu
   let p19:=fun hu=>k385 hu a3
   let p20:=nn (fun hu=>k69 p18 hu p19)
   let p21:=fun hu=>k348 p20 hu
   let p22:=fun hu=>k475 hu a2 a3 a4
   let p23:=fun hu=>k432 hu
   let p24:=nn (fun hu=>k100 p22 p23 hu)
   let p25:=fun hu=>k413 hu p24
   let p26:=nn (fun hu=>k98 hu p21 p25)
   let p27:=fun hu=>k285 hu p26
   let p28:=fun hu=>k291 hu p3
   let p29:=nn (fun hu=>k477 hu a1 p25 p9 p28 p15 a3)
   let p30:=fun hu=>k314 hu p29
   let p31:=nn (fun hu=>k19 p27 hu p30)
   let p32:=fun hu=>k218 hu p31
   let p33:=fun hu=>k153 hu p26
   let p34:=fun hu=>k437 hu
   let p35:=nn (fun hu=>k93 p33 p34 hu)
   let p36:=fun hu=>k336 hu p35
   let p37:=nn (fun hu=>k18 hu p32 p36)
   let p38:=fun hu=>k309 p37 hu
   let p39:=fun hu=>k355 p29 hu
   let p40:=nn (fun hu=>k97 p38 hu p39)
   let p41:=fun hu=>k301 hu p40
   let p42:=fun hu=>k321 hu a2
   let p43:=fun hu=>k448 hu p38 p42 a4
   let p44:=nn (fun hu=>k28 hu p41 p43)
   let p45:=fun hu=>k137 hu p44
   let p46:=fun hu=>k242 hu p29
   let p47:=nn (fun hu=>k10 p45 hu p46)
   let p48:=fun hu=>k232 p47 hu
   let p49:=fun hu=>k225 p44 hu
   let p50:=nn (fun hu=>k57 p49 p15 hu)
   let p51:=fun hu=>k409 hu p50
   k43 a0 p48 p51
  have k479:c 35 = 1 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k478 hu a0 a1 a2 a3)
   let p1:=fun hu=>k265 p0 hu
   let p2:=fun hu=>k131 a0 hu
   let p3:=fun hu=>k264 hu a2
   let p4:=nn (fun hu=>k101 hu p2 p3)
   let p5:=fun hu=>k420 hu p4
   let p6:=fun hu=>k169 hu a1
   let p7:=nn (fun hu=>k15 p5 p6 hu)
   let p8:=fun hu=>k308 p7 hu
   let p9:=fun hu=>k60 hu a0
   let p10:=fun hu=>k472 hu p8 p9
   let p11:=nn (fun hu=>k476 p0 hu a0 p10)
   let p12:=fun hu=>k242 hu p11
   let p13:=fun hu=>k116 hu a1
   let p14:=nn (fun hu=>k470 p0 hu p12 p13)
   let p15:=fun hu=>k300 p14 hu
   let p16:=fun hu=>k355 p11 hu
   let p17:=nn (fun hu=>k97 p15 hu p16)
   let p18:=nn (fun hu=>k444 p17 hu a3)
   let p19:=fun hu=>k314 hu p11
   let p20:=fun hu=>k385 hu a2
   let p21:=nn (fun hu=>k469 p18 p19 hu p20)
   let p22:=fun hu=>k347 hu p21
   let p23:=nn (fun hu=>k69 p22 hu p20)
   let p24:=fun hu=>k368 hu p23
   let p25:=fun hu=>k475 hu a1 a2 a3
   let p26:=fun hu=>k432 hu
   let p27:=nn (fun hu=>k100 p25 p26 hu)
   let p28:=fun hu=>k183 hu p27
   let p29:=nn (fun hu=>k11 hu p24 p28)
   let p30:=fun hu=>k425 hu p29
   let p31:=fun hu=>k258 hu a2
   let p32:=nn (fun hu=>k3 p30 hu p31)
   let p33:=fun hu=>k304 p32 hu
   let p34:=fun hu=>k283 p29 hu
   let p35:=fun hu=>k431 hu
   let p36:=nn (fun hu=>k21 p34 p35 hu)
   let p37:=fun hu=>k319 p36 hu
   k94 p1 p33 p37
  have k480:c 6 = 0 → c 54 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k425 hu a0
   let p1:=nn (fun hu=>k3 p0 hu a2)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k283 a0 hu
   let p4:=fun hu=>k431 hu
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k319 p5 hu
   k94 a1 p2 p6
  have k481:c 27 = 0 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a1 a2 a3
   let p1:=fun hu=>k265 a0 hu
   let p2:=fun hu=>k45 a0 hu
   let p3:=fun hu=>k258 hu a2
   let p4:=fun hu=>k480 hu p1 p3
   let p5:=fun hu=>k475 hu a1 a2 a3
   let p6:=fun hu=>k432 hu
   let p7:=nn (fun hu=>k100 p5 p6 hu)
   let p8:=fun hu=>k183 hu p7
   let p9:=nn (fun hu=>k11 p4 hu p8)
   let p10:=fun hu=>k368 p9 hu
   let p11:=fun hu=>k385 hu a2
   let p12:=nn (fun hu=>k69 hu p10 p11)
   let p13:=fun hu=>k347 p12 hu
   let p14:=fun hu=>k467 hu a1 a2 a3
   let p15:=fun hu=>k264 hu a2
   let p16:=nn (fun hu=>k101 hu p14 p15)
   let p17:=fun hu=>k130 hu p16
   let p18:=nn (fun hu=>k474 p0 p1 p2 hu p13 p17 p11 a3)
   let p19:=fun hu=>k242 hu p18
   let p20:=fun hu=>k116 hu a1
   let p21:=nn (fun hu=>k470 a0 hu p19 p20)
   let p22:=fun hu=>k300 p21 hu
   let p23:=fun hu=>k314 hu p18
   let p24:=fun hu=>k469 hu p23 p13 p11
   let p25:=fun hu=>k444 hu p24 a3
   let p26:=fun hu=>k355 p18 hu
   k97 p22 p25 p26
  have k482:c 6 ≠ 0 → c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a1 a2 a3
   let p1:=fun hu=>k481 hu a1 a2 a3
   let p2:=fun hu=>k116 hu a1
   let p3:=fun hu=>k258 hu a2
   let p4:=nn (fun hu=>k455 hu p1 a0 p2 p3)
   let p5:=fun hu=>k95 hu p4
   let p6:=fun hu=>k267 hu p4
   let p7:=nn (fun hu=>k456 p1 hu a0 p2 p3)
   let p8:=fun hu=>k82 hu p7
   let p9:=fun hu=>k467 hu a1 a2 a3
   let p10:=fun hu=>k264 hu a2
   let p11:=nn (fun hu=>k101 hu p9 p10)
   let p12:=fun hu=>k130 hu p11
   let p13:=nn (fun hu=>k59 p12 p0 hu)
   let p14:=fun hu=>k317 hu p13
   let p15:=fun hu=>k442 hu p8 p14
   let p16:=nn (fun hu=>k466 p1 hu p15 a0 p2 p3)
   let p17:=fun hu=>k242 p16 hu
   let p18:=fun hu=>k475 hu a1 a2 a3
   let p19:=fun hu=>k432 hu
   let p20:=nn (fun hu=>k100 p18 p19 hu)
   let p21:=fun hu=>k183 hu p20
   let p22:=nn (fun hu=>k11 a0 hu p21)
   let p23:=fun hu=>k368 p22 hu
   let p24:=fun hu=>k385 hu a2
   let p25:=nn (fun hu=>k69 hu p23 p24)
   let p26:=fun hu=>k347 p25 hu
   k474 p0 p5 p6 p17 p26 p12 p24 a3
  have k483:c 61 = 1 → c 62 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k482 hu a0 a1 a2)
   let p1:=fun hu=>k367 p0 hu
   let p2:=fun hu=>k385 hu a1
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k348 p3 hu
   let p5:=fun hu=>k475 hu a0 a1 a2
   let p6:=fun hu=>k432 hu
   let p7:=nn (fun hu=>k100 p5 p6 hu)
   let p8:=fun hu=>k413 hu p7
   let p9:=nn (fun hu=>k98 hu p4 p8)
   let p10:=fun hu=>k285 hu p9
   let p11:=fun hu=>k467 hu a0 a1 a2
   let p12:=fun hu=>k264 hu a1
   let p13:=nn (fun hu=>k101 hu p11 p12)
   let p14:=fun hu=>k291 hu p13
   let p15:=fun hu=>k110 hu p3
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k19 p10 hu p17)
   let p19:=fun hu=>k218 hu p18
   let p20:=fun hu=>k153 hu p9
   let p21:=fun hu=>k437 hu
   let p22:=nn (fun hu=>k93 p20 p21 hu)
   let p23:=fun hu=>k336 hu p22
   let p24:=nn (fun hu=>k18 hu p19 p23)
   let p25:=fun hu=>k309 p24 hu
   let p26:=fun hu=>k321 hu a0
   let p27:=fun hu=>k448 hu p25 p26 a2
   let p28:=fun hu=>k258 hu a1
   let p29:=nn (fun hu=>k480 p0 hu p28)
   let p30:=fun hu=>k345 p29 hu
   let p31:=fun hu=>k434 hu
   let p32:=nn (fun hu=>k96 p30 p31 hu)
   let p33:=fun hu=>k252 hu p32
   let p34:=fun hu=>k481 hu a0 a1 a2
   let p35:=fun hu=>k479 hu a0 a1 a2
   let p36:=fun hu=>k116 hu a0
   let p37:=fun hu=>k449 hu p27 p33 p34 p35 p36
   let p38:=nn (fun hu=>k97 p25 p37 hu)
   let p39:=fun hu=>k355 hu p38
   let p40:=fun hu=>k450 hu p39 p10 p15
   let p41:=fun hu=>k452 hu p39 p27 p33 p34 p36
   let p42:=fun hu=>k130 hu p13
   let p43:=nn (fun hu=>k59 p42 p35 hu)
   let p44:=fun hu=>k419 hu p43
   k13 p40 p41 p44
  have k484:c 8 = 2 → c 35 ≠ 1 → c 48 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k446 a2 hu p0)
   let p2:=fun hu=>k419 a0 hu
   let p3:=nn (fun hu=>k59 hu a1 p2)
   k315 p1 p3
  have k485:c 50 = 2 → c 56 ≠ 1 → c 57 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 a0 hu
   let p1:=nn (fun hu=>k97 hu a1 p0)
   let p2:=fun hu=>k309 hu p1
   let p3:=fun hu=>k285 hu a2
   let p4:=fun hu=>k314 hu a0
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k218 hu p5
   let p7:=fun hu=>k153 hu a2
   let p8:=fun hu=>k437 hu
   let p9:=nn (fun hu=>k93 p7 p8 hu)
   let p10:=fun hu=>k336 hu p9
   k18 p2 p6 p10
  have k486:c 35 ≠ 1 → c 48 = 0 → c 17 ≠ 2 → c 48 ≠ 2 → c 57 = 0 → c 33 ≠ 1 → c 2 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k449 hu a2 a3 a7 a0 a5
   let p1:=fun hu=>k485 hu p0 a4
   let p2:=fun hu=>k285 hu a4
   let p3:=fun hu=>k450 hu p1 p2 a6
   let p4:=fun hu=>k452 hu p1 a2 a3 a7 a5
   let p5:=fun hu=>k484 hu a0 a1
   k13 p3 p4 p5
  have k487:c 6 = 0 → c 27 ≠ 0 → c 33 ≠ 0 → c 62 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k425 hu a0
   let p1:=fun hu=>k258 hu a3
   let p2:=nn (fun hu=>k3 p0 hu p1)
   let p3:=fun hu=>k390 p2 hu
   let p4:=nn (fun hu=>k57 a2 p3 hu)
   let p5:=fun hu=>k409 hu p4
   let p6:=nn (fun hu=>k43 a1 hu p5)
   let p7:=fun hu=>k232 hu p6
   let p8:=fun hu=>k326 p6 hu
   let p9:=nn (fun hu=>k480 a0 hu p1)
   let p10:=fun hu=>k345 p9 hu
   let p11:=fun hu=>k434 hu
   let p12:=nn (fun hu=>k96 p10 p11 hu)
   let p13:=fun hu=>k252 hu p12
   let p14:=nn (fun hu=>k81 hu p8 p13)
   let p15:=fun hu=>k227 hu p4
   let p16:=fun hu=>k367 a0 hu
   let p17:=fun hu=>k385 hu a3
   let p18:=nn (fun hu=>k69 p16 hu p17)
   let p19:=fun hu=>k348 p18 hu
   let p20:=fun hu=>k182 a0 hu
   let p21:=fun hu=>k432 hu
   let p22:=nn (fun hu=>k100 p20 p21 hu)
   let p23:=fun hu=>k413 hu p22
   let p24:=nn (fun hu=>k98 hu p19 p23)
   let p25:=fun hu=>k110 hu p18
   let p26:=nn (fun hu=>k486 hu p14 p15 p13 p24 p3 p25 a1)
   let p27:=fun hu=>k161 hu p14
   let p28:=fun hu=>k435 hu
   let p29:=nn (fun hu=>k2 p27 p28 hu)
   let p30:=fun hu=>k344 p29 hu
   let p31:=fun hu=>k131 p26 hu
   let p32:=fun hu=>k264 hu a3
   let p33:=nn (fun hu=>k101 hu p31 p32)
   let p34:=fun hu=>k291 hu p33
   let p35:=nn (fun hu=>k477 hu p26 p23 p30 p34 p3 a3)
   let p36:=fun hu=>k242 hu p35
   let p37:=nn (fun hu=>k10 hu p7 p36)
   let p38:=nn (fun hu=>k485 p35 hu p24)
   let p39:=fun hu=>k301 hu p38
   let p40:=nn (fun hu=>k28 hu p39 p15)
   k137 p37 p40
  have k488:c 57 = 0 → c 6 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k69 p0 hu a2)
   let p2:=fun hu=>k368 hu p1
   let p3:=fun hu=>k412 a0 hu
   let p4:=fun hu=>k432 hu
   let p5:=nn (fun hu=>k100 p3 p4 hu)
   let p6:=fun hu=>k183 hu p5
   k11 a1 p2 p6
  have k489:c 56 = 0 → c 17 ≠ 1 → c 37 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a3)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k300 hu a0
   let p4:=nn (fun hu=>k28 p3 a1 hu)
   let p5:=fun hu=>k352 p4 hu
   k64 a2 p2 p5
  have k490:c 47 = 2 → c 31 ≠ 1 → c 24 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 1 → c 38 ≠ 2 → c 19 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k129 hu a0
   let p1:=nn (fun hu=>k58 hu a4 p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k361 hu p1
   let p4:=nn (fun hu=>k47 p3 hu a7)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k32 a6 p5 hu)
   let p7:=fun hu=>k197 hu p6
   let p8:=nn (fun hu=>k29 p2 hu p7)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k209 p8 hu
   let p11:=fun hu=>k406 hu a0
   let p12:=nn (fun hu=>k75 hu p10 p11)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k220 hu p12
   let p15:=nn (fun hu=>k54 p14 a1 hu)
   let p16:=fun hu=>k279 hu p15
   let p17:=nn (fun hu=>k51 a3 hu p16)
   let p18:=fun hu=>k199 hu p17
   let p19:=nn (fun hu=>k16 p13 p18 hu)
   let p20:=fun hu=>k290 p19 hu
   let p21:=nn (fun hu=>k23 hu p9 p20)
   let p22:=fun hu=>k356 p21 hu
   let p23:=fun hu=>k213 p19 hu
   let p24:=nn (fun hu=>k40 a2 hu p23)
   let p25:=fun hu=>k180 p24 hu
   k65 p22 p25 a5
  have k491:c 18 = 2 → c 34 ≠ 1 → c 19 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k361 hu p1
   let p3:=fun hu=>k197 a0 hu
   let p4:=nn (fun hu=>k32 a2 hu p3)
   let p5:=fun hu=>k125 p4 hu
   k47 p2 p5 a3
  have k492:c 38 = 0 → c 29 ≠ 2 → c 10 ≠ 0 → c 15 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k23 p0 a3 hu)
   let p2:=fun hu=>k290 hu p1
   let p3:=nn (fun hu=>k16 a2 hu p2)
   let p4:=fun hu=>k199 p3 hu
   let p5:=nn (fun hu=>k51 hu p4 a1)
   let p6:=fun hu=>k193 p5 hu
   let p7:=fun hu=>k179 hu a0
   let p8:=fun hu=>k212 p3 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k378 p9 hu
   k61 p6 a4 p10
  have k493:c 29 ≠ 2 → c 10 ≠ 0 → c 15 ≠ 1 → c 49 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k492 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k65 p0 hu a4)
   let p2:=fun hu=>k374 p1 hu
   let p3:=nn (fun hu=>k83 a3 p2 hu)
   let p4:=fun hu=>k276 hu p3
   let p5:=nn (fun hu=>k61 hu a5 p4)
   let p6:=fun hu=>k193 hu p5
   let p7:=nn (fun hu=>k51 p6 hu a0)
   let p8:=fun hu=>k199 hu p7
   let p9:=fun hu=>k376 hu p5
   let p10:=fun hu=>k180 hu p1
   let p11:=nn (fun hu=>k40 p9 p10 hu)
   let p12:=fun hu=>k213 hu p11
   k16 a1 p8 p12
  have k494:c 45 = 0 → c 15 ≠ 1 → c 49 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k245 hu a0
   let p2:=nn (fun hu=>k493 hu p1 a1 a2 a3 a4)
   let p3:=fun hu=>k195 p2 hu
   let p4:=nn (fun hu=>k61 hu a4 p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=nn (fun hu=>k70 p5 hu a5)
   let p7:=fun hu=>k359 p6 hu
   let p8:=fun hu=>k248 p4 hu
   let p9:=fun hu=>k220 hu a0
   let p10:=fun hu=>k279 p2 hu
   let p11:=nn (fun hu=>k54 p9 hu p10)
   let p12:=fun hu=>k185 p11 hu
   let p13:=nn (fun hu=>k74 p8 p12 hu)
   let p14:=fun hu=>k324 hu p13
   k73 p0 p7 p14
  have k495:c 36 = 0 → c 42 ≠ 1 → c 31 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k223 a0 hu
   let p2:=nn (fun hu=>k70 p1 hu a3)
   let p3:=fun hu=>k359 p2 hu
   let p4:=nn (fun hu=>k73 p0 p3 hu)
   let p5:=fun hu=>k156 hu p4
   let p6:=nn (fun hu=>k71 hu a1 p5)
   let p7:=fun hu=>k271 hu p6
   let p8:=fun hu=>k248 a0 hu
   let p9:=fun hu=>k324 p4 hu
   let p10:=nn (fun hu=>k74 p8 hu p9)
   let p11:=fun hu=>k185 hu p10
   k54 p7 p11 a2
  have k496:c 42 ≠ 1 → c 18 = 1 → c 49 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k235 hu a1
   let p2:=fun hu=>k494 hu p1 a2 a3 a4 a5
   let p3:=fun hu=>k209 a1 hu
   let p4:=nn (fun hu=>k75 p2 p3 hu)
   let p5:=fun hu=>k222 hu p4
   let p6:=fun hu=>k495 hu a0 p5 a5
   let p7:=nn (fun hu=>k61 p6 a4 hu)
   let p8:=fun hu=>k195 hu p7
   let p9:=nn (fun hu=>k493 p8 hu p1 a2 a3 a4)
   let p10:=fun hu=>k198 p9 hu
   let p11:=nn (fun hu=>k51 p10 hu p8)
   let p12:=fun hu=>k278 p11 hu
   let p13:=nn (fun hu=>k54 hu p12 p5)
   let p14:=fun hu=>k184 p13 hu
   let p15:=fun hu=>k250 p7 hu
   let p16:=nn (fun hu=>k74 p14 hu p15)
   let p17:=fun hu=>k323 hu p16
   let p18:=fun hu=>k271 p13 hu
   let p19:=nn (fun hu=>k71 p18 a0 hu)
   let p20:=fun hu=>k156 p19 hu
   k73 p0 p17 p20
  have k497:c 18 = 1 → c 47 ≠ 0 → c 49 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k496 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k177 p0 hu
   let p2:=fun hu=>k235 hu a0
   let p3:=fun hu=>k494 hu p2 a2 a3 a4 a5
   let p4:=fun hu=>k209 a0 hu
   let p5:=nn (fun hu=>k75 p3 p4 hu)
   let p6:=fun hu=>k406 p5 hu
   k78 a1 p1 p6
  have k498:c 52 = 2 → c 58 = 1 → c 19 ≠ 0 → c 20 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k191 hu a1
   let p2:=fun hu=>k203 hu a0
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k370 p3 hu
   let p5:=fun hu=>k268 hu p3
   let p6:=nn (fun hu=>k33 p5 hu a3)
   let p7:=fun hu=>k380 p6 hu
   let p8:=fun hu=>k239 hu a0
   let p9:=nn (fun hu=>k36 hu p7 p8)
   let p10:=fun hu=>k399 p9 hu
   let p11:=fun hu=>k216 hu a0
   let p12:=fun hu=>k329 hu a1
   let p13:=fun hu=>k403 hu a4
   let p14:=fun hu=>k497 hu p10 p4 p11 p12 p13
   let p15:=fun hu=>k164 p6 hu
   let p16:=fun hu=>k366 hu a4
   let p17:=fun hu=>k491 hu p15 a2 p16
   let p18:=nn (fun hu=>k29 hu p14 p17)
   let p19:=fun hu=>k187 p18 hu
   let p20:=nn (fun hu=>k58 p19 p15 hu)
   let p21:=fun hu=>k129 p20 hu
   let p22:=nn (fun hu=>k78 p10 hu p21)
   let p23:=fun hu=>k177 hu p22
   let p24:=fun hu=>k208 p18 hu
   let p25:=fun hu=>k405 hu p22
   let p26:=nn (fun hu=>k75 p24 p25 hu)
   let p27:=fun hu=>k222 hu p26
   let p28:=fun hu=>k495 hu p23 p27 p13
   let p29:=nn (fun hu=>k61 p28 p12 hu)
   let p30:=fun hu=>k276 p29 hu
   let p31:=nn (fun hu=>k83 p4 hu p30)
   let p32:=fun hu=>k374 hu p31
   let p33:=nn (fun hu=>k65 hu p32 p11)
   let p34:=fun hu=>k179 hu p33
   let p35:=fun hu=>k378 hu p29
   let p36:=nn (fun hu=>k40 p34 hu p35)
   let p37:=fun hu=>k212 hu p36
   let p38:=fun hu=>k247 hu p26
   let p39:=nn (fun hu=>k16 hu p37 p38)
   let p40:=fun hu=>k198 p39 hu
   let p41:=fun hu=>k195 hu p29
   let p42:=nn (fun hu=>k51 p40 hu p41)
   let p43:=fun hu=>k278 p42 hu
   let p44:=nn (fun hu=>k54 hu p43 p27)
   let p45:=fun hu=>k184 p44 hu
   let p46:=fun hu=>k250 p29 hu
   let p47:=nn (fun hu=>k74 p45 hu p46)
   let p48:=fun hu=>k323 hu p47
   let p49:=fun hu=>k271 p44 hu
   let p50:=nn (fun hu=>k71 p49 p23 hu)
   let p51:=fun hu=>k156 p50 hu
   k73 p0 p48 p51
  have k499:c 31 = 0 → c 44 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k184 a0 hu
   let p2:=nn (fun hu=>k74 p1 hu a1)
   let p3:=fun hu=>k323 hu p2
   let p4:=fun hu=>k271 a0 hu
   let p5:=nn (fun hu=>k71 p4 a2 hu)
   let p6:=fun hu=>k156 p5 hu
   k73 p0 p3 p6
  have k500:c 52 = 0 → c 39 ≠ 2 → c 21 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu a0
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k237 hu a0
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k299 p4 hu
   k41 a3 p2 p5
  have k501:c 18 = 0 → c 47 = 1 → c 52 ≠ 2 → c 36 ≠ 1 → c 25 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k177 hu a1
   let p1:=fun hu=>k208 a0 hu
   let p2:=fun hu=>k405 hu a1
   let p3:=nn (fun hu=>k75 p1 p2 hu)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k495 hu p0 p4 a5
   let p6:=nn (fun hu=>k61 p5 a3 hu)
   let p7:=fun hu=>k195 hu p6
   let p8:=fun hu=>k250 p6 hu
   let p9:=fun hu=>k499 hu p8 p0
   let p10:=nn (fun hu=>k54 p9 hu p4)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k51 hu p11 p7)
   let p13:=fun hu=>k198 hu p12
   let p14:=fun hu=>k247 hu p3
   let p15:=nn (fun hu=>k16 p13 hu p14)
   let p16:=fun hu=>k289 p15 hu
   let p17:=fun hu=>k492 hu p7 p13 p16 a3
   let p18:=fun hu=>k234 hu a0
   let p19:=nn (fun hu=>k23 p18 p16 hu)
   let p20:=fun hu=>k358 p19 hu
   let p21:=nn (fun hu=>k65 p17 hu p20)
   let p22:=fun hu=>k394 p19 hu
   let p23:=fun hu=>k400 hu a1
   let p24:=fun hu=>k500 hu p22 p23 a4
   let p25:=nn (fun hu=>k90 p24 hu a2)
   k215 p21 p25
  have k502:c 47 = 1 → c 52 ≠ 2 → c 36 ≠ 1 → c 4 = 0 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k428 a3 hu
   let p1:=fun hu=>k296 a3 hu
   let p2:=fun hu=>k403 hu a4
   let p3:=fun hu=>k501 hu a0 a1 a2 p1 p2
   let p4:=fun hu=>k128 hu a0
   let p5:=fun hu=>k366 hu a4
   let p6:=fun hu=>k491 hu p4 p0 p5
   let p7:=nn (fun hu=>k29 p3 hu p6)
   let p8:=fun hu=>k196 p7 hu
   let p9:=nn (fun hu=>k32 p0 p8 hu)
   let p10:=fun hu=>k152 p9 hu
   let p11:=fun hu=>k400 hu a0
   let p12:=fun hu=>k500 hu p10 p11 p1
   let p13:=nn (fun hu=>k90 p12 hu a1)
   let p14:=fun hu=>k215 hu p13
   let p15:=fun hu=>k338 hu p13
   let p16:=nn (fun hu=>k67 hu p15 p10)
   let p17:=fun hu=>k392 hu p16
   let p18:=fun hu=>k235 hu p7
   let p19:=nn (fun hu=>k23 p17 p18 hu)
   let p20:=fun hu=>k358 p19 hu
   let p21:=nn (fun hu=>k65 hu p14 p20)
   let p22:=fun hu=>k177 hu a0
   let p23:=nn (fun hu=>k496 p22 p7 hu p20 a2 p2)
   k373 p21 p23
  have k503:c 31 ≠ 2 → c 42 ≠ 1 → c 49 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 1 → c 36 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k495 hu a1 a0 a6
   let p1:=nn (fun hu=>k61 p0 a5 hu)
   let p2:=fun hu=>k195 hu p1
   let p3:=nn (fun hu=>k493 p2 hu a4 a2 a3 a5)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k250 p1 hu
   let p6:=fun hu=>k499 hu p5 a1
   let p7:=nn (fun hu=>k54 p6 hu a0)
   let p8:=fun hu=>k278 hu p7
   k51 p4 p8 p2
  have k504:c 42 ≠ 1 → c 49 ≠ 0 → c 24 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 1 → c 21 ≠ 1 → c 47 ≠ 1 → c 36 ≠ 1 → c 19 ≠ 0 → c 20 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k403 hu a10
   let p1:=nn (fun hu=>k503 hu a0 a1 a3 a4 a7 p0)
   let p2:=fun hu=>k273 p1 hu
   let p3:=nn (fun hu=>k71 hu a0 p2)
   let p4:=fun hu=>k176 p3 hu
   let p5:=nn (fun hu=>k78 p4 a6 hu)
   let p6:=fun hu=>k401 hu p5
   let p7:=nn (fun hu=>k36 hu a5 p6)
   let p8:=fun hu=>k379 hu p7
   let p9:=fun hu=>k55 hu p1
   let p10:=fun hu=>k279 hu p1
   let p11:=nn (fun hu=>k493 p10 hu a4 a1 a3 a7)
   let p12:=fun hu=>k198 p11 hu
   let p13:=fun hu=>k366 hu a10
   let p14:=nn (fun hu=>k490 p5 p9 a2 p12 hu a3 a8 p13)
   let p15:=fun hu=>k164 hu p14
   k33 p8 p15 a9
  have k505:c 15 = 2 → c 21 ≠ 1 → c 58 = 1 → c 4 = 0 → c 20 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k296 a3 hu
   let p1:=fun hu=>k394 a0 hu
   let p2:=fun hu=>k500 hu p1 a1 p0
   let p3:=fun hu=>k428 a3 hu
   let p4:=fun hu=>k498 hu a2 p3 a4 a5
   let p5:=nn (fun hu=>k90 p2 hu p4)
   let p6:=fun hu=>k215 hu p5
   let p7:=fun hu=>k358 a0 hu
   let p8:=nn (fun hu=>k65 hu p6 p7)
   let p9:=fun hu=>k373 p8 hu
   let p10:=fun hu=>k179 hu p8
   let p11:=fun hu=>k26 hu a0
   let p12:=fun hu=>k329 hu a2
   let p13:=fun hu=>k502 hu p4 p12 a3 a5
   let p14:=nn (fun hu=>k504 hu p9 p10 p7 p11 a1 p13 p12 p3 a4 a5)
   let p15:=fun hu=>k294 hu p14
   let p16:=nn (fun hu=>k41 p0 p15 hu)
   let p17:=fun hu=>k299 hu p16
   let p18:=nn (fun hu=>k36 hu a1 p17)
   let p19:=fun hu=>k399 p18 hu
   let p20:=fun hu=>k403 hu a5
   let p21:=fun hu=>k497 hu p19 p9 p7 p12 p20
   let p22:=fun hu=>k236 a0 hu
   let p23:=nn (fun hu=>k29 hu p21 p22)
   let p24:=fun hu=>k187 p23 hu
   let p25:=fun hu=>k379 hu p18
   let p26:=nn (fun hu=>k33 p25 hu a4)
   let p27:=fun hu=>k164 p26 hu
   let p28:=nn (fun hu=>k78 p19 p13 hu)
   let p29:=fun hu=>k129 hu p28
   k58 p24 p27 p29
  have k506:c 25 = 2 → c 15 ≠ 2 → c 21 ≠ 1 → c 47 ≠ 1 → c 52 ≠ 2 → c 4 = 0 → c 20 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k36 hu a2 p0)
   let p2:=fun hu=>k379 hu p1
   let p3:=nn (fun hu=>k33 p2 hu a6)
   let p4:=fun hu=>k164 p3 hu
   let p5:=fun hu=>k399 p1 hu
   let p6:=nn (fun hu=>k78 p5 a3 hu)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k58 hu p4 p7)
   let p9:=fun hu=>k187 hu p8
   let p10:=fun hu=>k167 a0 hu
   let p11:=fun hu=>k42 hu a0
   let p12:=fun hu=>k500 hu p10 a2 p11
   let p13:=nn (fun hu=>k90 p12 hu a4)
   let p14:=fun hu=>k338 hu p13
   let p15:=nn (fun hu=>k67 hu p14 p10)
   let p16:=fun hu=>k392 hu p15
   let p17:=nn (fun hu=>k23 p16 hu a1)
   let p18:=fun hu=>k235 p17 hu
   let p19:=fun hu=>k428 a5 hu
   let p20:=fun hu=>k491 hu p4 p19 a7
   k29 p9 p18 p20
  have k507:c 34 ≠ 1 → c 15 = 1 → c 42 ≠ 1 → c 47 ≠ 1 → c 36 ≠ 1 → c 19 ≠ 0 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k235 a1 hu
   let p1:=fun hu=>k366 hu a6
   let p2:=fun hu=>k491 hu a0 a5 p1
   let p3:=nn (fun hu=>k29 hu p0 p2)
   let p4:=fun hu=>k187 p3 hu
   let p5:=nn (fun hu=>k58 p4 a0 hu)
   let p6:=fun hu=>k129 p5 hu
   let p7:=nn (fun hu=>k78 hu a3 p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=nn (fun hu=>k71 p8 a2 hu)
   let p10:=fun hu=>k273 hu p9
   let p11:=fun hu=>k403 hu a6
   let p12:=fun hu=>k495 hu a2 p10 p11
   let p13:=nn (fun hu=>k61 p12 a4 hu)
   let p14:=fun hu=>k250 p13 hu
   let p15:=fun hu=>k499 hu p14 a2
   let p16:=nn (fun hu=>k54 p15 hu p10)
   let p17:=fun hu=>k278 hu p16
   let p18:=fun hu=>k195 hu p13
   let p19:=nn (fun hu=>k51 hu p17 p18)
   let p20:=fun hu=>k198 hu p19
   let p21:=fun hu=>k289 hu a1
   let p22:=fun hu=>k208 p3 hu
   let p23:=fun hu=>k221 p16 hu
   let p24:=nn (fun hu=>k75 p22 p23 hu)
   let p25:=fun hu=>k247 hu p24
   k16 p20 p21 p25
  have k508:c 15 = 1 → c 42 ≠ 1 → c 21 ≠ 1 → c 47 ≠ 1 → c 36 ≠ 1 → c 19 ≠ 0 → c 20 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k507 hu a0 a1 a3 a4 a5 a7)
   let p1:=fun hu=>k164 hu p0
   let p2:=nn (fun hu=>k33 hu p1 a6)
   let p3:=fun hu=>k379 p2 hu
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k401 p4 hu
   let p6:=nn (fun hu=>k78 hu a3 p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=nn (fun hu=>k71 p7 a1 hu)
   let p9:=fun hu=>k273 hu p8
   let p10:=fun hu=>k403 hu a7
   let p11:=fun hu=>k495 hu a1 p9 p10
   let p12:=nn (fun hu=>k61 p11 a4 hu)
   let p13:=fun hu=>k250 p12 hu
   let p14:=fun hu=>k499 hu p13 a1
   let p15:=nn (fun hu=>k54 p14 hu p9)
   let p16:=fun hu=>k278 hu p15
   let p17:=fun hu=>k195 hu p12
   let p18:=nn (fun hu=>k51 hu p16 p17)
   let p19:=fun hu=>k198 hu p18
   let p20:=fun hu=>k289 hu a0
   let p21:=fun hu=>k404 hu p6
   let p22:=fun hu=>k221 p15 hu
   let p23:=nn (fun hu=>k75 p21 p22 hu)
   let p24:=fun hu=>k247 hu p23
   k16 p19 p20 p24
  have k509:c 21 ≠ 1 → c 58 = 1 → c 4 = 0 → c 20 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k428 a2 hu
   let p1:=fun hu=>k498 hu a1 p0 a3 a4
   let p2:=fun hu=>k329 hu a1
   let p3:=fun hu=>k502 hu p1 p2 a2 a4
   let p4:=fun hu=>k296 a2 hu
   let p5:=fun hu=>k505 hu a0 a1 a2 a3 a4
   let p6:=fun hu=>k366 hu a4
   let p7:=fun hu=>k506 hu p5 a0 p3 p1 a2 a3 p6
   let p8:=nn (fun hu=>k41 p4 hu p7)
   let p9:=fun hu=>k294 p8 hu
   let p10:=fun hu=>k508 hu p9 a0 p3 p2 p0 a3 a4
   let p11:=nn (fun hu=>k23 hu p10 p5)
   let p12:=fun hu=>k234 p11 hu
   let p13:=fun hu=>k392 p11 hu
   let p14:=fun hu=>k166 p8 hu
   let p15:=nn (fun hu=>k67 p13 p14 hu)
   let p16:=fun hu=>k152 hu p15
   let p17:=nn (fun hu=>k32 p0 hu p16)
   let p18:=fun hu=>k196 hu p17
   let p19:=nn (fun hu=>k29 p12 p18 hu)
   let p20:=nn (fun hu=>k491 p19 hu p0 p6)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k33 hu p21 a3)
   let p23:=fun hu=>k379 p22 hu
   let p24:=nn (fun hu=>k36 p23 a0 hu)
   let p25:=fun hu=>k401 p24 hu
   let p26:=nn (fun hu=>k78 hu p3 p25)
   let p27:=fun hu=>k404 hu p26
   let p28:=fun hu=>k210 p19 hu
   let p29:=nn (fun hu=>k75 p27 hu p28)
   let p30:=fun hu=>k221 hu p29
   let p31:=fun hu=>k176 hu p26
   let p32:=nn (fun hu=>k71 p31 p9 hu)
   let p33:=fun hu=>k273 hu p32
   let p34:=nn (fun hu=>k54 hu p30 p33)
   let p35:=fun hu=>k403 hu a4
   let p36:=fun hu=>k495 hu p9 p33 p35
   let p37:=nn (fun hu=>k61 p36 p2 hu)
   let p38:=fun hu=>k250 p37 hu
   k499 p34 p38 p9
  have k510:c 10 = 0 → c 24 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k40 p0 hu a1)
   let p2:=fun hu=>k180 p1 hu
   let p3:=fun hu=>k288 a0 hu
   let p4:=nn (fun hu=>k23 p3 a3 hu)
   let p5:=fun hu=>k358 p4 hu
   k65 a2 p2 p5
  have k511:c 10 = 2 → c 45 ≠ 0 → c 18 ≠ 2 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k23 hu a3 p0)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k247 a0 hu
   let p4:=nn (fun hu=>k75 a1 hu p3)
   let p5:=fun hu=>k209 hu p4
   k29 p2 p5 a2
  have k512:c 35 = 1 → c 30 ≠ 2 → c 50 ≠ 2 → c 5 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k60 hu a0
   let p1:=fun hu=>k472 hu a1 p0
   let p2:=fun hu=>k476 hu a2 a0 p1
   let p3:=nn (fun hu=>k43 p2 a4 hu)
   let p4:=fun hu=>k233 hu p3
   let p5:=nn (fun hu=>k10 a3 hu p4)
   let p6:=fun hu=>k241 p5 hu
   let p7:=nn (fun hu=>k85 hu p6 a2)
   let p8:=fun hu=>k144 hu p7
   let p9:=fun hu=>k418 hu a0
   let p10:=fun hu=>k316 hu a0
   let p11:=nn (fun hu=>k8 hu p10 p1)
   let p12:=fun hu=>k396 p11 hu
   let p13:=fun hu=>k341 p5 hu
   let p14:=nn (fun hu=>k27 p12 p13 hu)
   let p15:=fun hu=>k142 hu p14
   k13 p8 p9 p15
  have k513:c 50 = 0 → c 40 ≠ 2 → c 57 ≠ 0 → c 35 ≠ 1 → c 60 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k465 a0 a5 a2 hu a1)
   let p1:=fun hu=>k292 p0 hu
   let p2:=nn (fun hu=>k101 hu p1 a4)
   let p3:=fun hu=>k130 hu p2
   let p4:=fun hu=>k144 hu a0
   let p5:=fun hu=>k173 p0 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k419 p6 hu
   k59 p3 a3 p7
  have k514:c 40 = 2 → c 62 ≠ 1 → c 61 ≠ 2 → c 27 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=nn (fun hu=>k105 hu a1 p0)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k407 a3 hu
   let p4:=fun hu=>k133 hu p1
   let p5:=nn (fun hu=>k102 p4 hu a2)
   let p6:=fun hu=>k116 hu p5
   let p7:=nn (fun hu=>k57 p3 p6 hu)
   let p8:=fun hu=>k391 hu p7
   let p9:=nn (fun hu=>k3 p2 hu p8)
   let p10:=fun hu=>k265 a3 hu
   let p11:=fun hu=>k480 hu p10 p8
   let p12:=fun hu=>k369 hu a0
   let p13:=nn (fun hu=>k11 p11 hu p12)
   k426 p9 p13
  have k515:c 9 = 2 → c 60 ≠ 0 → c 2 ≠ 2 → c 27 = 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k422 a0 hu
   let p1:=nn (fun hu=>k101 a1 hu p0)
   let p2:=fun hu=>k263 p1 hu
   let p3:=fun hu=>k292 hu p1
   let p4:=nn (fun hu=>k6 hu p3 a2)
   let p5:=fun hu=>k280 p4 hu
   let p6:=fun hu=>k170 a0 hu
   let p7:=fun hu=>k514 hu p2 p6 a3
   let p8:=nn (fun hu=>k462 p5 a4 hu p3 p7)
   let p9:=nn (fun hu=>k488 p8 hu p7)
   let p10:=fun hu=>k265 a3 hu
   let p11:=nn (fun hu=>k480 p9 p10 hu)
   let p12:=fun hu=>k258 p11 hu
   let p13:=nn (fun hu=>k105 hu p2 p12)
   let p14:=fun hu=>k133 hu p13
   let p15:=fun hu=>k407 a3 hu
   let p16:=fun hu=>k391 p11 hu
   let p17:=nn (fun hu=>k57 p15 hu p16)
   let p18:=fun hu=>k116 p17 hu
   k102 p14 p18 p6
  have k516:c 47 = 0 → c 10 = 1 → c 21 ≠ 2 → c 42 ≠ 2 → c 45 ≠ 1 → c 34 ≠ 1 → c 38 ≠ 0 → c 64 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k176 hu a0
   let p1:=nn (fun hu=>k71 p0 hu a3)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k404 hu a0
   let p4:=nn (fun hu=>k75 p3 a4 hu)
   let p5:=fun hu=>k222 hu p4
   let p6:=nn (fun hu=>k54 hu p2 p5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=fun hu=>k438 hu
   let p9:=fun hu=>k155 p1 hu
   let p10:=nn (fun hu=>k73 p8 p9 hu)
   let p11:=fun hu=>k324 p10 hu
   let p12:=nn (fun hu=>k74 p7 hu p11)
   let p13:=fun hu=>k249 hu p12
   let p14:=fun hu=>k277 hu p6
   let p15:=fun hu=>k199 a1 hu
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=fun hu=>k195 p16 hu
   let p18:=nn (fun hu=>k61 hu p13 p17)
   let p19:=fun hu=>k328 p18 hu
   let p20:=fun hu=>k399 hu a0
   let p21:=nn (fun hu=>k36 p20 hu a2)
   let p22:=fun hu=>k380 hu p21
   let p23:=fun hu=>k127 hu a0
   let p24:=nn (fun hu=>k58 p23 a5 hu)
   let p25:=fun hu=>k165 hu p24
   let p26:=nn (fun hu=>k33 hu p22 p25)
   let p27:=fun hu=>k268 p26 hu
   let p28:=fun hu=>k274 p18 hu
   let p29:=fun hu=>k376 hu p18
   let p30:=fun hu=>k212 a1 hu
   let p31:=nn (fun hu=>k40 p29 p30 hu)
   let p32:=fun hu=>k181 p31 hu
   let p33:=nn (fun hu=>k65 a6 hu p32)
   let p34:=fun hu=>k374 p33 hu
   let p35:=nn (fun hu=>k83 p28 p34 hu)
   let p36:=fun hu=>k372 hu p35
   let p37:=nn (fun hu=>k38 p27 hu p36)
   let p38:=fun hu=>k191 p37 hu
   let p39:=fun hu=>k253 p26 hu
   let p40:=fun hu=>k119 hu p18
   let p41:=fun hu=>k223 p18 hu
   let p42:=fun hu=>k360 hu p10
   let p43:=nn (fun hu=>k70 p41 hu p42)
   let p44:=fun hu=>k402 p43 hu
   let p45:=nn (fun hu=>k108 a7 p44 hu)
   let p46:=fun hu=>k207 hu p45
   let p47:=nn (fun hu=>k22 p40 hu p46)
   let p48:=fun hu=>k148 p47 hu
   let p49:=nn (fun hu=>k107 p39 p48 hu)
   let p50:=fun hu=>k388 hu p49
   k99 p19 p38 p50
  have k517:c 20 = 1 → c 63 ≠ 0 → c 58 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a3)
   let p2:=fun hu=>k190 p1 hu
   let p3:=fun hu=>k254 a0 hu
   let p4:=nn (fun hu=>k107 a1 p3 hu)
   let p5:=fun hu=>k388 hu p4
   k99 p2 a2 p5
  have k518:c 64 = 2 → c 36 ≠ 2 → c 22 ≠ 2 → c 20 ≠ 0 → c 42 ≠ 1 → c 31 ≠ 2 → c 34 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k403 hu a0
   let p1:=fun hu=>k495 hu a4 a5 p0
   let p2:=nn (fun hu=>k61 p1 hu a1)
   let p3:=fun hu=>k120 hu p2
   let p4:=fun hu=>k207 hu a0
   let p5:=nn (fun hu=>k22 hu p3 p4)
   let p6:=fun hu=>k147 p5 hu
   let p7:=fun hu=>k329 p2 hu
   let p8:=fun hu=>k517 hu p6 p7 a2
   let p9:=nn (fun hu=>k33 a3 p8 hu)
   let p10:=fun hu=>k165 p9 hu
   let p11:=nn (fun hu=>k58 hu a6 p10)
   let p12:=fun hu=>k361 hu p11
   let p13:=fun hu=>k255 p9 hu
   let p14:=nn (fun hu=>k107 p6 hu p13)
   let p15:=fun hu=>k113 hu p14
   k47 p12 p15 a7
  have k519:c 36 ≠ 2 → c 22 ≠ 2 → c 20 ≠ 0 → c 42 ≠ 1 → c 31 ≠ 2 → c 34 ≠ 1 → c 28 ≠ 2 → c 64 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k518 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=nn (fun hu=>k108 a7 hu p0)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k365 hu p1
   let p4:=nn (fun hu=>k47 hu p3 a6)
   let p5:=fun hu=>k112 p4 hu
   let p6:=fun hu=>k361 p4 hu
   let p7:=nn (fun hu=>k58 p6 a5 hu)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k33 a2 hu p8)
   let p10:=fun hu=>k254 p9 hu
   let p11:=nn (fun hu=>k107 p5 p10 hu)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k22 hu p2 p12)
   let p14:=nn (fun hu=>k517 p9 p5 hu a1)
   let p15:=fun hu=>k329 hu p14
   let p16:=nn (fun hu=>k61 hu p15 a0)
   k119 p13 p16
  have k520:c 45 = 2 → c 47 ≠ 0 → c 15 = 0 → c 15 ≠ 1 → c 19 = 2 → c 4 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k406 a0 hu
   let p1:=nn (fun hu=>k78 a1 hu p0)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k400 hu p1
   let p4:=fun hu=>k152 a4 hu
   let p5:=fun hu=>k296 a5 hu
   let p6:=fun hu=>k500 hu p4 p3 p5
   let p7:=fun hu=>k392 a2 hu
   let p8:=nn (fun hu=>k67 p7 hu p4)
   let p9:=fun hu=>k338 p8 hu
   let p10:=nn (fun hu=>k90 p6 p9 hu)
   let p11:=fun hu=>k239 hu p10
   let p12:=nn (fun hu=>k36 hu p3 p11)
   let p13:=fun hu=>k379 hu p12
   let p14:=fun hu=>k203 hu p10
   let p15:=fun hu=>k177 hu p1
   let p16:=fun hu=>k222 hu a0
   let p17:=fun hu=>k126 a4 hu
   let p18:=fun hu=>k331 a5 hu
   let p19:=nn (fun hu=>k519 hu p14 p13 p15 p16 p2 p17 p18)
   let p20:=fun hu=>k195 hu p19
   let p21:=fun hu=>k288 hu a2
   let p22:=fun hu=>k216 hu p10
   let p23:=fun hu=>k63 hu p19
   let p24:=nn (fun hu=>k493 p20 p21 a3 hu p22 p23)
   let p25:=fun hu=>k370 hu p24
   let p26:=nn (fun hu=>k38 p25 hu p14)
   let p27:=fun hu=>k269 hu p26
   let p28:=nn (fun hu=>k33 p13 p27 hu)
   let p29:=fun hu=>k165 p28 hu
   let p30:=nn (fun hu=>k58 hu p2 p29)
   let p31:=fun hu=>k361 hu p30
   let p32:=fun hu=>k191 p26 hu
   let p33:=fun hu=>k330 p19 hu
   let p34:=nn (fun hu=>k99 hu p32 p33)
   let p35:=fun hu=>k386 p34 hu
   let p36:=fun hu=>k255 p28 hu
   let p37:=nn (fun hu=>k107 p35 hu p36)
   let p38:=fun hu=>k113 hu p37
   k47 p31 p38 p17
  have k521:c 20 = 2 → c 36 ≠ 1 → c 58 ≠ 1 → c 45 = 0 → c 24 ≠ 1 → c 34 ≠ 1 → c 15 ≠ 1 → c 28 ≠ 2 → c 64 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k58 hu a5 p0)
   let p2:=fun hu=>k361 hu p1
   let p3:=nn (fun hu=>k47 p2 hu a7)
   let p4:=fun hu=>k113 p3 hu
   let p5:=fun hu=>k255 a0 hu
   let p6:=nn (fun hu=>k107 hu p4 p5)
   let p7:=fun hu=>k386 hu p6
   let p8:=nn (fun hu=>k99 p7 a2 hu)
   let p9:=fun hu=>k330 hu p8
   let p10:=nn (fun hu=>k61 hu a1 p9)
   let p11:=fun hu=>k376 hu p10
   let p12:=nn (fun hu=>k40 p11 a4 hu)
   let p13:=fun hu=>k274 p10 hu
   let p14:=fun hu=>k365 p3 hu
   let p15:=nn (fun hu=>k108 a8 p14 hu)
   let p16:=fun hu=>k403 hu p15
   let p17:=nn (fun hu=>k494 a3 a6 p13 hu a1 p16)
   k181 p12 p17
  have k522:c 38 = 2 → c 15 ≠ 1 → c 39 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k392 p1 hu
   let p3:=fun hu=>k216 a0 hu
   let p4:=nn (fun hu=>k90 a3 hu p3)
   let p5:=fun hu=>k338 hu p4
   k67 p2 p5 a2
  have k523:c 50 = 1 → c 27 = 2 → c 35 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k233 hu a1
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k340 p2 hu
   let p4:=fun hu=>k145 hu a0
   let p5:=nn (fun hu=>k13 a3 p4 hu)
   let p6:=fun hu=>k142 p5 hu
   let p7:=nn (fun hu=>k27 p3 hu p6)
   let p8:=fun hu=>k484 p5 a2 hu
   let p9:=fun hu=>k327 a1 hu
   let p10:=nn (fun hu=>k81 p8 hu p9)
   k260 p7 p10
  have k524:c 27 = 2 → c 17 ≠ 2 → c 35 ≠ 1 → c 61 ≠ 0 → c 8 ≠ 0 → c 50 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k523 hu a0 a2 a4
   let p1:=nn (fun hu=>k85 hu p0 a5)
   let p2:=fun hu=>k240 hu p1
   let p3:=fun hu=>k233 hu a0
   let p4:=nn (fun hu=>k10 p2 hu p3)
   let p5:=fun hu=>k138 p4 hu
   let p6:=nn (fun hu=>k28 hu p5 a1)
   let p7:=fun hu=>k225 p6 hu
   let p8:=fun hu=>k409 a0 hu
   let p9:=nn (fun hu=>k57 p7 hu p8)
   let p10:=fun hu=>k116 p9 hu
   let p11:=fun hu=>k350 p6 hu
   let p12:=nn (fun hu=>k64 p11 a6 hu)
   let p13:=fun hu=>k322 p12 hu
   k102 a3 p10 p13
  have k525:c 27 = 0 → c 61 ≠ 0 → c 6 = 0 → c 50 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k407 a0 hu
   let p1:=fun hu=>k265 a0 hu
   let p2:=nn (fun hu=>k480 a2 p1 hu)
   let p3:=fun hu=>k391 p2 hu
   let p4:=nn (fun hu=>k57 p0 hu p3)
   let p5:=fun hu=>k116 p4 hu
   let p6:=nn (fun hu=>k102 a1 p5 hu)
   let p7:=fun hu=>k322 hu p6
   let p8:=nn (fun hu=>k64 hu a4 p7)
   let p9:=fun hu=>k350 hu p8
   let p10:=fun hu=>k226 hu p4
   let p11:=nn (fun hu=>k28 p9 p10 hu)
   let p12:=nn (fun hu=>k448 p11 hu a4 a5)
   let p13:=fun hu=>k353 hu p12
   let p14:=fun hu=>k231 hu a0
   let p15:=fun hu=>k139 hu p11
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k241 p16 hu
   k85 p13 p17 a3
  have k526:c 30 = 0 → c 9 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k439 hu
   let p1:=fun hu=>k306 hu a0
   let p2:=nn (fun hu=>k15 p1 hu a1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k395 hu a0
   let p5:=fun hu=>k433 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k118 p6 hu
   k56 p0 p3 p7
  have k527:c 35 ≠ 1 → c 27 = 2 → c 61 ≠ 0 → c 8 ≠ 0 → c 50 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k524 a1 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k523 hu a1 a0 a3
   let p2:=nn (fun hu=>k85 hu p1 a4)
   let p3:=fun hu=>k353 p2 hu
   k448 p0 p3 a5 a6
  have k528:c 40 ≠ 2 → c 62 ≠ 2 → c 50 ≠ 2 → c 57 = 0 → c 30 ≠ 0 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k347 hu a3
   let p1:=nn (fun hu=>k69 p0 hu a0)
   let p2:=fun hu=>k384 p1 hu
   let p3:=nn (fun hu=>k105 hu p2 a1)
   let p4:=fun hu=>k133 hu p3
   let p5:=fun hu=>k440 hu
   let p6:=nn (fun hu=>k488 a3 hu a0)
   let p7:=fun hu=>k525 hu p4 p6 a2 a6 a7
   let p8:=nn (fun hu=>k43 p7 a5 hu)
   let p9:=fun hu=>k285 hu a3
   let p10:=fun hu=>k110 hu p1
   let p11:=fun hu=>k450 hu a2 p9 p10
   let p12:=nn (fun hu=>k527 hu p8 p4 p11 a2 a6 a7)
   let p13:=fun hu=>k423 hu p12
   let p14:=nn (fun hu=>k53 a4 p13 hu)
   let p15:=fun hu=>k244 p14 hu
   let p16:=nn (fun hu=>k77 hu p5 p15)
   let p17:=fun hu=>k410 hu p16
   let p18:=fun hu=>k418 hu p12
   let p19:=nn (fun hu=>k13 p11 p18 hu)
   let p20:=fun hu=>k142 p19 hu
   let p21:=fun hu=>k446 hu p17 p20
   let p22:=fun hu=>k327 p8 hu
   let p23:=nn (fun hu=>k81 p21 hu p22)
   let p24:=fun hu=>k260 hu p23
   let p25:=nn (fun hu=>k27 hu p24 p20)
   let p26:=fun hu=>k340 hu p25
   let p27:=fun hu=>k233 hu p8
   let p28:=nn (fun hu=>k10 p26 hu p27)
   let p29:=fun hu=>k138 p28 hu
   let p30:=fun hu=>k241 p28 hu
   let p31:=nn (fun hu=>k85 hu p30 a2)
   let p32:=fun hu=>k353 p31 hu
   let p33:=fun hu=>k448 hu p32 a6 a7
   let p34:=nn (fun hu=>k28 hu p29 p33)
   let p35:=fun hu=>k225 p34 hu
   let p36:=fun hu=>k409 p8 hu
   let p37:=nn (fun hu=>k57 p35 hu p36)
   let p38:=fun hu=>k116 p37 hu
   let p39:=fun hu=>k350 p34 hu
   let p40:=nn (fun hu=>k64 p39 a6 hu)
   let p41:=fun hu=>k322 p40 hu
   k102 p4 p38 p41
  have k529:c 17 = 0 → c 61 ≠ 0 → c 33 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a2)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k350 a0 hu
   let p4:=nn (fun hu=>k64 p3 a3 hu)
   let p5:=fun hu=>k322 p4 hu
   k102 a1 p2 p5
  have k530:c 16 ≠ 2 → c 16 ≠ 0 → c 48 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k446 hu a3 a0
   let p1:=nn (fun hu=>k27 a1 hu a0)
   let p2:=fun hu=>k260 p1 hu
   k81 p0 p2 a2
  have k531:c 17 = 1 → c 17 ≠ 2 → c 27 = 2 → c 30 = 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 a2 hu
   let p1:=fun hu=>k45 hu a2
   let p2:=fun hu=>k226 a0 hu
   let p3:=fun hu=>k452 hu a4 a1 p0 p1 p2
   let p4:=fun hu=>k138 hu a0
   let p5:=fun hu=>k233 hu a2
   let p6:=nn (fun hu=>k10 hu p4 p5)
   let p7:=fun hu=>k340 p6 hu
   let p8:=fun hu=>k440 hu
   let p9:=fun hu=>k244 a3 hu
   let p10:=nn (fun hu=>k77 hu p8 p9)
   let p11:=fun hu=>k410 hu p10
   let p12:=nn (fun hu=>k530 hu p7 p0 p11)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k13 hu p3 p13)
   let p15:=fun hu=>k417 p14 hu
   let p16:=fun hu=>k398 hu p12
   let p17:=nn (fun hu=>k8 p11 hu p16)
   let p18:=fun hu=>k316 p17 hu
   let p19:=fun hu=>k424 a3 hu
   k59 p15 p18 p19
  have k532:c 17 = 0 → c 33 ≠ 2 → c 9 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k529 a0 hu a1 a3)
   let p1:=fun hu=>k168 hu p0
   let p2:=nn (fun hu=>k15 p1 hu a2)
   let p3:=fun hu=>k439 hu
   let p4:=fun hu=>k350 a0 hu
   let p5:=nn (fun hu=>k64 p4 a3 hu)
   let p6:=fun hu=>k334 hu p5
   let p7:=nn (fun hu=>k56 p3 hu p6)
   k204 p2 p7
  have k533:c 17 ≠ 2 → c 17 ≠ 0 → c 27 = 2 → c 30 = 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k28 a1 hu a0)
   k531 p0 a0 a2 a3 a4
  have k534:c 27 = 2 → c 30 = 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 a0 hu
   let p1:=fun hu=>k532 hu p0 a3 a4
   let p2:=nn (fun hu=>k533 hu p1 a0 a1 a2)
   let p3:=nn (fun hu=>k448 p2 hu a4 a5)
   let p4:=fun hu=>k353 hu p3
   let p5:=nn (fun hu=>k85 p4 hu a2)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k241 hu p5
   let p8:=fun hu=>k233 hu a0
   let p9:=nn (fun hu=>k10 hu p7 p8)
   let p10:=fun hu=>k340 p9 hu
   let p11:=fun hu=>k327 a0 hu
   let p12:=fun hu=>k440 hu
   let p13:=fun hu=>k244 a1 hu
   let p14:=nn (fun hu=>k77 hu p12 p13)
   let p15:=fun hu=>k410 hu p14
   let p16:=nn (fun hu=>k530 hu p10 p11 p15)
   let p17:=fun hu=>k142 hu p16
   let p18:=nn (fun hu=>k13 hu p6 p17)
   let p19:=fun hu=>k417 p18 hu
   let p20:=fun hu=>k398 hu p16
   let p21:=nn (fun hu=>k8 p15 hu p20)
   let p22:=fun hu=>k316 p21 hu
   let p23:=fun hu=>k424 a1 hu
   k59 p19 p22 p23
  have k535:c 17 = 2 → c 5 ≠ 0 → c 50 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k448 a0 hu a3 a4)
   let p1:=fun hu=>k353 hu p0
   let p2:=fun hu=>k139 hu a0
   let p3:=nn (fun hu=>k10 a1 hu p2)
   let p4:=fun hu=>k241 p3 hu
   k85 p1 p4 a2
  have k536:c 61 = 0 → c 9 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k439 hu
   let p1:=fun hu=>k168 hu a0
   let p2:=nn (fun hu=>k15 p1 hu a1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k320 hu a0
   let p5:=nn (fun hu=>k64 p4 a2 hu)
   let p6:=fun hu=>k334 hu p5
   k56 p0 p3 p6
  have k537:c 37 = 2 → c 40 = 2 → c 62 ≠ 2 → c 50 ≠ 2 → c 12 ≠ 0 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k536 hu a5 a7
   let p1:=fun hu=>k322 a0 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=nn (fun hu=>k105 hu p3 a2)
   let p5:=fun hu=>k262 hu p4
   let p6:=fun hu=>k514 a1 p3 p1 hu
   let p7:=nn (fun hu=>k43 p6 a6 hu)
   let p8:=fun hu=>k352 hu a0
   let p9:=fun hu=>k526 hu a5
   let p10:=fun hu=>k409 p7 hu
   let p11:=fun hu=>k529 hu p0 p10 a7
   let p12:=fun hu=>k533 p8 p11 p7 hu a3
   let p13:=nn (fun hu=>k53 p9 hu p12)
   let p14:=fun hu=>k423 p13 hu
   let p15:=nn (fun hu=>k524 p7 p8 p14 p0 hu a3 a7)
   let p16:=nn (fun hu=>k450 p15 a3 a4 hu)
   let p17:=fun hu=>k292 p16 hu
   let p18:=fun hu=>k417 p15 hu
   let p19:=nn (fun hu=>k59 p18 p14 hu)
   let p20:=fun hu=>k132 p19 hu
   k101 p5 p17 p20
  have k538:c 61 = 1 → c 40 = 2 → c 62 ≠ 2 → c 50 ≠ 2 → c 12 ≠ 0 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a2)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k526 hu a5
   let p4:=fun hu=>k104 a0 hu
   let p5:=fun hu=>k514 a1 p0 p4 hu
   let p6:=nn (fun hu=>k43 p5 a6 hu)
   let p7:=fun hu=>k534 p6 hu a3 a5 a7 a8
   let p8:=nn (fun hu=>k53 p3 hu p7)
   let p9:=fun hu=>k423 p8 hu
   let p10:=fun hu=>k103 hu a0
   let p11:=nn (fun hu=>k527 p9 p6 p10 hu a3 a7 a8)
   let p12:=nn (fun hu=>k450 p11 a3 a4 hu)
   let p13:=fun hu=>k292 p12 hu
   let p14:=fun hu=>k417 p11 hu
   let p15:=nn (fun hu=>k59 p14 p9 hu)
   let p16:=fun hu=>k132 p15 hu
   k101 p2 p13 p16
  have k539:c 27 = 2 → c 50 ≠ 2 → c 12 ≠ 0 → c 9 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k526 hu a3
   let p1:=fun hu=>k534 a0 hu a1 a3 a4 a5
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k307 hu p2
   let p4:=nn (fun hu=>k15 hu p3 a3)
   let p5:=fun hu=>k420 p4 hu
   let p6:=fun hu=>k423 p2 hu
   let p7:=fun hu=>k536 hu a3 a4
   let p8:=nn (fun hu=>k527 p6 a0 p7 hu a1 a4 a5)
   let p9:=nn (fun hu=>k450 p8 a1 a2 hu)
   let p10:=fun hu=>k292 p9 hu
   let p11:=fun hu=>k417 p8 hu
   let p12:=nn (fun hu=>k59 p11 p6 hu)
   let p13:=fun hu=>k132 p12 hu
   k101 p5 p10 p13
  have k540:c 62 ≠ 2 → c 50 ≠ 2 → c 57 = 0 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k526 hu a3
   let p1:=nn (fun hu=>k528 hu a0 a1 a2 p0 a4 a5 a6)
   let p2:=fun hu=>k285 hu a2
   let p3:=fun hu=>k537 hu p1 a0 a1 p2 a3 a4 a5 a6
   let p4:=nn (fun hu=>k64 hu a5 p3)
   let p5:=fun hu=>k350 hu p4
   let p6:=fun hu=>k539 hu a1 p2 a3 a5 a6
   let p7:=nn (fun hu=>k43 hu a4 p6)
   let p8:=fun hu=>k231 hu p7
   let p9:=fun hu=>k535 hu p8 a1 a5 a6
   let p10:=nn (fun hu=>k28 p5 hu p9)
   let p11:=fun hu=>k407 p7 hu
   let p12:=fun hu=>k536 hu a3 a5
   let p13:=fun hu=>k538 hu p1 a0 a1 p2 a3 a4 a5 a6
   let p14:=nn (fun hu=>k102 p12 p13 hu)
   let p15:=fun hu=>k117 hu p14
   let p16:=nn (fun hu=>k57 p11 hu p15)
   k226 p10 p16
  have k541:c 57 = 0 → c 9 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k485 hu a3 a0
   let p1:=fun hu=>k285 hu a0
   let p2:=fun hu=>k539 hu p0 p1 a1 a4 a5
   let p3:=nn (fun hu=>k43 hu a2 p2)
   let p4:=fun hu=>k265 p3 hu
   let p5:=nn (fun hu=>k540 hu p0 a0 a1 a2 a4 a5)
   let p6:=fun hu=>k258 hu p5
   let p7:=fun hu=>k480 hu p4 p6
   let p8:=fun hu=>k385 hu p5
   k488 a0 p7 p8
  have k542:c 40 = 2 → c 12 ≠ 0 → c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=fun hu=>k537 hu a0 p0 a2 a1 a3 a4 a5 a6
   let p2:=nn (fun hu=>k64 hu a5 p1)
   let p3:=fun hu=>k350 hu p2
   let p4:=fun hu=>k539 hu a2 a1 a3 a5 a6
   let p5:=nn (fun hu=>k43 hu a4 p4)
   let p6:=fun hu=>k231 hu p5
   let p7:=fun hu=>k535 hu p6 a2 a5 a6
   let p8:=nn (fun hu=>k28 p3 hu p7)
   let p9:=fun hu=>k407 p5 hu
   let p10:=fun hu=>k536 hu a3 a5
   let p11:=fun hu=>k538 hu a0 p0 a2 a1 a3 a4 a5 a6
   let p12:=nn (fun hu=>k102 p10 p11 hu)
   let p13:=fun hu=>k117 hu p12
   let p14:=nn (fun hu=>k57 p9 hu p13)
   k226 p8 p14
  have k543:c 33 ≠ 2 → c 17 ≠ 2 → c 33 ≠ 0 → c 9 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k532 hu a0 a3 a4
   let p1:=nn (fun hu=>k57 a2 hu a0)
   let p2:=fun hu=>k226 hu p1
   k28 p0 p2 a1
  have k544:c 2 ≠ 1 → c 40 ≠ 2 → c 12 ≠ 0 → c 50 ≠ 2 → c 57 ≠ 0 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k462 a2 hu a4 a0 a1)
   let p1:=fun hu=>k465 hu a5 a4 a0 a1
   let p2:=nn (fun hu=>k85 p1 hu a3)
   k313 p0 p2
  have k545:c 12 ≠ 0 → c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k542 hu a0 a1 a2 a3 a5 a6
   let p1:=fun hu=>k541 hu a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k544 hu p0 a0 a1 p1 a4)
   let p3:=fun hu=>k110 p2 hu
   let p4:=nn (fun hu=>k69 hu p3 p0)
   let p5:=fun hu=>k383 p4 hu
   let p6:=fun hu=>k536 hu a2 a5
   let p7:=fun hu=>k539 hu a1 a0 a2 a5 a6
   let p8:=nn (fun hu=>k43 hu a3 p7)
   let p9:=fun hu=>k231 hu p8
   let p10:=fun hu=>k535 hu p9 a1 a5 a6
   let p11:=fun hu=>k407 p8 hu
   let p12:=nn (fun hu=>k543 hu p10 p11 a2 a5)
   let p13:=fun hu=>k117 p12 hu
   let p14:=nn (fun hu=>k102 p6 hu p13)
   let p15:=fun hu=>k134 p14 hu
   let p16:=fun hu=>k483 p14 hu a6
   k105 p5 p15 p16
  have k546:c 61 = 1 → c 62 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k483 a0 hu a2
   k105 a1 p0 p1
  have k547:c 27 = 0 → c 33 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k231 hu a0
   let p1:=fun hu=>k535 hu p0 a2 a4 a5
   let p2:=fun hu=>k407 a0 hu
   k543 a1 p1 p2 a3 a4
  have k548:c 2 = 1 → c 40 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k526 hu a3
   let p1:=fun hu=>k536 hu a3 a5
   let p2:=fun hu=>k110 a0 hu
   let p3:=nn (fun hu=>k69 hu p2 a1)
   let p4:=fun hu=>k383 p3 hu
   let p5:=fun hu=>k546 hu p4 a6
   let p6:=nn (fun hu=>k102 p1 p5 hu)
   let p7:=fun hu=>k117 hu p6
   let p8:=fun hu=>k547 hu p7 a2 a3 a5 a6
   let p9:=nn (fun hu=>k43 p8 a4 hu)
   let p10:=fun hu=>k534 p9 hu a2 a3 a5 a6
   let p11:=nn (fun hu=>k53 p0 hu p10)
   let p12:=fun hu=>k423 p11 hu
   let p13:=nn (fun hu=>k527 p12 p9 p1 hu a2 a5 a6)
   let p14:=fun hu=>k417 p13 hu
   let p15:=nn (fun hu=>k59 p14 p12 hu)
   let p16:=fun hu=>k307 hu p11
   let p17:=nn (fun hu=>k15 hu p16 a3)
   let p18:=fun hu=>k420 p17 hu
   let p19:=fun hu=>k292 a0 hu
   let p20:=nn (fun hu=>k101 p18 p19 hu)
   k132 p15 p20
  have k549:c 61 = 2 → c 60 ≠ 2 → c 40 ≠ 2 → c 50 ≠ 2 → c 57 ≠ 0 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k526 hu a5
   let p1:=fun hu=>k117 hu a0
   let p2:=fun hu=>k547 hu p1 a3 a5 a7 a8
   let p3:=nn (fun hu=>k43 p2 a6 hu)
   let p4:=fun hu=>k534 p3 hu a3 a5 a7 a8
   let p5:=nn (fun hu=>k53 p0 hu p4)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k15 hu p6 a5)
   let p8:=fun hu=>k420 p7 hu
   let p9:=nn (fun hu=>k101 p8 hu a1)
   let p10:=fun hu=>k263 p9 hu
   let p11:=fun hu=>k135 a0 hu
   let p12:=nn (fun hu=>k105 hu p10 p11)
   let p13:=fun hu=>k256 hu p12
   let p14:=fun hu=>k267 p3 hu
   let p15:=fun hu=>k432 hu
   let p16:=fun hu=>k383 hu p12
   let p17:=nn (fun hu=>k69 p16 hu a2)
   let p18:=fun hu=>k348 p17 hu
   let p19:=nn (fun hu=>k98 a4 p18 hu)
   let p20:=fun hu=>k413 p19 hu
   let p21:=nn (fun hu=>k100 hu p15 p20)
   let p22:=fun hu=>k182 hu p21
   let p23:=fun hu=>k454 hu p14 p22
   let p24:=nn (fun hu=>k3 p13 p23 hu)
   let p25:=fun hu=>k368 hu p17
   let p26:=nn (fun hu=>k11 p22 p25 hu)
   k427 p24 p26
  have k550:c 40 ≠ 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k545 hu a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k85 p1 hu a1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k541 hu a2 a3 a4 a5 a6
   let p5:=fun hu=>k548 hu a0 a1 a2 a3 a5 a6
   let p6:=fun hu=>k536 hu a2 a5
   let p7:=fun hu=>k280 hu p0
   let p8:=nn (fun hu=>k6 p7 p5 hu)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k549 hu p9 a0 a1 p4 a2 a3 a5 a6
   let p11:=nn (fun hu=>k102 p6 hu p10)
   let p12:=nn (fun hu=>k546 p11 hu a6)
   let p13:=fun hu=>k262 hu p12
   let p14:=nn (fun hu=>k101 p13 hu p9)
   let p15:=fun hu=>k131 hu p14
   let p16:=fun hu=>k116 hu p11
   let p17:=fun hu=>k461 hu p3 a4 p4 p5 p15 p16 a0
   let p18:=nn (fun hu=>k43 p17 a3 hu)
   let p19:=fun hu=>k267 p18 hu
   let p20:=fun hu=>k432 hu
   let p21:=fun hu=>k383 hu p12
   let p22:=nn (fun hu=>k69 p21 hu a0)
   let p23:=fun hu=>k348 p22 hu
   let p24:=nn (fun hu=>k98 p4 p23 hu)
   let p25:=fun hu=>k413 p24 hu
   let p26:=nn (fun hu=>k100 hu p20 p25)
   let p27:=fun hu=>k182 hu p26
   let p28:=nn (fun hu=>k455 p19 p17 p27 p16 hu)
   let p29:=fun hu=>k368 hu p22
   let p30:=nn (fun hu=>k11 p27 p29 hu)
   k427 p28 p30
  have k551:c 61 ≠ 2 → c 60 ≠ 1 → c 40 = 2 → c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k542 a2 hu a3 a4 a5 a6 a7)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k85 p1 hu a3)
   let p3:=fun hu=>k536 hu a4 a6
   let p4:=nn (fun hu=>k102 p3 hu a0)
   let p5:=fun hu=>k134 p4 hu
   let p6:=fun hu=>k514 a2 p5 a0 hu
   let p7:=nn (fun hu=>k43 p6 a5 hu)
   let p8:=fun hu=>k526 hu a4
   let p9:=fun hu=>k534 p7 hu a3 a4 a6 a7
   let p10:=nn (fun hu=>k53 p8 hu p9)
   let p11:=fun hu=>k423 p10 hu
   let p12:=nn (fun hu=>k523 p2 p7 p11 hu)
   let p13:=nn (fun hu=>k546 p4 hu a7)
   let p14:=fun hu=>k262 hu p13
   let p15:=nn (fun hu=>k101 p14 a1 hu)
   let p16:=fun hu=>k132 hu p15
   let p17:=nn (fun hu=>k59 hu p11 p16)
   k417 p12 p17
  have k552:c 50 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k545 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k85 p1 hu a0)
   let p3:=fun hu=>k280 hu p0
   let p4:=nn (fun hu=>k550 hu a0 a1 a2 a3 a4 a5)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k6 p3 hu p5)
   let p7:=fun hu=>k292 p6 hu
   let p8:=nn (fun hu=>k551 hu p7 p4 a0 a1 a2 a4 a5)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k547 hu p9 a0 a1 a4 a5
   let p11:=nn (fun hu=>k43 p10 a2 hu)
   let p12:=fun hu=>k526 hu a1
   let p13:=fun hu=>k534 p11 hu a0 a1 a4 a5
   let p14:=nn (fun hu=>k53 p12 hu p13)
   let p15:=fun hu=>k423 p14 hu
   let p16:=nn (fun hu=>k523 p2 p11 p15 hu)
   let p17:=fun hu=>k417 p16 hu
   let p18:=nn (fun hu=>k59 p17 p15 hu)
   let p19:=fun hu=>k307 hu p14
   let p20:=nn (fun hu=>k15 hu p19 a1)
   let p21:=fun hu=>k420 p20 hu
   let p22:=nn (fun hu=>k101 p21 p7 hu)
   k132 p18 p22
  have k553:c 35 = 1 → c 16 ≠ 0 → c 48 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k423 hu a0
   let p2:=nn (fun hu=>k53 a3 p1 hu)
   let p3:=fun hu=>k244 p2 hu
   let p4:=nn (fun hu=>k77 hu p0 p3)
   let p5:=fun hu=>k410 hu p4
   let p6:=fun hu=>k316 hu a0
   let p7:=nn (fun hu=>k8 p5 p6 hu)
   let p8:=nn (fun hu=>k530 hu a1 a2 p5)
   k398 p7 p8
  have k554:c 2 = 1 → c 48 ≠ 2 → c 8 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k173 a0 hu
   let p2:=nn (fun hu=>k13 hu p1 a2)
   let p3:=fun hu=>k417 p2 hu
   let p4:=fun hu=>k140 p2 hu
   let p5:=fun hu=>k526 hu a3
   let p6:=fun hu=>k553 hu p4 a1 p5
   let p7:=nn (fun hu=>k59 p3 p6 hu)
   let p8:=fun hu=>k132 p7 hu
   let p9:=nn (fun hu=>k101 hu p0 p8)
   let p10:=fun hu=>k420 hu p9
   let p11:=fun hu=>k424 hu p7
   let p12:=nn (fun hu=>k53 p5 hu p11)
   let p13:=fun hu=>k307 hu p12
   k15 p10 p13 a3
  have k555:c 40 = 1 → c 1 ≠ 0 → c 54 ≠ 2 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 hu
   let p1:=fun hu=>k348 a0 hu
   let p2:=nn (fun hu=>k98 a3 p1 hu)
   let p3:=fun hu=>k413 p2 hu
   let p4:=nn (fun hu=>k100 hu p0 p3)
   let p5:=fun hu=>k182 hu p4
   let p6:=fun hu=>k454 hu a2 p5
   let p7:=nn (fun hu=>k3 a1 p6 hu)
   let p8:=fun hu=>k368 hu a0
   let p9:=nn (fun hu=>k11 p5 p8 hu)
   k427 p7 p9
  have k556:c 40 = 2 → c 2 ≠ 1 → c 12 ≠ 2 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k349 a0 hu
   let p4:=nn (fun hu=>k98 a3 hu p3)
   let p5:=fun hu=>k286 hu p4
   k19 p2 p5 a2
  have k557:c 40 = 1 → c 54 ≠ 2 → c 62 ≠ 2 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k555 a0 hu a1 a3)
   let p1:=fun hu=>k384 a0 hu
   let p2:=nn (fun hu=>k105 hu p1 a2)
   k256 p0 p2
  have k558:c 27 = 2 → c 62 ≠ 2 → c 12 ≠ 2 → c 8 ≠ 2 → c 57 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k557 hu p0 a1 a4
   let p2:=fun hu=>k327 a0 hu
   let p3:=fun hu=>k554 hu p2 a3 a5
   let p4:=fun hu=>k556 hu p3 a2 a4
   let p5:=nn (fun hu=>k69 hu p1 p4)
   let p6:=fun hu=>k383 p5 hu
   let p7:=nn (fun hu=>k105 p6 hu a1)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k109 hu p5
   let p10:=nn (fun hu=>k6 p9 p3 hu)
   let p11:=fun hu=>k293 p10 hu
   let p12:=nn (fun hu=>k101 hu p8 p11)
   let p13:=fun hu=>k130 hu p12
   let p14:=fun hu=>k526 hu a5
   let p15:=fun hu=>k420 hu p12
   let p16:=nn (fun hu=>k15 p15 hu a5)
   let p17:=fun hu=>k307 p16 hu
   let p18:=nn (fun hu=>k53 p14 p17 hu)
   let p19:=fun hu=>k424 p18 hu
   let p20:=nn (fun hu=>k59 p13 hu p19)
   let p21:=fun hu=>k418 hu p20
   let p22:=nn (fun hu=>k13 hu p21 a3)
   let p23:=nn (fun hu=>k553 p20 hu p2 p14)
   k140 p22 p23
  have k559:c 48 ≠ 2 → c 60 ≠ 1 → c 2 ≠ 0 → c 8 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k554 hu a0 a3 a4
   let p1:=nn (fun hu=>k6 a2 p0 hu)
   let p2:=fun hu=>k293 p1 hu
   let p3:=nn (fun hu=>k101 hu a1 p2)
   let p4:=fun hu=>k130 hu p3
   let p5:=fun hu=>k526 hu a4
   let p6:=fun hu=>k420 hu p3
   let p7:=nn (fun hu=>k15 p6 hu a4)
   let p8:=fun hu=>k307 p7 hu
   let p9:=nn (fun hu=>k53 p5 p8 hu)
   let p10:=fun hu=>k424 p9 hu
   let p11:=nn (fun hu=>k59 p4 hu p10)
   let p12:=fun hu=>k418 hu p11
   let p13:=nn (fun hu=>k13 hu p12 a3)
   let p14:=nn (fun hu=>k553 p11 hu a0 p5)
   k140 p13 p14
  have k560:c 40 = 0 → c 16 ≠ 1 → c 62 ≠ 2 → c 8 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k526 hu a4
   let p1:=fun hu=>k383 a0 hu
   let p2:=nn (fun hu=>k105 p1 hu a2)
   let p3:=fun hu=>k263 hu p2
   let p4:=fun hu=>k109 hu a0
   let p5:=nn (fun hu=>k559 hu p3 p4 a3 a4)
   let p6:=fun hu=>k261 hu p5
   let p7:=nn (fun hu=>k27 hu a1 p6)
   let p8:=fun hu=>k140 hu p7
   let p9:=nn (fun hu=>k13 p8 hu a3)
   let p10:=fun hu=>k173 hu p9
   let p11:=nn (fun hu=>k6 p4 p10 hu)
   let p12:=fun hu=>k293 p11 hu
   let p13:=nn (fun hu=>k101 hu p3 p12)
   let p14:=fun hu=>k420 hu p13
   let p15:=nn (fun hu=>k15 p14 hu a4)
   let p16:=fun hu=>k307 p15 hu
   let p17:=fun hu=>k130 hu p13
   let p18:=fun hu=>k418 p9 hu
   let p19:=nn (fun hu=>k59 p17 p18 hu)
   let p20:=fun hu=>k424 hu p19
   k53 p0 p16 p20
  have k561:c 40 = 1 → c 1 ≠ 1 → c 62 ≠ 2 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k384 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a2)
   let p2:=fun hu=>k256 hu p1
   let p3:=nn (fun hu=>k557 a0 hu a2 a3)
   let p4:=fun hu=>k305 hu p3
   k3 p2 a1 p4
  have k562:c 62 ≠ 2 → c 17 ≠ 0 → c 12 ≠ 2 → c 5 ≠ 2 → c 8 ≠ 2 → c 57 ≠ 0 → c 9 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k558 hu a0 a2 a4 a5 a6
   let p1:=nn (fun hu=>k43 hu a7 p0)
   let p2:=fun hu=>k231 hu p1
   let p3:=nn (fun hu=>k10 p2 hu a3)
   let p4:=fun hu=>k341 p3 hu
   let p5:=fun hu=>k560 hu p4 a0 a4 a6
   let p6:=nn (fun hu=>k470 p1 a1 a3 hu)
   let p7:=fun hu=>k390 hu p6
   let p8:=fun hu=>k561 hu p7 a0 a5
   let p9:=nn (fun hu=>k69 p5 p8 hu)
   let p10:=nn (fun hu=>k556 p9 hu a2 a5)
   let p11:=fun hu=>k173 p10 hu
   let p12:=nn (fun hu=>k13 hu p11 a4)
   let p13:=fun hu=>k140 p12 hu
   let p14:=nn (fun hu=>k554 p10 hu a4 a6)
   let p15:=fun hu=>k261 hu p14
   k27 p13 p4 p15
  have k563:c 9 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k536 hu a0 a3
   let p1:=nn (fun hu=>k552 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k355 p1 hu
   let p3:=nn (fun hu=>k97 hu a2 p2)
   let p4:=fun hu=>k300 hu p3
   let p5:=fun hu=>k314 hu p1
   let p6:=fun hu=>k242 hu p1
   let p7:=fun hu=>k146 hu p1
   let p8:=fun hu=>k541 hu a0 a1 a2 a3 a4
   let p9:=nn (fun hu=>k562 hu p4 p5 p6 p7 p8 a0 a1)
   let p10:=fun hu=>k483 hu p9 a4
   let p11:=fun hu=>k135 hu p9
   k102 p0 p10 p11
  have k564:c 50 = 2 → c 61 = 0 → c 27 ≠ 1 → c 56 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 a0 hu
   let p1:=nn (fun hu=>k97 hu a3 p0)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k242 hu a0
   let p4:=fun hu=>k320 hu a1
   let p5:=nn (fun hu=>k489 p1 hu p4 a4)
   let p6:=fun hu=>k226 p5 hu
   let p7:=fun hu=>k470 hu p2 p3 p6
   let p8:=nn (fun hu=>k43 p7 a2 hu)
   let p9:=fun hu=>k115 hu a1
   let p10:=nn (fun hu=>k57 p9 p6 hu)
   k409 p8 p10
  have k565:c 27 ≠ 2 → c 8 ≠ 2 → c 57 ≠ 0 → c 50 ≠ 2 → c 40 ≠ 2 → c 60 ≠ 2 → c 30 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k43 hu a7 a0)
   let p1:=fun hu=>k231 hu p0
   let p2:=fun hu=>k512 hu a6 a3 p1 a7
   let p3:=fun hu=>k513 hu a4 a2 p2 a5 a8
   let p4:=nn (fun hu=>k85 p3 hu a3)
   let p5:=fun hu=>k265 p0 hu
   k443 p4 a0 p5 a1 p2
  have k566:c 27 = 2 → c 57 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 33 ≠ 0 → c 40 ≠ 2 → c 60 ≠ 2 → c 30 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k409 a0 hu
   let p1:=nn (fun hu=>k57 a4 hu p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=nn (fun hu=>k28 hu p2 a3)
   let p4:=fun hu=>k137 hu p3
   let p5:=fun hu=>k233 hu a0
   let p6:=nn (fun hu=>k10 p4 hu p5)
   let p7:=fun hu=>k512 hu a7 a2 p4 a8
   let p8:=fun hu=>k513 hu a5 a1 p7 a6 a9
   let p9:=nn (fun hu=>k85 p8 hu a2)
   k241 p6 p9
  have k567:c 57 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 33 ≠ 0 → c 40 ≠ 2 → c 9 = 2 → c 27 ≠ 1 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k308 a5 hu
   let p1:=fun hu=>k422 a5 hu
   let p2:=fun hu=>k566 hu a0 a1 a2 a3 a4 p1 p0 a6 a7
   let p3:=nn (fun hu=>k43 hu a6 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k512 hu p0 a1 p4 a6
   let p6:=nn (fun hu=>k565 p2 hu a0 a1 a4 p1 p0 a6 a7)
   let p7:=fun hu=>k419 p6 hu
   let p8:=nn (fun hu=>k59 hu p5 p7)
   let p9:=fun hu=>k174 hu p6
   let p10:=fun hu=>k513 hu a4 a0 p5 p1 a7
   let p11:=nn (fun hu=>k85 p10 hu a1)
   let p12:=fun hu=>k313 hu p11
   let p13:=nn (fun hu=>k515 a5 hu p9 p3 p12)
   k130 p8 p13
  have k568:c 62 = 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k483 hu a0 a4
   let p1:=fun hu=>k135 hu a0
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k564 hu p2 a1 a2 a4
   let p4:=fun hu=>k320 hu p2
   let p5:=nn (fun hu=>k64 p4 a3 hu)
   let p6:=fun hu=>k352 hu p5
   let p7:=fun hu=>k115 hu p2
   let p8:=fun hu=>k385 hu a0
   let p9:=nn (fun hu=>k563 hu a1 a2 a3 a4)
   let p10:=nn (fun hu=>k567 hu p3 p6 p7 p8 p9 a1 a2)
   let p11:=nn (fun hu=>k488 p10 hu p8)
   let p12:=nn (fun hu=>k487 p11 hu p7 a0)
   let p13:=fun hu=>k258 hu a0
   let p14:=nn (fun hu=>k480 p11 hu p13)
   k265 p12 p14
  have k569:c 27 = 0 → c 8 ≠ 1 → c 3 ≠ 2 → c 35 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k476 a0 a4 hu a2
   let p1:=nn (fun hu=>k59 a3 p0 hu)
   let p2:=fun hu=>k419 hu p1
   let p3:=nn (fun hu=>k13 hu a1 p2)
   let p4:=fun hu=>k45 a0 hu
   let p5:=fun hu=>k265 a0 hu
   let p6:=fun hu=>k443 hu p4 p5 p2 p0
   let p7:=nn (fun hu=>k85 hu p6 a4)
   k144 p3 p7
  have k570:c 8 ≠ 1 → c 35 ≠ 0 → c 17 ≠ 2 → c 33 ≠ 0 → c 50 ≠ 2 → c 30 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k472 hu a5 a1
   let p1:=fun hu=>k569 hu a0 p0 a1 a4
   let p2:=nn (fun hu=>k43 p1 a6 hu)
   let p3:=fun hu=>k409 p2 hu
   let p4:=nn (fun hu=>k57 a3 hu p3)
   let p5:=fun hu=>k226 hu p4
   let p6:=nn (fun hu=>k28 hu p5 a2)
   let p7:=fun hu=>k137 hu p6
   let p8:=fun hu=>k512 hu a5 a4 p7 a6
   let p9:=nn (fun hu=>k59 a1 p8 hu)
   let p10:=fun hu=>k419 hu p9
   let p11:=nn (fun hu=>k13 hu a0 p10)
   let p12:=fun hu=>k233 hu p2
   let p13:=nn (fun hu=>k10 p7 hu p12)
   let p14:=fun hu=>k241 p13 hu
   let p15:=nn (fun hu=>k85 hu p14 a4)
   k144 p11 p15
  have k571:c 61 = 0 → c 50 ≠ 2 → c 62 ≠ 2 → c 60 ≠ 2 → c 30 ≠ 2 → c 27 ≠ 1 → c 4 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k105 p0 hu a2)
   let p2:=fun hu=>k384 hu p1
   let p3:=fun hu=>k263 hu p1
   let p4:=nn (fun hu=>k101 hu p3 a3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k130 hu p4
   let p7:=fun hu=>k320 hu a0
   let p8:=fun hu=>k123 a6 hu
   let p9:=nn (fun hu=>k64 p7 p8 hu)
   let p10:=fun hu=>k352 hu p9
   let p11:=fun hu=>k115 hu a0
   let p12:=nn (fun hu=>k570 hu p6 p10 p11 a1 a4 a5)
   let p13:=fun hu=>k173 hu p12
   let p14:=nn (fun hu=>k6 p5 p13 hu)
   let p15:=fun hu=>k111 p14 hu
   let p16:=nn (fun hu=>k69 hu p2 p15)
   let p17:=fun hu=>k145 p12 hu
   let p18:=nn (fun hu=>k85 hu p17 a1)
   let p19:=fun hu=>k158 a6 hu
   let p20:=nn (fun hu=>k465 p18 p19 hu p13 p15)
   k347 p16 p20
  have k572:c 50 = 0 → c 61 ≠ 0 → c 50 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k353 a0 hu
   let p1:=fun hu=>k448 hu p0 a5 a6
   let p2:=nn (fun hu=>k563 hu a3 a4 a5 a6)
   let p3:=fun hu=>k308 p2 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=fun hu=>k512 hu p3 a2 p4 a3
   let p6:=fun hu=>k144 hu a0
   let p7:=fun hu=>k524 hu p1 p5 a1 p6 a2 a5
   let p8:=nn (fun hu=>k43 hu a3 p7)
   let p9:=fun hu=>k407 p8 hu
   let p10:=fun hu=>k170 p2 hu
   let p11:=nn (fun hu=>k102 a1 hu p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k514 hu p12 p10 p8
   let p14:=nn (fun hu=>k567 hu a2 p1 p9 p13 p2 a3 a4)
   let p15:=fun hu=>k525 p8 a1 hu a2 a5 a6
   k488 p14 p15 p13
  have k573:c 33 ≠ 0 → c 8 ≠ 1 → c 62 ≠ 1 → c 33 ≠ 1 → c 50 ≠ 2 → c 27 ≠ 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k57 a0 a3 hu)
   let p1:=fun hu=>k227 hu p0
   let p2:=fun hu=>k117 p0 hu
   let p3:=fun hu=>k409 hu p0
   let p4:=nn (fun hu=>k43 hu a5 p3)
   let p5:=fun hu=>k514 hu a2 p2 p4
   let p6:=nn (fun hu=>k563 hu a5 a6 a7 a8)
   let p7:=nn (fun hu=>k567 hu a4 p1 a0 p5 p6 a5 a6)
   let p8:=fun hu=>k265 p4 hu
   let p9:=fun hu=>k391 hu p0
   let p10:=fun hu=>k480 hu p8 p9
   k488 p7 p10 p5
  have k574:c 50 ≠ 2 → c 27 ≠ 1 → c 4 = 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 a2 hu
   let p1:=fun hu=>k123 a2 hu
   let p2:=fun hu=>k568 hu a1 p0 p1 a3
   let p3:=nn (fun hu=>k563 hu a1 p0 p1 a3)
   let p4:=fun hu=>k422 p3 hu
   let p5:=fun hu=>k308 p3 hu
   let p6:=fun hu=>k571 hu a0 p2 p4 p5 a1 a2
   let p7:=fun hu=>k170 p3 hu
   let p8:=nn (fun hu=>k102 p6 hu p7)
   let p9:=nn (fun hu=>k546 p8 hu a3)
   let p10:=fun hu=>k383 hu p9
   let p11:=fun hu=>k256 hu p9
   let p12:=fun hu=>k572 hu p6 a0 a1 p0 p1 a3
   let p13:=nn (fun hu=>k85 p12 hu a0)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k134 p8 hu
   let p16:=fun hu=>k116 hu p8
   let p17:=nn (fun hu=>k573 hu p14 p15 p16 a0 a1 p0 p1 a3)
   let p18:=fun hu=>k407 hu p17
   let p19:=nn (fun hu=>k43 p18 a1 hu)
   let p20:=fun hu=>k267 p19 hu
   let p21:=fun hu=>k262 hu p9
   let p22:=nn (fun hu=>k101 p21 hu p4)
   let p23:=fun hu=>k131 hu p22
   let p24:=nn (fun hu=>k523 p13 p19 p23 hu)
   let p25:=fun hu=>k292 hu p22
   let p26:=nn (fun hu=>k450 p24 a0 hu p25)
   let p27:=fun hu=>k285 p26 hu
   let p28:=fun hu=>k555 hu p11 p20 p27
   let p29:=fun hu=>k172 hu p24
   let p30:=nn (fun hu=>k6 p29 p25 hu)
   let p31:=fun hu=>k111 p30 hu
   k69 p10 p28 p31
  have k575:c 27 ≠ 1 → c 4 = 1 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k574 hu a0 a1 a2)
   let p1:=fun hu=>k158 a1 hu
   let p2:=fun hu=>k564 p0 hu a0 p1 a2
   let p3:=fun hu=>k123 a1 hu
   let p4:=nn (fun hu=>k563 hu a0 p1 p3 a2)
   let p5:=fun hu=>k170 p4 hu
   let p6:=nn (fun hu=>k102 p2 hu p5)
   let p7:=nn (fun hu=>k546 p6 hu a2)
   let p8:=fun hu=>k383 hu p7
   let p9:=fun hu=>k256 hu p7
   let p10:=fun hu=>k355 p0 hu
   let p11:=nn (fun hu=>k97 hu p1 p10)
   let p12:=fun hu=>k300 hu p11
   let p13:=fun hu=>k242 hu p0
   let p14:=fun hu=>k116 hu p6
   let p15:=fun hu=>k470 hu p12 p13 p14
   let p16:=nn (fun hu=>k43 p15 a0 hu)
   let p17:=fun hu=>k267 p16 hu
   let p18:=fun hu=>k485 p0 p1 hu
   let p19:=fun hu=>k555 hu p9 p17 p18
   let p20:=nn (fun hu=>k69 p8 p19 hu)
   let p21:=fun hu=>k262 hu p7
   let p22:=fun hu=>k422 p4 hu
   let p23:=nn (fun hu=>k101 p21 hu p22)
   let p24:=fun hu=>k292 hu p23
   let p25:=fun hu=>k314 hu p0
   k556 p20 p24 p25 p18
  have k576:c 61 = 1 → c 40 ≠ 2 → c 57 ≠ 0 → c 5 ≠ 2 → c 8 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k546 a0 hu a7)
   let p1:=fun hu=>k262 hu p0
   let p2:=fun hu=>k383 hu p0
   let p3:=nn (fun hu=>k69 p2 hu a1)
   let p4:=fun hu=>k256 hu p0
   let p5:=nn (fun hu=>k555 p3 p4 hu a2)
   let p6:=fun hu=>k95 hu p5
   let p7:=fun hu=>k483 a0 hu a7
   let p8:=nn (fun hu=>k561 p3 hu p7 a2)
   let p9:=fun hu=>k5 p8 hu
   let p10:=fun hu=>k480 hu p6 p9
   let p11:=nn (fun hu=>k466 a6 a3 hu p10 a5 p9)
   let p12:=fun hu=>k141 hu p11
   let p13:=nn (fun hu=>k13 hu p12 a4)
   let p14:=nn (fun hu=>k456 a6 hu p10 a5 p9)
   let p15:=nn (fun hu=>k463 p13 p14 hu)
   let p16:=fun hu=>k131 p15 hu
   let p17:=fun hu=>k172 hu p13
   let p18:=fun hu=>k110 hu p3
   let p19:=nn (fun hu=>k6 p17 p18 hu)
   let p20:=fun hu=>k293 p19 hu
   k101 p1 p16 p20
  have k577:c 60 = 1 → c 61 = 0 → c 50 = 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k485 a2 a5 hu
   let p1:=fun hu=>k115 hu a1
   let p2:=fun hu=>k133 a1 hu
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k105 p2 p3 hu)
   let p5:=fun hu=>k487 hu a4 p1 p4
   let p6:=fun hu=>k292 hu a0
   let p7:=fun hu=>k131 hu a0
   let p8:=nn (fun hu=>k464 hu a5 p0 p5 p6 p7 a3 p4)
   let p9:=fun hu=>k242 hu a2
   let p10:=fun hu=>k258 hu p4
   let p11:=nn (fun hu=>k466 a4 p9 hu p5 a3 p10)
   k141 p8 p11
  have k578:c 6 ≠ 0 → c 3 ≠ 2 → c 1 ≠ 2 → c 5 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k44 hu a4
   let p1:=fun hu=>k408 a4 hu
   let p2:=nn (fun hu=>k466 p0 a3 hu a0 p1 a2)
   let p3:=nn (fun hu=>k456 p0 hu a0 p1 a2)
   let p4:=fun hu=>k82 hu p3
   k442 p2 p4 a1
  have k579:c 61 = 0 → c 40 ≠ 2 → c 50 = 2 → c 27 = 1 → c 56 ≠ 1 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k536 a0 hu a5)
   let p1:=fun hu=>k308 p0 hu
   let p2:=fun hu=>k408 a3 hu
   let p3:=fun hu=>k44 hu a3
   let p4:=fun hu=>k577 hu a0 a2 p2 p3 a4
   let p5:=fun hu=>k422 p0 hu
   let p6:=nn (fun hu=>k101 hu p4 p5)
   let p7:=fun hu=>k130 hu p6
   let p8:=fun hu=>k472 hu p1 p7
   let p9:=fun hu=>k115 hu a0
   let p10:=nn (fun hu=>k57 p9 p2 hu)
   let p11:=fun hu=>k391 hu p10
   let p12:=fun hu=>k242 hu a2
   let p13:=nn (fun hu=>k578 hu p8 p11 p12 a3)
   let p14:=fun hu=>k425 hu p13
   let p15:=nn (fun hu=>k3 p14 hu p11)
   let p16:=fun hu=>k133 a0 hu
   let p17:=fun hu=>k487 p13 p3 p9 hu
   let p18:=nn (fun hu=>k105 p16 hu p17)
   k257 p15 p18
  have k580:c 6 = 0 → c 62 ≠ 2 → c 40 ≠ 2 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k367 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a2)
   let p2:=fun hu=>k425 hu a0
   let p3:=fun hu=>k283 a0 hu
   let p4:=fun hu=>k431 hu
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k319 p5 hu
   k555 p1 p2 p6 a3
  have k581:c 40 = 1 → c 6 ≠ 0 → c 62 ≠ 2 → c 57 ≠ 0 → c 5 ≠ 2 → c 8 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k384 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a2)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k44 hu a6
   let p4:=fun hu=>k408 a6 hu
   let p5:=nn (fun hu=>k561 a0 hu a2 a3)
   let p6:=fun hu=>k5 p5 hu
   let p7:=nn (fun hu=>k466 p3 a4 hu a1 p4 p6)
   let p8:=fun hu=>k141 hu p7
   let p9:=nn (fun hu=>k13 hu p8 a5)
   let p10:=nn (fun hu=>k456 p3 hu a1 p4 p6)
   let p11:=nn (fun hu=>k463 p9 p10 hu)
   let p12:=fun hu=>k131 p11 hu
   let p13:=fun hu=>k172 hu p9
   let p14:=fun hu=>k110 hu a0
   let p15:=nn (fun hu=>k6 p13 p14 hu)
   let p16:=fun hu=>k293 p15 hu
   k101 p2 p12 p16
  have k582:c 40 ≠ 2 → c 50 = 2 → c 27 = 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 a2 hu
   let p1:=fun hu=>k408 a2 hu
   let p2:=fun hu=>k579 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k485 a1 a3 hu
   let p4:=fun hu=>k242 hu a1
   let p5:=fun hu=>k146 hu a1
   let p6:=fun hu=>k44 hu a2
   let p7:=fun hu=>k576 hu a0 p3 p4 p5 p1 p6 a5
   let p8:=nn (fun hu=>k102 p2 p7 hu)
   let p9:=fun hu=>k117 hu p8
   let p10:=nn (fun hu=>k57 hu p1 p9)
   let p11:=fun hu=>k389 hu p10
   let p12:=fun hu=>k135 p8 hu
   let p13:=fun hu=>k580 hu p12 a0 p3
   let p14:=fun hu=>k581 hu p13 p12 p3 p4 p5 a2
   let p15:=nn (fun hu=>k69 hu p14 a0)
   let p16:=fun hu=>k383 p15 hu
   let p17:=nn (fun hu=>k105 p16 hu p12)
   let p18:=fun hu=>k257 hu p17
   let p19:=nn (fun hu=>k3 p11 p18 hu)
   let p20:=fun hu=>k305 p19 hu
   let p21:=nn (fun hu=>k94 hu p0 p20)
   let p22:=fun hu=>k434 hu
   let p23:=fun hu=>k263 hu p17
   let p24:=fun hu=>k109 hu p15
   let p25:=fun hu=>k170 hu p8
   let p26:=nn (fun hu=>k559 hu p23 p24 p5 p25)
   let p27:=fun hu=>k252 p26 hu
   let p28:=nn (fun hu=>k96 hu p22 p27)
   k345 p21 p28
  have k583:c 61 = 2 → c 1 ≠ 1 → c 2 = 1 → c 8 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k170 hu a0
   let p2:=nn (fun hu=>k554 a2 hu a3 p1)
   let p3:=fun hu=>k252 p2 hu
   let p4:=nn (fun hu=>k96 hu p0 p3)
   let p5:=fun hu=>k345 hu p4
   let p6:=fun hu=>k266 a4 hu
   let p7:=fun hu=>k408 a4 hu
   let p8:=fun hu=>k117 hu a0
   let p9:=nn (fun hu=>k57 hu p7 p8)
   let p10:=fun hu=>k389 hu p9
   let p11:=nn (fun hu=>k3 p10 a1 hu)
   let p12:=fun hu=>k305 p11 hu
   k94 p5 p6 p12
  have k584:c 54 ≠ 2 → c 61 ≠ 2 → c 6 ≠ 0 → c 2 = 1 → c 8 ≠ 2 → c 33 ≠ 1 → c 54 ≠ 1 → c 27 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k455 a0 a7 a2 a5 hu)
   let p1:=fun hu=>k391 p0 hu
   let p2:=nn (fun hu=>k57 hu a5 p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k102 p3 hu a1)
   let p5:=fun hu=>k292 a3 hu
   let p6:=nn (fun hu=>k94 hu a6 a0)
   let p7:=fun hu=>k345 p6 hu
   let p8:=fun hu=>k434 hu
   let p9:=nn (fun hu=>k96 p7 p8 hu)
   let p10:=fun hu=>k252 hu p9
   let p11:=nn (fun hu=>k554 a3 p10 a4 hu)
   let p12:=fun hu=>k422 p11 hu
   let p13:=nn (fun hu=>k101 hu p5 p12)
   let p14:=fun hu=>k262 p13 hu
   k546 p4 p14 a8
  have k585:c 6 ≠ 0 → c 2 = 1 → c 6 ≠ 2 → c 5 ≠ 2 → c 8 ≠ 2 → c 27 = 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k11 a0 hu a2)
   let p1:=fun hu=>k426 hu p0
   let p2:=fun hu=>k583 hu p1 a1 a4 a5
   let p3:=fun hu=>k408 a5 hu
   let p4:=fun hu=>k266 a5 hu
   let p5:=fun hu=>k44 hu a5
   let p6:=nn (fun hu=>k584 hu p2 a0 a1 a4 p3 p4 p5 a7)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k3 hu p1 p7)
   let p9:=fun hu=>k256 p8 hu
   let p10:=fun hu=>k546 hu p9 a7
   let p11:=nn (fun hu=>k102 hu p10 p2)
   let p12:=nn (fun hu=>k578 a0 hu p7 a3 a5)
   let p13:=fun hu=>k173 a1 hu
   let p14:=nn (fun hu=>k13 hu p13 a4)
   let p15:=fun hu=>k417 p14 hu
   let p16:=nn (fun hu=>k472 p12 hu p15)
   let p17:=fun hu=>k308 hu p16
   k536 p11 p17 a6
  have k586:c 50 = 2 → c 27 = 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k582 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k314 hu a0
   let p2:=fun hu=>k485 a0 a2 hu
   let p3:=nn (fun hu=>k556 p0 hu p1 p2)
   let p4:=fun hu=>k369 hu p0
   let p5:=fun hu=>k242 hu a0
   let p6:=fun hu=>k146 hu a0
   let p7:=nn (fun hu=>k585 hu p3 p4 p5 p6 a1 a3 a4)
   let p8:=fun hu=>k425 hu p7
   let p9:=fun hu=>k292 p3 hu
   let p10:=fun hu=>k266 a1 hu
   let p11:=fun hu=>k283 p7 hu
   let p12:=fun hu=>k431 hu
   let p13:=nn (fun hu=>k21 p11 p12 hu)
   let p14:=fun hu=>k319 p13 hu
   let p15:=nn (fun hu=>k94 hu p10 p14)
   let p16:=fun hu=>k345 p15 hu
   let p17:=fun hu=>k434 hu
   let p18:=nn (fun hu=>k96 p16 p17 hu)
   let p19:=fun hu=>k252 hu p18
   let p20:=nn (fun hu=>k554 p3 p19 p6 hu)
   let p21:=fun hu=>k422 p20 hu
   let p22:=nn (fun hu=>k101 hu p9 p21)
   let p23:=fun hu=>k262 p22 hu
   let p24:=fun hu=>k385 p0 hu
   let p25:=nn (fun hu=>k105 p23 hu p24)
   let p26:=fun hu=>k257 hu p25
   let p27:=nn (fun hu=>k3 p8 p26 hu)
   let p28:=fun hu=>k546 hu p23 a4
   let p29:=fun hu=>k170 p20 hu
   let p30:=nn (fun hu=>k102 hu p28 p29)
   let p31:=fun hu=>k115 hu p30
   let p32:=fun hu=>k408 a1 hu
   let p33:=nn (fun hu=>k57 p31 p32 hu)
   k391 p27 p33
  have k587:c 60 = 1 → c 8 ≠ 2 → c 48 ≠ 2 → c 57 ≠ 0 → c 40 = 2 → c 50 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k111 hu a4
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k172 p2 hu
   let p4:=nn (fun hu=>k556 a4 p0 hu a3)
   let p5:=fun hu=>k219 hu p4
   let p6:=fun hu=>k20 hu p4
   let p7:=fun hu=>k447 hu a2 a7 p5 p6 a0
   let p8:=fun hu=>k448 hu p7 a8 a9
   let p9:=fun hu=>k452 hu a5 p8 a2 a7 a6
   k13 p3 p9 a1
  have k588:c 8 = 1 → c 48 ≠ 2 → c 50 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=nn (fun hu=>k451 a3 hu p0 a1)
   let p2:=fun hu=>k145 a0 hu
   let p3:=nn (fun hu=>k85 hu p2 a2)
   k240 p1 p3
  have k589:c 8 ≠ 2 → c 60 ≠ 0 → c 8 ≠ 1 → c 48 ≠ 2 → c 57 ≠ 0 → c 40 = 2 → c 50 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k13 hu a2 a0)
   let p1:=fun hu=>k172 hu p0
   let p2:=fun hu=>k111 hu a5
   let p3:=nn (fun hu=>k6 p1 hu p2)
   let p4:=fun hu=>k587 hu a0 a3 a4 a5 a6 a7 a8 a9 a10
   let p5:=nn (fun hu=>k101 a1 p4 hu)
   let p6:=fun hu=>k422 hu p5
   k554 p3 a3 a0 p6
  have k590:c 60 ≠ 0 → c 8 ≠ 1 → c 48 = 0 → c 48 ≠ 2 → c 57 ≠ 0 → c 40 = 2 → c 50 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k589 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10)
   let p1:=nn (fun hu=>k484 p0 hu a2)
   let p2:=fun hu=>k259 hu a2
   let p3:=nn (fun hu=>k553 p1 p2 a3 hu)
   let p4:=nn (fun hu=>k526 p3 hu)
   let p5:=fun hu=>k131 p1 hu
   let p6:=nn (fun hu=>k101 a0 p5 hu)
   k422 p4 p6
  have k591:c 54 = 0 → c 57 ≠ 0 → c 40 = 2 → c 61 ≠ 2 → c 50 ≠ 2 → c 27 = 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k303 hu a0
   let p1:=fun hu=>k345 a0 hu
   let p2:=fun hu=>k434 hu
   let p3:=nn (fun hu=>k96 p1 p2 hu)
   let p4:=fun hu=>k252 hu p3
   let p5:=fun hu=>k588 hu p4 a4 a5
   let p6:=fun hu=>k326 a5 hu
   let p7:=nn (fun hu=>k81 hu p6 p4)
   let p8:=fun hu=>k408 a5 hu
   let p9:=fun hu=>k44 hu a5
   let p10:=nn (fun hu=>k590 hu p5 p7 p4 a1 a2 a4 p8 p9 a6 a7)
   let p11:=fun hu=>k262 p10 hu
   let p12:=fun hu=>k385 a2 hu
   let p13:=nn (fun hu=>k105 p11 hu p12)
   let p14:=fun hu=>k257 hu p13
   let p15:=nn (fun hu=>k3 p0 p14 hu)
   let p16:=fun hu=>k546 hu p11 a7
   let p17:=nn (fun hu=>k102 hu p16 a3)
   let p18:=fun hu=>k115 hu p17
   let p19:=nn (fun hu=>k57 p18 p8 hu)
   k391 p15 p19
  have k592:c 54 ≠ 0 → c 40 = 2 → c 61 ≠ 2 → c 33 ≠ 1 → c 54 ≠ 1 → c 27 ≠ 0 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k94 a0 a4 hu)
   let p1:=fun hu=>k305 hu p0
   let p2:=fun hu=>k480 hu a0 p1
   let p3:=nn (fun hu=>k456 a5 hu p2 a3 p1)
   let p4:=fun hu=>k435 hu
   let p5:=fun hu=>k162 hu p3
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k343 p6 hu
   let p8:=fun hu=>k369 hu a1
   let p9:=nn (fun hu=>k11 p2 hu p8)
   let p10:=fun hu=>k426 hu p9
   let p11:=nn (fun hu=>k3 hu p10 p1)
   let p12:=fun hu=>k256 p11 hu
   let p13:=fun hu=>k546 hu p12 a7
   let p14:=nn (fun hu=>k102 hu p13 a2)
   let p15:=nn (fun hu=>k536 p14 hu a6)
   let p16:=fun hu=>k308 p15 hu
   let p17:=fun hu=>k385 a1 hu
   let p18:=nn (fun hu=>k105 p12 hu p17)
   let p19:=fun hu=>k263 hu p18
   let p20:=fun hu=>k422 p15 hu
   let p21:=nn (fun hu=>k101 hu p19 p20)
   let p22:=fun hu=>k130 hu p21
   let p23:=fun hu=>k472 hu p16 p22
   let p24:=nn (fun hu=>k8 p7 hu p23)
   let p25:=fun hu=>k316 p24 hu
   let p26:=fun hu=>k463 hu p3 p25
   let p27:=fun hu=>k291 hu p21
   let p28:=fun hu=>k111 hu a1
   let p29:=nn (fun hu=>k6 p27 hu p28)
   let p30:=fun hu=>k173 p29 hu
   let p31:=nn (fun hu=>k13 p26 p30 hu)
   let p32:=nn (fun hu=>k59 p22 p25 hu)
   k419 p31 p32
  have k593:c 62 ≠ 0 → c 1 ≠ 0 → c 62 ≠ 2 → c 61 ≠ 2 → c 33 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k105 a0 hu a2)
   let p1:=fun hu=>k134 hu p0
   let p2:=nn (fun hu=>k102 hu p1 a3)
   let p3:=fun hu=>k115 hu p2
   let p4:=fun hu=>k257 hu p0
   let p5:=nn (fun hu=>k3 a1 p4 hu)
   let p6:=fun hu=>k391 p5 hu
   k57 p3 a4 p6
  have k594:c 35 = 1 → c 60 ≠ 0 → c 16 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k553 a0 a2 a3 hu)
   let p1:=fun hu=>k131 a0 hu
   let p2:=nn (fun hu=>k101 a1 p1 hu)
   let p3:=fun hu=>k422 hu p2
   k526 p0 p3
  have k595:c 40 = 2 → c 61 ≠ 2 → c 50 ≠ 2 → c 27 = 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k408 a3 hu
   let p1:=fun hu=>k266 a3 hu
   let p2:=fun hu=>k44 hu a3
   let p3:=nn (fun hu=>k592 hu a0 a1 p0 p1 p2 a4 a5)
   let p4:=fun hu=>k303 hu p3
   let p5:=fun hu=>k385 a0 hu
   let p6:=nn (fun hu=>k593 hu p4 p5 a1 p0 a5)
   let p7:=fun hu=>k262 hu p6
   let p8:=fun hu=>k345 p3 hu
   let p9:=fun hu=>k434 hu
   let p10:=nn (fun hu=>k96 p8 p9 hu)
   let p11:=fun hu=>k252 hu p10
   let p12:=fun hu=>k588 hu p11 a2 a3
   let p13:=fun hu=>k326 a3 hu
   let p14:=nn (fun hu=>k81 hu p13 p11)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k594 hu p7 p15 p11
   let p17:=fun hu=>k484 hu p16 p14
   let p18:=nn (fun hu=>k13 hu p12 p17)
   let p19:=nn (fun hu=>k591 p3 hu a0 a1 a2 a3 a4 a5)
   let p20:=fun hu=>k285 hu p19
   let p21:=nn (fun hu=>k450 p18 a2 p20 hu)
   let p22:=fun hu=>k292 p21 hu
   let p23:=fun hu=>k417 p18 hu
   let p24:=nn (fun hu=>k59 p23 p16 hu)
   let p25:=fun hu=>k132 p24 hu
   k101 p7 p22 p25
  have k596:c 48 ≠ 2 → c 40 = 1 → c 1 ≠ 0 → c 60 ≠ 0 → c 50 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k588 hu a0 a4 a5
   let p1:=fun hu=>k326 a5 hu
   let p2:=nn (fun hu=>k81 hu p1 a0)
   let p3:=fun hu=>k259 hu p2
   let p4:=fun hu=>k594 hu a3 p3 a0
   let p5:=fun hu=>k484 hu p4 p2
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k251 p2 hu
   let p8:=fun hu=>k434 hu
   let p9:=nn (fun hu=>k96 p7 p8 hu)
   let p10:=fun hu=>k346 hu p9
   let p11:=nn (fun hu=>k555 a1 a2 p10 hu)
   let p12:=fun hu=>k285 hu p11
   let p13:=fun hu=>k110 hu a1
   k450 p6 a4 p12 p13
  have k597:c 62 = 0 → c 60 ≠ 0 → c 40 ≠ 2 → c 50 ≠ 2 → c 27 = 1 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k383 hu a0
   let p1:=nn (fun hu=>k69 p0 hu a2)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k434 hu
   let p4:=fun hu=>k256 hu a0
   let p5:=nn (fun hu=>k596 hu p1 p4 a1 a3 a4)
   let p6:=fun hu=>k252 p5 hu
   let p7:=nn (fun hu=>k96 hu p3 p6)
   let p8:=fun hu=>k345 hu p7
   let p9:=fun hu=>k266 a4 hu
   let p10:=nn (fun hu=>k94 p8 p9 hu)
   let p11:=fun hu=>k305 hu p10
   let p12:=fun hu=>k480 hu p8 p11
   let p13:=fun hu=>k488 hu p12 a2
   let p14:=nn (fun hu=>k544 p2 a2 hu a3 p13 a5)
   let p15:=fun hu=>k312 p14 hu
   let p16:=nn (fun hu=>k85 p15 hu a3)
   let p17:=fun hu=>k46 a4 hu
   let p18:=fun hu=>k280 hu p14
   let p19:=nn (fun hu=>k6 p18 p2 hu)
   let p20:=fun hu=>k174 p19 hu
   let p21:=nn (fun hu=>k443 p16 p17 p8 p20 hu)
   let p22:=fun hu=>k293 p19 hu
   let p23:=nn (fun hu=>k101 a1 hu p22)
   k131 p21 p23
  have k598:c 60 ≠ 0 → c 61 ≠ 2 → c 27 = 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k586 hu a2 a3 a4 a5
   let p1:=fun hu=>k595 hu a1 p0 a2 a4 a5
   let p2:=fun hu=>k44 hu a2
   let p3:=fun hu=>k597 hu a0 p1 p0 a2 a3
   let p4:=fun hu=>k546 hu p3 a5
   let p5:=nn (fun hu=>k102 hu p4 a1)
   let p6:=fun hu=>k115 hu p5
   let p7:=nn (fun hu=>k536 p5 hu a4)
   let p8:=fun hu=>k422 p7 hu
   let p9:=nn (fun hu=>k101 a0 hu p8)
   let p10:=fun hu=>k263 p9 hu
   let p11:=nn (fun hu=>k105 p3 p10 hu)
   let p12:=fun hu=>k487 hu p2 p6 p11
   let p13:=fun hu=>k488 hu p12 p1
   let p14:=fun hu=>k131 hu p9
   let p15:=fun hu=>k513 hu p1 p13 p14 p8 a3
   let p16:=nn (fun hu=>k85 p15 hu p0)
   let p17:=fun hu=>k145 hu p16
   let p18:=fun hu=>k292 hu p9
   let p19:=fun hu=>k408 a2 hu
   k464 p17 a3 p13 p12 p18 p14 p19 p11
  have k599:c 57 ≠ 0 → c 35 ≠ 1 → c 1 ≠ 2 → c 35 ≠ 0 → c 40 ≠ 2 → c 50 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 2 → c 27 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k474 a1 hu a7 a5 a0 a3 a4 a9)
   let p1:=fun hu=>k95 p0 hu
   let p2:=nn (fun hu=>k455 p1 a8 hu a6 a2)
   let p3:=fun hu=>k303 hu p0
   let p4:=fun hu=>k555 hu p3 p1 a0
   let p5:=nn (fun hu=>k69 hu p4 a4)
   k367 p2 p5
  have k600:c 6 = 0 → c 62 ≠ 0 → c 61 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k546 hu a1 a5
   let p1:=nn (fun hu=>k102 hu p0 a2)
   let p2:=fun hu=>k115 hu p1
   let p3:=fun hu=>k425 hu a0
   let p4:=nn (fun hu=>k593 a1 p3 hu a2 a3 a5)
   k487 a0 a4 p2 p4
  have k601:c 61 ≠ 2 → c 27 = 1 → c 56 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k435 hu
   let p1:=fun hu=>k44 hu a1
   let p2:=nn (fun hu=>k598 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k262 p2 hu
   let p4:=fun hu=>k408 a1 hu
   let p5:=fun hu=>k600 hu p3 a0 p4 p1 a4
   let p6:=fun hu=>k546 hu p3 a4
   let p7:=nn (fun hu=>k102 hu p6 a0)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k57 p8 p4 hu)
   let p10:=fun hu=>k391 hu p9
   let p11:=nn (fun hu=>k456 p1 hu p5 p4 p10)
   let p12:=fun hu=>k162 hu p11
   let p13:=nn (fun hu=>k2 hu p0 p12)
   let p14:=fun hu=>k586 hu a1 a2 a3 a4
   let p15:=fun hu=>k595 hu a0 p14 a1 a3 a4
   let p16:=fun hu=>k488 hu p5 p15
   let p17:=fun hu=>k130 hu p2
   let p18:=fun hu=>k46 a1 hu
   let p19:=nn (fun hu=>k599 p16 hu p10 p17 p15 p14 p4 p18 p1 a4)
   let p20:=fun hu=>k316 hu p19
   let p21:=nn (fun hu=>k536 p7 hu a3)
   let p22:=fun hu=>k308 p21 hu
   let p23:=fun hu=>k472 hu p22 p17
   let p24:=nn (fun hu=>k8 hu p20 p23)
   k343 p13 p24
  have k602:c 60 = 0 → c 1 ≠ 0 → c 9 ≠ 2 → c 62 ≠ 2 → c 48 ≠ 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k526 hu a2
   let p2:=fun hu=>k420 hu a0
   let p3:=nn (fun hu=>k15 p2 hu a2)
   let p4:=fun hu=>k307 p3 hu
   let p5:=nn (fun hu=>k53 p1 p4 hu)
   let p6:=fun hu=>k244 p5 hu
   let p7:=nn (fun hu=>k77 hu p0 p6)
   let p8:=fun hu=>k410 hu p7
   let p9:=fun hu=>k130 hu a0
   let p10:=fun hu=>k424 p5 hu
   let p11:=nn (fun hu=>k59 p9 hu p10)
   let p12:=fun hu=>k316 hu p11
   let p13:=nn (fun hu=>k8 p8 p12 hu)
   let p14:=fun hu=>k398 p13 hu
   let p15:=fun hu=>k446 hu p8 p14
   let p16:=fun hu=>k262 a0 hu
   let p17:=nn (fun hu=>k105 p16 hu a3)
   let p18:=fun hu=>k257 hu p17
   let p19:=nn (fun hu=>k3 a1 p18 hu)
   let p20:=fun hu=>k305 p19 hu
   let p21:=nn (fun hu=>k94 hu a5 p20)
   let p22:=fun hu=>k345 p21 hu
   let p23:=fun hu=>k434 hu
   let p24:=nn (fun hu=>k96 p22 p23 hu)
   let p25:=fun hu=>k252 hu p24
   k81 p15 a4 p25
  have k603:c 62 = 1 → c 60 ≠ 0 → c 1 ≠ 0 → c 50 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k326 a4 hu
   let p1:=fun hu=>k266 a4 hu
   let p2:=fun hu=>k257 hu a0
   let p3:=nn (fun hu=>k3 a2 p2 hu)
   let p4:=fun hu=>k305 p3 hu
   let p5:=nn (fun hu=>k94 hu p1 p4)
   let p6:=fun hu=>k345 p5 hu
   let p7:=fun hu=>k434 hu
   let p8:=nn (fun hu=>k96 p6 p7 hu)
   let p9:=fun hu=>k252 hu p8
   let p10:=nn (fun hu=>k81 hu p0 p9)
   let p11:=fun hu=>k259 hu p10
   let p12:=fun hu=>k263 hu a0
   let p13:=nn (fun hu=>k101 a1 p12 hu)
   let p14:=fun hu=>k422 hu p13
   let p15:=fun hu=>k526 hu p14
   let p16:=fun hu=>k553 hu p11 p9 p15
   let p17:=fun hu=>k132 hu p13
   let p18:=nn (fun hu=>k59 hu p16 p17)
   let p19:=fun hu=>k417 hu p18
   let p20:=fun hu=>k588 hu p9 a3 a4
   let p21:=fun hu=>k484 hu p16 p10
   k13 p19 p20 p21
  have k604:c 48 ≠ 2 → c 35 ≠ 1 → c 40 = 2 → c 60 ≠ 0 → c 9 ≠ 2 → c 50 ≠ 2 → c 27 = 1 → c 37 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k326 a6 hu
   let p1:=nn (fun hu=>k81 hu p0 a0)
   let p2:=fun hu=>k484 hu a1 p1
   let p3:=fun hu=>k554 hu a0 p2 a4
   let p4:=fun hu=>k111 hu a2
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k588 hu a0 a5 a6
   let p7:=nn (fun hu=>k13 hu p6 p2)
   k172 p5 p7
  have k605:c 54 ≠ 0 → c 6 ≠ 2 → c 1 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k94 a0 a3 hu)
   let p1:=fun hu=>k305 hu p0
   let p2:=nn (fun hu=>k3 a2 hu p1)
   let p3:=fun hu=>k480 hu a0 p1
   let p4:=nn (fun hu=>k11 p3 hu a1)
   k426 p2 p4
  have k606:c 4 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k9 a0 hu a1)
   let p1:=nn (fun hu=>k575 hu p0 a1)
   let p2:=fun hu=>k408 p1 hu
   let p3:=fun hu=>k158 p0 hu
   let p4:=fun hu=>k123 p0 hu
   let p5:=nn (fun hu=>k601 hu p1 p3 p4 a1)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k57 hu p2 p6)
   let p8:=fun hu=>k389 hu p7
   let p9:=fun hu=>k170 hu p5
   let p10:=fun hu=>k135 p5 hu
   let p11:=fun hu=>k326 p1 hu
   let p12:=fun hu=>k266 p1 hu
   let p13:=fun hu=>k602 hu p8 p9 p10 p11 p12
   let p14:=fun hu=>k586 hu p1 p3 p4 a1
   let p15:=fun hu=>k603 hu p13 p8 p14 p1
   let p16:=nn (fun hu=>k105 hu p15 p10)
   let p17:=nn (fun hu=>k597 p16 p13 hu p14 p1 p3)
   let p18:=fun hu=>k369 hu p17
   let p19:=nn (fun hu=>k605 hu p18 p8 p12)
   let p20:=fun hu=>k345 p19 hu
   let p21:=fun hu=>k434 hu
   let p22:=nn (fun hu=>k96 p20 p21 hu)
   let p23:=fun hu=>k252 hu p22
   let p24:=nn (fun hu=>k604 p23 hu p17 p13 p9 p14 p1 p4 a1)
   let p25:=nn (fun hu=>k81 hu p11 p23)
   let p26:=fun hu=>k259 hu p25
   let p27:=fun hu=>k526 hu p9
   k553 p24 p26 p23 p27
  have k607:c 19 = 2 → c 18 ≠ 0 → c 45 ≠ 2 → c 49 ≠ 0 → c 52 ≠ 0 → c 28 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k29 a1 hu p0)
   let p2:=fun hu=>k209 p1 hu
   let p3:=nn (fun hu=>k75 hu p2 a2)
   let p4:=fun hu=>k235 hu p1
   let p5:=fun hu=>k152 a0 hu
   let p6:=fun hu=>k522 hu p4 p5 a4
   let p7:=fun hu=>k429 hu a0
   let p8:=nn (fun hu=>k606 hu p7)
   let p9:=fun hu=>k331 p8 hu
   let p10:=fun hu=>k126 a0 hu
   let p11:=nn (fun hu=>k47 a5 hu p10)
   let p12:=fun hu=>k365 p11 hu
   let p13:=nn (fun hu=>k108 p9 p12 hu)
   let p14:=fun hu=>k403 hu p13
   k494 p3 p4 a3 p6 a6 p14
  have k608:c 15 = 0 → c 38 ≠ 2 → c 39 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k392 a0 hu
   let p4:=nn (fun hu=>k67 p3 a2 hu)
   let p5:=fun hu=>k339 p4 hu
   k90 a3 p2 p5
  have k609:c 45 = 0 → c 10 ≠ 1 → c 31 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k54 p0 hu a2)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k245 hu a0
   let p4:=nn (fun hu=>k16 p3 a1 hu)
   let p5:=fun hu=>k200 p4 hu
   k51 a3 p2 p5
  have k610:c 45 = 1 → c 31 ≠ 2 → c 42 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k54 hu p0 a1)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k405 a0 hu
   let p4:=nn (fun hu=>k78 a3 p3 hu)
   let p5:=fun hu=>k178 hu p4
   k71 p2 a2 p5
  have k611:c 4 = 0 → c 19 ≠ 2 → c 18 ≠ 0 → c 47 ≠ 0 → c 45 ≠ 2 → c 24 ≠ 0 → c 44 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 52 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k331 a0 hu
   let p2:=fun hu=>k428 a0 hu
   let p3:=nn (fun hu=>k32 p2 hu a1)
   let p4:=fun hu=>k125 p3 hu
   let p5:=nn (fun hu=>k47 a10 p4 hu)
   let p6:=fun hu=>k366 p5 hu
   let p7:=nn (fun hu=>k108 p1 hu p6)
   let p8:=fun hu=>k402 hu p7
   let p9:=nn (fun hu=>k70 a7 p8 hu)
   let p10:=fun hu=>k360 p9 hu
   let p11:=nn (fun hu=>k73 p0 hu p10)
   let p12:=fun hu=>k323 p11 hu
   let p13:=nn (fun hu=>k74 a6 p12 hu)
   let p14:=fun hu=>k186 hu p13
   let p15:=fun hu=>k155 hu p11
   let p16:=fun hu=>k610 hu p14 p15 a3
   let p17:=nn (fun hu=>k75 hu p16 a4)
   let p18:=nn (fun hu=>k609 p17 hu p14 a8)
   let p19:=fun hu=>k289 p18 hu
   let p20:=fun hu=>k196 hu p3
   let p21:=nn (fun hu=>k29 a2 p20 hu)
   let p22:=fun hu=>k236 hu p21
   let p23:=nn (fun hu=>k23 hu p19 p22)
   let p24:=fun hu=>k212 p18 hu
   let p25:=nn (fun hu=>k40 a5 p24 hu)
   let p26:=fun hu=>k181 p25 hu
   let p27:=fun hu=>k151 p3 hu
   k608 p23 p26 p27 a9
  have k612:c 15 = 2 → c 39 ≠ 1 → c 19 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 a0 hu
   let p1:=nn (fun hu=>k67 hu a1 p0)
   let p2:=fun hu=>k150 hu p1
   let p3:=fun hu=>k236 a0 hu
   let p4:=nn (fun hu=>k29 a3 hu p3)
   let p5:=fun hu=>k196 p4 hu
   k32 p2 p5 a2
  have k613:c 2 ≠ 1 → c 8 ≠ 2 → c 48 ≠ 2 → c 40 = 2 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k111 hu a3
   let p1:=nn (fun hu=>k6 hu a0 p0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k172 p1 hu
   let p4:=nn (fun hu=>k13 p3 hu a1)
   let p5:=nn (fun hu=>k588 p4 a2 hu a4)
   let p6:=fun hu=>k314 hu p5
   let p7:=nn (fun hu=>k19 p2 hu p6)
   let p8:=fun hu=>k218 hu p7
   let p9:=nn (fun hu=>k18 a5 p8 hu)
   let p10:=nn (fun hu=>k556 a3 a0 p6 hu)
   let p11:=fun hu=>k153 hu p10
   let p12:=fun hu=>k437 hu
   let p13:=nn (fun hu=>k93 p11 p12 hu)
   k336 p9 p13
  have k614:c 60 ≠ 0 → c 48 ≠ 2 → c 40 = 2 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k326 a3 hu
   let p1:=nn (fun hu=>k81 hu p0 a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k594 hu a0 p2 a1
   let p4:=fun hu=>k484 hu p3 p1
   let p5:=nn (fun hu=>k613 hu p4 a1 a2 a3 a4)
   let p6:=nn (fun hu=>k554 p5 a1 p4 hu)
   let p7:=fun hu=>k292 p5 hu
   let p8:=nn (fun hu=>k101 a0 p7 hu)
   k422 p6 p8
  have k615:c 40 = 2 → c 1 ≠ 0 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k369 hu a0
   let p1:=fun hu=>k266 a2 hu
   let p2:=nn (fun hu=>k605 hu p0 a1 p1)
   let p3:=fun hu=>k345 p2 hu
   let p4:=fun hu=>k434 hu
   let p5:=nn (fun hu=>k96 p3 p4 hu)
   let p6:=fun hu=>k252 hu p5
   let p7:=nn (fun hu=>k614 hu p6 a0 a2 a3)
   let p8:=fun hu=>k262 p7 hu
   let p9:=fun hu=>k385 a0 hu
   let p10:=nn (fun hu=>k105 p8 hu p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k326 a2 hu
   let p13:=nn (fun hu=>k602 p7 a1 hu p9 p12 p1)
   let p14:=fun hu=>k170 p13 hu
   let p15:=nn (fun hu=>k102 hu p11 p14)
   let p16:=fun hu=>k115 hu p15
   let p17:=fun hu=>k408 a2 hu
   let p18:=fun hu=>k257 hu p10
   let p19:=nn (fun hu=>k3 a1 p18 hu)
   let p20:=fun hu=>k391 p19 hu
   k57 p16 p17 p20
  have k616:c 60 = 0 → c 54 ≠ 2 → c 62 ≠ 1 → c 1 ≠ 0 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k44 hu a4
   let p1:=fun hu=>k408 a4 hu
   let p2:=fun hu=>k262 a0 hu
   let p3:=nn (fun hu=>k105 p2 a2 hu)
   let p4:=fun hu=>k258 hu p3
   let p5:=nn (fun hu=>k455 a1 p0 hu p1 p4)
   let p6:=fun hu=>k367 p5 hu
   let p7:=fun hu=>k615 hu a3 a4 a5
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=nn (fun hu=>k555 p8 a3 a1 hu)
   let p10:=fun hu=>k285 hu p9
   let p11:=fun hu=>k291 hu a0
   let p12:=fun hu=>k110 hu p8
   let p13:=nn (fun hu=>k6 p11 p12 hu)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k19 p10 hu p14)
   let p16:=fun hu=>k218 hu p15
   let p17:=fun hu=>k153 hu p9
   let p18:=fun hu=>k437 hu
   let p19:=nn (fun hu=>k93 p17 p18 hu)
   let p20:=fun hu=>k336 hu p19
   k18 a5 p16 p20
  have k617:c 40 = 1 → c 60 ≠ 0 → c 48 ≠ 2 → c 1 ≠ 0 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k326 a4 hu
   let p1:=nn (fun hu=>k81 hu p0 a2)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k434 hu
   let p4:=nn (fun hu=>k96 p2 p3 hu)
   let p5:=fun hu=>k346 hu p4
   let p6:=nn (fun hu=>k555 a0 a3 p5 hu)
   let p7:=fun hu=>k285 hu p6
   let p8:=nn (fun hu=>k596 a2 a0 a3 a1 hu a4)
   let p9:=fun hu=>k314 hu p8
   let p10:=nn (fun hu=>k19 p7 hu p9)
   let p11:=fun hu=>k218 hu p10
   let p12:=fun hu=>k153 hu p6
   let p13:=fun hu=>k437 hu
   let p14:=nn (fun hu=>k93 p12 p13 hu)
   let p15:=fun hu=>k336 hu p14
   k18 a5 p11 p15
  have k618:c 48 ≠ 2 → c 62 ≠ 1 → c 1 ≠ 0 → c 27 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k326 a3 hu
   let p1:=nn (fun hu=>k81 hu p0 a0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k434 hu
   let p4:=nn (fun hu=>k96 p2 p3 hu)
   let p5:=fun hu=>k346 hu p4
   let p6:=fun hu=>k44 hu a3
   let p7:=fun hu=>k616 hu p5 a1 a2 a3 a4
   let p8:=fun hu=>k617 hu p7 a0 a2 a3 a4
   let p9:=fun hu=>k615 hu a2 a3 a4
   let p10:=nn (fun hu=>k69 hu p8 p9)
   let p11:=fun hu=>k367 hu p10
   let p12:=fun hu=>k408 a3 hu
   let p13:=nn (fun hu=>k455 p5 p6 p11 p12 hu)
   let p14:=fun hu=>k383 p10 hu
   let p15:=nn (fun hu=>k105 p14 a1 hu)
   k258 p13 p15
  have k619:c 8 ≠ 2 → c 8 ≠ 0 → c 35 ≠ 1 → c 6 ≠ 0 → c 54 ≠ 0 → c 17 ≠ 0 → c 60 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k13 a1 hu a0)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k44 hu a8
   let p3:=fun hu=>k141 p0 hu
   let p4:=fun hu=>k408 a8 hu
   let p5:=fun hu=>k266 a8 hu
   let p6:=nn (fun hu=>k94 a4 p5 hu)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k466 p2 hu p3 a3 p4 p7)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k85 hu p1 p9)
   let p11:=fun hu=>k139 p8 hu
   let p12:=nn (fun hu=>k28 a5 hu p11)
   let p13:=fun hu=>k301 p12 hu
   let p14:=fun hu=>k488 hu a3 a7
   let p15:=fun hu=>k173 hu p0
   k465 p10 p13 p14 p15 a7
  have k620:c 60 = 1 → c 6 ≠ 0 → c 48 = 2 → c 17 ≠ 0 → c 60 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k131 hu a0
   let p2:=fun hu=>k463 hu a2 p1
   let p3:=fun hu=>k434 hu
   let p4:=fun hu=>k252 a2 hu
   let p5:=nn (fun hu=>k96 hu p3 p4)
   let p6:=fun hu=>k345 hu p5
   let p7:=nn (fun hu=>k619 hu p2 p1 a1 p6 a3 a4 a5 a6)
   let p8:=fun hu=>k174 hu p7
   let p9:=nn (fun hu=>k6 hu p0 p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=fun hu=>k488 hu a1 a5
   let p12:=nn (fun hu=>k462 p10 hu p11 p0 a5)
   let p13:=fun hu=>k313 p12 hu
   let p14:=fun hu=>k146 p7 hu
   let p15:=nn (fun hu=>k85 hu p13 p14)
   let p16:=fun hu=>k240 hu p15
   let p17:=fun hu=>k232 hu a6
   let p18:=nn (fun hu=>k544 p0 a5 p10 p14 p11 hu)
   let p19:=fun hu=>k301 hu p18
   let p20:=nn (fun hu=>k28 a3 p19 hu)
   let p21:=fun hu=>k139 hu p20
   k10 p16 p17 p21
  have k621:c 9 = 2 → c 1 ≠ 0 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k439 hu
   let p1:=fun hu=>k205 a0 hu
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k333 p2 hu
   let p4:=fun hu=>k124 a3 hu
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k320 p5 hu
   let p7:=fun hu=>k170 a0 hu
   let p8:=nn (fun hu=>k102 p6 hu p7)
   let p9:=fun hu=>k134 p8 hu
   let p10:=fun hu=>k436 hu
   let p11:=fun hu=>k415 a3 hu
   let p12:=nn (fun hu=>k89 hu p10 p11)
   let p13:=fun hu=>k228 hu p12
   let p14:=nn (fun hu=>k618 hu p9 a1 a2 p13)
   let p15:=fun hu=>k435 hu
   let p16:=fun hu=>k162 hu p14
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k343 p17 hu
   let p19:=fun hu=>k308 a0 hu
   let p20:=fun hu=>k434 hu
   let p21:=fun hu=>k252 p14 hu
   let p22:=nn (fun hu=>k96 hu p20 p21)
   let p23:=fun hu=>k345 hu p22
   let p24:=fun hu=>k266 a2 hu
   let p25:=nn (fun hu=>k605 p23 hu a1 p24)
   let p26:=fun hu=>k12 hu p25
   let p27:=fun hu=>k350 hu p5
   let p28:=fun hu=>k422 a0 hu
   let p29:=fun hu=>k615 hu a1 a2 p13
   let p30:=fun hu=>k620 hu p26 p14 p27 p28 p29 a2
   let p31:=nn (fun hu=>k101 hu p30 p28)
   let p32:=fun hu=>k130 hu p31
   let p33:=fun hu=>k472 hu p19 p32
   let p34:=nn (fun hu=>k8 p18 hu p33)
   let p35:=fun hu=>k316 p34 hu
   let p36:=fun hu=>k463 hu p14 p35
   let p37:=nn (fun hu=>k619 hu p36 p35 p26 p23 p27 p28 p29 a2)
   let p38:=nn (fun hu=>k59 p32 p35 hu)
   k419 p37 p38
  have k622:c 62 = 0 → c 60 ≠ 0 → c 50 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k597 a0 a1 a3 a2 a4 hu)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k354 hu p1
   let p4:=nn (fun hu=>k85 hu p3 a2)
   let p5:=fun hu=>k240 hu p4
   let p6:=fun hu=>k232 hu a4
   let p7:=nn (fun hu=>k10 p5 p6 hu)
   let p8:=fun hu=>k139 p7 hu
   let p9:=nn (fun hu=>k28 hu p2 p8)
   let p10:=fun hu=>k350 p9 hu
   let p11:=nn (fun hu=>k64 p10 hu a5)
   let p12:=fun hu=>k321 p11 hu
   let p13:=fun hu=>k225 p9 hu
   let p14:=fun hu=>k408 a4 hu
   let p15:=nn (fun hu=>k57 p13 p14 hu)
   let p16:=fun hu=>k117 p15 hu
   k102 p0 p12 p16
  have k623:c 8 = 2 → c 35 ≠ 1 → c 62 ≠ 1 → c 6 ≠ 0 → c 48 = 2 → c 9 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k419 a0 hu
   let p1:=nn (fun hu=>k59 hu a1 p0)
   let p2:=fun hu=>k130 p1 hu
   let p3:=fun hu=>k146 a0 hu
   let p4:=fun hu=>k622 hu p2 p3 a6 a7 a8
   let p5:=nn (fun hu=>k105 p4 a2 hu)
   let p6:=fun hu=>k264 hu p5
   let p7:=nn (fun hu=>k101 p2 hu p6)
   let p8:=nn (fun hu=>k620 p7 a3 a4 hu p6 a6 a7)
   let p9:=fun hu=>k350 p8 hu
   let p10:=nn (fun hu=>k64 p9 hu a8)
   let p11:=fun hu=>k421 hu p7
   let p12:=nn (fun hu=>k15 hu p11 a5)
   let p13:=fun hu=>k168 p12 hu
   let p14:=fun hu=>k135 hu p5
   let p15:=nn (fun hu=>k102 p13 hu p14)
   k321 p10 p15
  have k624:c 35 ≠ 1 → c 62 ≠ 1 → c 6 ≠ 0 → c 48 = 2 → c 9 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k463 hu a3 a0
   let p1:=fun hu=>k623 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k145 p2 hu
   let p4:=fun hu=>k44 hu a6
   let p5:=fun hu=>k141 p2 hu
   let p6:=fun hu=>k408 a6 hu
   let p7:=fun hu=>k434 hu
   let p8:=fun hu=>k252 a3 hu
   let p9:=nn (fun hu=>k96 hu p7 p8)
   let p10:=fun hu=>k345 hu p9
   let p11:=fun hu=>k266 a6 hu
   let p12:=nn (fun hu=>k94 p10 p11 hu)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k466 p4 hu p5 a2 p6 p13)
   let p15:=fun hu=>k242 p14 hu
   let p16:=nn (fun hu=>k85 hu p3 p15)
   let p17:=fun hu=>k488 hu a2 a5
   let p18:=fun hu=>k173 hu p2
   let p19:=nn (fun hu=>k465 p16 hu p17 p18 a5)
   let p20:=fun hu=>k301 hu p19
   let p21:=fun hu=>k139 p14 hu
   let p22:=nn (fun hu=>k28 hu p20 p21)
   let p23:=fun hu=>k350 p22 hu
   let p24:=nn (fun hu=>k64 p23 hu a7)
   let p25:=fun hu=>k321 p24 hu
   let p26:=fun hu=>k225 p22 hu
   let p27:=nn (fun hu=>k57 p26 p6 hu)
   let p28:=fun hu=>k117 p27 hu
   let p29:=nn (fun hu=>k102 hu p25 p28)
   let p30:=fun hu=>k168 hu p29
   let p31:=nn (fun hu=>k15 p30 hu a4)
   let p32:=fun hu=>k421 p31 hu
   let p33:=fun hu=>k133 p29 hu
   let p34:=nn (fun hu=>k105 p33 a1 hu)
   let p35:=fun hu=>k264 hu p34
   let p36:=nn (fun hu=>k101 hu p32 p35)
   let p37:=fun hu=>k130 hu p36
   let p38:=fun hu=>k526 hu a4
   let p39:=fun hu=>k307 p31 hu
   let p40:=nn (fun hu=>k53 p38 p39 hu)
   let p41:=fun hu=>k424 p40 hu
   k59 p37 a0 p41
  have k625:c 17 = 0 → c 50 ≠ 0 → c 5 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=nn (fun hu=>k97 p0 hu a3)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k137 hu a0
   let p4:=nn (fun hu=>k10 p3 a2 hu)
   let p5:=fun hu=>k242 p4 hu
   k85 a1 p2 p5
  have k626:c 60 = 0 → c 61 ≠ 0 → c 9 ≠ 2 → c 1 ≠ 0 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k420 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a2)
   let p2:=fun hu=>k169 p1 hu
   let p3:=fun hu=>k326 a4 hu
   let p4:=fun hu=>k266 a4 hu
   let p5:=nn (fun hu=>k602 a0 a3 a2 hu p3 p4)
   let p6:=fun hu=>k135 hu p5
   k102 a1 p2 p6
  have k627:c 60 ≠ 0 → c 50 ≠ 2 → c 60 ≠ 1 → c 62 ≠ 1 → c 40 ≠ 2 → c 27 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k622 hu a0 a1 a4 a5 a6
   let p1:=nn (fun hu=>k101 a0 a2 hu)
   let p2:=fun hu=>k264 p1 hu
   k105 p0 a3 p2
  have k628:c 61 = 0 → c 17 ≠ 0 → c 9 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k536 a0 a2 hu)
   let p1:=fun hu=>k351 hu p0
   let p2:=fun hu=>k115 hu a0
   let p3:=nn (fun hu=>k57 p2 a3 hu)
   let p4:=fun hu=>k227 hu p3
   k28 a1 p1 p4
  have k629:c 8 ≠ 2 → c 48 = 2 → c 1 ≠ 0 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k252 a1 hu
   let p2:=nn (fun hu=>k96 hu p0 p1)
   let p3:=fun hu=>k345 hu p2
   let p4:=fun hu=>k266 a3 hu
   let p5:=nn (fun hu=>k605 p3 hu a2 p4)
   let p6:=fun hu=>k12 hu p5
   let p7:=nn (fun hu=>k94 p3 p4 hu)
   let p8:=fun hu=>k305 hu p7
   let p9:=nn (fun hu=>k3 a2 hu p8)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k621 hu a2 a3 a4
   let p12:=fun hu=>k436 hu
   let p13:=fun hu=>k415 a4 hu
   let p14:=nn (fun hu=>k89 hu p12 p13)
   let p15:=fun hu=>k228 hu p14
   let p16:=fun hu=>k615 hu a2 a3 p15
   let p17:=fun hu=>k124 a4 hu
   let p18:=nn (fun hu=>k624 hu p10 p6 a1 p11 p16 a3 p17)
   let p19:=fun hu=>k418 hu p18
   let p20:=nn (fun hu=>k13 hu p19 a0)
   let p21:=fun hu=>k144 p20 hu
   let p22:=fun hu=>k232 hu a3
   let p23:=fun hu=>k159 a4 hu
   let p24:=fun hu=>k625 hu p21 p22 p23
   let p25:=fun hu=>k408 a3 hu
   let p26:=fun hu=>k628 hu p24 p11 p25
   let p27:=fun hu=>k626 hu p26 p11 a2 a3
   let p28:=fun hu=>k131 p18 hu
   let p29:=nn (fun hu=>k101 p27 p28 hu)
   let p30:=fun hu=>k264 p29 hu
   let p31:=fun hu=>k488 hu p6 p16
   let p32:=nn (fun hu=>k627 p27 hu p28 p10 p16 a3 p17)
   let p33:=fun hu=>k242 hu p32
   let p34:=fun hu=>k581 hu p6 p30 p31 p33 a0 a3
   let p35:=nn (fun hu=>k69 hu p34 p16)
   let p36:=nn (fun hu=>k105 hu p10 p30)
   k383 p35 p36
  have k630:c 48 = 2 → c 1 ≠ 0 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a3 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=nn (fun hu=>k629 hu a0 a1 a2 a3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k434 hu
   let p7:=fun hu=>k252 a0 hu
   let p8:=nn (fun hu=>k96 hu p6 p7)
   let p9:=fun hu=>k345 hu p8
   let p10:=fun hu=>k266 a2 hu
   let p11:=nn (fun hu=>k94 p9 p10 hu)
   let p12:=fun hu=>k305 hu p11
   let p13:=nn (fun hu=>k3 a1 hu p12)
   let p14:=fun hu=>k257 p13 hu
   let p15:=nn (fun hu=>k605 p9 hu a1 p10)
   let p16:=fun hu=>k12 hu p15
   let p17:=fun hu=>k621 hu a1 a2 a3
   let p18:=fun hu=>k615 hu a1 a2 p3
   let p19:=fun hu=>k124 a3 hu
   let p20:=nn (fun hu=>k624 hu p14 p16 a0 p17 p18 a2 p19)
   let p21:=fun hu=>k131 p20 hu
   let p22:=nn (fun hu=>k627 hu p5 p21 p14 p18 a2 p19)
   let p23:=nn (fun hu=>k626 p22 hu p17 a1 a2)
   let p24:=fun hu=>k408 a2 hu
   let p25:=nn (fun hu=>k628 p23 hu p17 p24)
   let p26:=fun hu=>k300 p25 hu
   let p27:=fun hu=>k159 a3 hu
   let p28:=nn (fun hu=>k97 p26 hu p27)
   let p29:=fun hu=>k310 hu p28
   let p30:=nn (fun hu=>k18 p3 p29 hu)
   let p31:=fun hu=>k232 hu a2
   let p32:=nn (fun hu=>k625 p25 hu p31 p27)
   let p33:=fun hu=>k312 hu p32
   let p34:=fun hu=>k291 hu p22
   let p35:=fun hu=>k174 hu p4
   let p36:=nn (fun hu=>k6 p34 hu p35)
   let p37:=fun hu=>k281 p36 hu
   let p38:=nn (fun hu=>k19 p33 p37 hu)
   k219 p30 p38
  have k631:c 1 ≠ 0 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k630 hu a0 a1 a2
   let p1:=fun hu=>k436 hu
   let p2:=fun hu=>k415 a2 hu
   let p3:=nn (fun hu=>k89 hu p1 p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k618 p0 hu a0 a1 p4)
   let p6:=fun hu=>k263 hu p5
   let p7:=fun hu=>k326 a1 hu
   let p8:=nn (fun hu=>k81 hu p7 p0)
   let p9:=fun hu=>k259 hu p8
   let p10:=fun hu=>k621 hu a0 a1 a2
   let p11:=fun hu=>k526 hu p10
   let p12:=fun hu=>k553 hu p9 p0 p11
   let p13:=fun hu=>k484 hu p12 p8
   let p14:=nn (fun hu=>k559 p0 p6 hu p13 p10)
   let p15:=fun hu=>k384 hu p5
   let p16:=fun hu=>k615 hu a0 a1 p4
   let p17:=nn (fun hu=>k69 hu p15 p16)
   k109 p14 p17
  have k632:c 62 = 1 → c 40 ≠ 2 → c 9 ≠ 2 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k134 hu a0
   let p1:=nn (fun hu=>k631 hu a3 a4)
   let p2:=fun hu=>k389 p1 hu
   let p3:=fun hu=>k408 a3 hu
   let p4:=nn (fun hu=>k57 p2 p3 hu)
   let p5:=fun hu=>k117 p4 hu
   let p6:=nn (fun hu=>k102 hu p0 p5)
   let p7:=nn (fun hu=>k628 p6 hu a2 p3)
   let p8:=fun hu=>k232 hu a3
   let p9:=fun hu=>k159 a4 hu
   let p10:=nn (fun hu=>k625 p7 hu p8 p9)
   let p11:=fun hu=>k144 hu p10
   let p12:=fun hu=>k384 hu a0
   let p13:=nn (fun hu=>k69 hu p12 a1)
   let p14:=fun hu=>k109 hu p13
   let p15:=fun hu=>k312 hu p10
   let p16:=fun hu=>k436 hu
   let p17:=fun hu=>k415 a4 hu
   let p18:=nn (fun hu=>k89 hu p16 p17)
   let p19:=fun hu=>k228 hu p18
   let p20:=fun hu=>k300 p7 hu
   let p21:=nn (fun hu=>k97 p20 hu p9)
   let p22:=fun hu=>k310 hu p21
   let p23:=nn (fun hu=>k18 p19 p22 hu)
   let p24:=fun hu=>k219 p23 hu
   let p25:=nn (fun hu=>k19 p15 hu p24)
   let p26:=fun hu=>k281 hu p25
   let p27:=nn (fun hu=>k6 p14 p26 hu)
   let p28:=fun hu=>k174 p27 hu
   let p29:=nn (fun hu=>k13 p11 hu p28)
   let p30:=fun hu=>k106 a0 hu
   let p31:=nn (fun hu=>k560 p13 hu p30 p28 a2)
   k141 p29 p31
  have k633:c 40 ≠ 2 → c 9 ≠ 2 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k632 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k631 hu a2 a3)
   let p2:=fun hu=>k425 p1 hu
   let p3:=fun hu=>k44 hu a2
   let p4:=fun hu=>k408 a2 hu
   let p5:=fun hu=>k4 p1 hu
   let p6:=nn (fun hu=>k456 p3 hu p2 p4 p5)
   let p7:=fun hu=>k124 a3 hu
   let p8:=nn (fun hu=>k624 hu p0 p2 p6 a1 a0 a2 p7)
   let p9:=fun hu=>k131 p8 hu
   let p10:=fun hu=>k256 p1 hu
   let p11:=nn (fun hu=>k105 p10 p0 hu)
   let p12:=fun hu=>k264 hu p11
   let p13:=nn (fun hu=>k101 hu p9 p12)
   let p14:=fun hu=>k291 hu p13
   let p15:=fun hu=>k420 hu p13
   let p16:=nn (fun hu=>k15 p15 hu a1)
   let p17:=fun hu=>k169 p16 hu
   let p18:=fun hu=>k389 p1 hu
   let p19:=nn (fun hu=>k57 p18 p4 hu)
   let p20:=fun hu=>k117 p19 hu
   let p21:=nn (fun hu=>k102 hu p17 p20)
   let p22:=nn (fun hu=>k628 p21 hu a1 p4)
   let p23:=fun hu=>k232 hu a2
   let p24:=fun hu=>k159 a3 hu
   let p25:=nn (fun hu=>k625 p22 hu p23 p24)
   let p26:=fun hu=>k144 hu p25
   let p27:=fun hu=>k418 hu p8
   let p28:=nn (fun hu=>k13 p26 p27 hu)
   let p29:=fun hu=>k174 hu p28
   let p30:=nn (fun hu=>k6 p14 hu p29)
   let p31:=fun hu=>k312 hu p25
   let p32:=fun hu=>k436 hu
   let p33:=fun hu=>k415 a3 hu
   let p34:=nn (fun hu=>k89 hu p32 p33)
   let p35:=fun hu=>k228 hu p34
   let p36:=fun hu=>k300 p22 hu
   let p37:=nn (fun hu=>k97 p36 hu p24)
   let p38:=fun hu=>k310 hu p37
   let p39:=nn (fun hu=>k18 p35 p38 hu)
   let p40:=fun hu=>k219 p39 hu
   let p41:=nn (fun hu=>k19 p31 hu p40)
   k281 p30 p41
  have k634:c 9 ≠ 2 → c 27 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k633 hu a0 a1 a2)
   let p1:=nn (fun hu=>k631 hu a1 a2)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k385 p0 hu
   let p4:=nn (fun hu=>k105 p2 hu p3)
   let p5:=fun hu=>k134 hu p4
   let p6:=fun hu=>k389 p1 hu
   let p7:=fun hu=>k408 a1 hu
   let p8:=nn (fun hu=>k57 p6 p7 hu)
   let p9:=fun hu=>k117 p8 hu
   let p10:=nn (fun hu=>k102 hu p5 p9)
   let p11:=nn (fun hu=>k628 p10 hu a0 p7)
   let p12:=fun hu=>k232 hu a1
   let p13:=fun hu=>k159 a2 hu
   let p14:=nn (fun hu=>k625 p11 hu p12 p13)
   let p15:=fun hu=>k312 hu p14
   let p16:=fun hu=>k436 hu
   let p17:=fun hu=>k415 a2 hu
   let p18:=nn (fun hu=>k89 hu p16 p17)
   let p19:=fun hu=>k228 hu p18
   let p20:=fun hu=>k300 p11 hu
   let p21:=nn (fun hu=>k97 p20 hu p13)
   let p22:=fun hu=>k310 hu p21
   let p23:=nn (fun hu=>k18 p19 p22 hu)
   let p24:=fun hu=>k219 p23 hu
   let p25:=nn (fun hu=>k19 p15 hu p24)
   let p26:=fun hu=>k281 hu p25
   let p27:=fun hu=>k437 hu
   let p28:=fun hu=>k336 p23 hu
   let p29:=nn (fun hu=>k93 hu p27 p28)
   let p30:=fun hu=>k153 p29 hu
   k556 p0 p26 p24 p30
  have k635:c 27 = 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k44 hu a0
   let p1:=nn (fun hu=>k631 hu a0 a1)
   let p2:=fun hu=>k425 p1 hu
   let p3:=fun hu=>k408 a0 hu
   let p4:=fun hu=>k4 p1 hu
   let p5:=nn (fun hu=>k456 p0 hu p2 p3 p4)
   let p6:=fun hu=>k435 hu
   let p7:=fun hu=>k162 hu p5
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k343 p8 hu
   let p10:=nn (fun hu=>k634 hu a0 a1)
   let p11:=fun hu=>k308 p10 hu
   let p12:=fun hu=>k439 hu
   let p13:=fun hu=>k205 p10 hu
   let p14:=nn (fun hu=>k56 p12 hu p13)
   let p15:=fun hu=>k333 p14 hu
   let p16:=fun hu=>k124 a1 hu
   let p17:=nn (fun hu=>k64 hu p15 p16)
   let p18:=fun hu=>k350 hu p17
   let p19:=fun hu=>k422 p10 hu
   let p20:=fun hu=>k256 p1 hu
   let p21:=fun hu=>k320 p17 hu
   let p22:=fun hu=>k170 p10 hu
   let p23:=nn (fun hu=>k102 p21 hu p22)
   let p24:=fun hu=>k134 p23 hu
   let p25:=nn (fun hu=>k105 p20 p24 hu)
   let p26:=fun hu=>k385 hu p25
   let p27:=fun hu=>k620 hu p2 p5 p18 p19 p26 a0
   let p28:=nn (fun hu=>k101 hu p27 p19)
   let p29:=fun hu=>k130 hu p28
   let p30:=fun hu=>k472 hu p11 p29
   let p31:=nn (fun hu=>k8 p9 hu p30)
   let p32:=fun hu=>k316 p31 hu
   let p33:=fun hu=>k463 hu p5 p32
   let p34:=fun hu=>k303 p1 hu
   let p35:=nn (fun hu=>k619 hu p33 p32 p2 p34 p18 p19 p26 a0)
   let p36:=nn (fun hu=>k59 p29 p32 hu)
   k419 p35 p36
  have k636:c 6 ≠ 0 → c 2 ≠ 1 → c 35 ≠ 1 → c 50 ≠ 2 → c 8 ≠ 1 → c 62 = 2 → c 40 ≠ 2 → c 33 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k488 hu a0 a6
   let p1:=nn (fun hu=>k464 a4 hu p0 a0 a1 a2 a7 a5)
   let p2:=fun hu=>k301 hu p1
   let p3:=nn (fun hu=>k28 a8 p2 hu)
   let p4:=fun hu=>k139 hu p3
   let p5:=fun hu=>k470 hu a8 p4 a7
   let p6:=fun hu=>k458 hu p0 a1 a6
   let p7:=nn (fun hu=>k444 p1 p6 hu)
   let p8:=fun hu=>k635 hu p7
   let p9:=nn (fun hu=>k43 p5 p8 hu)
   let p10:=fun hu=>k267 p9 hu
   let p11:=fun hu=>k258 hu a5
   k455 p10 p5 a0 a7 p11
  have k637:c 6 = 0 → c 60 = 1 → c 1 ≠ 2 → c 40 ≠ 2 → c 4 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a4 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k367 a0 hu
   let p5:=nn (fun hu=>k69 p4 hu a3)
   let p6:=fun hu=>k425 hu a0
   let p7:=nn (fun hu=>k480 a0 hu a2)
   let p8:=fun hu=>k95 p7 hu
   let p9:=nn (fun hu=>k555 p5 p6 p8 hu)
   let p10:=fun hu=>k153 hu p9
   let p11:=fun hu=>k437 hu
   let p12:=nn (fun hu=>k93 p10 p11 hu)
   let p13:=fun hu=>k336 hu p12
   let p14:=nn (fun hu=>k18 p3 hu p13)
   let p15:=fun hu=>k345 p7 hu
   let p16:=fun hu=>k434 hu
   let p17:=nn (fun hu=>k96 p15 p16 hu)
   let p18:=fun hu=>k252 hu p17
   let p19:=fun hu=>k265 hu p7
   let p20:=fun hu=>k285 hu p9
   let p21:=fun hu=>k447 hu p18 p19 p13 p20 a1
   let p22:=fun hu=>k159 a4 hu
   let p23:=nn (fun hu=>k97 p21 hu p22)
   k310 p14 p23
  have k638:c 27 ≠ 0 → c 6 ≠ 0 → c 1 ≠ 2 → c 33 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k43 a0 a4 hu)
   let p1:=fun hu=>k267 p0 hu
   k455 p1 a0 a1 a3 a2
  have k639:c 6 ≠ 0 → c 1 ≠ 2 → c 40 ≠ 2 → c 33 ≠ 1 → c 17 ≠ 0 → c 9 = 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k638 hu a0 a1 a3 a6)
   let p1:=nn (fun hu=>k470 p0 a4 hu a3)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k28 a4 hu p2)
   let p4:=fun hu=>k488 hu a0 a2
   let p5:=fun hu=>k242 p1 hu
   let p6:=fun hu=>k407 p0 hu
   let p7:=nn (fun hu=>k567 p4 p5 p2 p6 a2 a5 a6 hu)
   k301 p3 p7
  have k640:c 1 ≠ 2 → c 40 ≠ 2 → c 9 = 2 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a3 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k439 hu
   let p5:=fun hu=>k205 a2 hu
   let p6:=nn (fun hu=>k56 p4 hu p5)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k124 a3 hu
   let p9:=nn (fun hu=>k64 hu p7 p8)
   let p10:=fun hu=>k320 p9 hu
   let p11:=fun hu=>k170 a2 hu
   let p12:=nn (fun hu=>k102 p10 hu p11)
   let p13:=fun hu=>k116 hu p12
   let p14:=fun hu=>k350 hu p9
   let p15:=fun hu=>k635 hu a3
   let p16:=nn (fun hu=>k639 hu a0 a1 p13 p14 a2 p15)
   let p17:=fun hu=>k367 p16 hu
   let p18:=nn (fun hu=>k69 p17 hu a1)
   let p19:=fun hu=>k425 hu p16
   let p20:=nn (fun hu=>k480 p16 hu a0)
   let p21:=fun hu=>k95 p20 hu
   let p22:=nn (fun hu=>k555 p18 p19 p21 hu)
   let p23:=fun hu=>k285 hu p22
   let p24:=fun hu=>k637 p16 hu a0 a1 a3
   let p25:=fun hu=>k422 a2 hu
   let p26:=nn (fun hu=>k101 hu p24 p25)
   let p27:=fun hu=>k291 hu p26
   let p28:=fun hu=>k110 hu p18
   let p29:=nn (fun hu=>k6 p27 p28 hu)
   let p30:=fun hu=>k282 p29 hu
   let p31:=nn (fun hu=>k19 p23 hu p30)
   let p32:=fun hu=>k218 hu p31
   let p33:=fun hu=>k153 hu p22
   let p34:=fun hu=>k437 hu
   let p35:=nn (fun hu=>k93 p33 p34 hu)
   let p36:=fun hu=>k336 hu p35
   k18 p3 p32 p36
  have k641:c 40 ≠ 2 → c 9 = 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a2 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k439 hu
   let p5:=fun hu=>k205 a1 hu
   let p6:=nn (fun hu=>k56 p4 hu p5)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k124 a2 hu
   let p9:=nn (fun hu=>k64 hu p7 p8)
   let p10:=fun hu=>k320 p9 hu
   let p11:=fun hu=>k170 a1 hu
   let p12:=nn (fun hu=>k102 p10 hu p11)
   let p13:=fun hu=>k134 p12 hu
   let p14:=nn (fun hu=>k640 hu a0 a1 a2)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k105 hu p13 p15)
   let p17:=fun hu=>k383 hu p16
   let p18:=nn (fun hu=>k69 p17 hu a0)
   let p19:=fun hu=>k4 hu p14
   let p20:=fun hu=>k305 p14 hu
   let p21:=nn (fun hu=>k555 p18 p19 p20 hu)
   let p22:=fun hu=>k153 hu p21
   let p23:=fun hu=>k437 hu
   let p24:=nn (fun hu=>k93 p22 p23 hu)
   let p25:=fun hu=>k336 hu p24
   let p26:=nn (fun hu=>k18 p3 hu p25)
   let p27:=fun hu=>k116 hu p12
   let p28:=fun hu=>k391 p14 hu
   let p29:=nn (fun hu=>k57 hu p27 p28)
   let p30:=fun hu=>k407 hu p29
   let p31:=fun hu=>k635 hu a2
   let p32:=nn (fun hu=>k43 p30 p31 hu)
   let p33:=fun hu=>k327 p32 hu
   let p34:=fun hu=>k285 hu p21
   let p35:=fun hu=>k262 hu p16
   let p36:=fun hu=>k422 a1 hu
   let p37:=nn (fun hu=>k101 p35 hu p36)
   let p38:=fun hu=>k447 hu p33 p30 p25 p34 p37
   let p39:=fun hu=>k159 a2 hu
   let p40:=nn (fun hu=>k97 p38 hu p39)
   k310 p26 p40
  have k642:c 11 ≠ 2 → c 9 = 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k439 hu
   let p1:=fun hu=>k205 a1 hu
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k333 p2 hu
   let p4:=fun hu=>k124 a2 hu
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k320 p5 hu
   let p7:=fun hu=>k170 a1 hu
   let p8:=nn (fun hu=>k102 p6 hu p7)
   let p9:=fun hu=>k134 p8 hu
   let p10:=nn (fun hu=>k641 hu a1 a2)
   let p11:=fun hu=>k385 p10 hu
   let p12:=nn (fun hu=>k105 hu p9 p11)
   let p13:=fun hu=>k262 hu p12
   let p14:=fun hu=>k422 a1 hu
   let p15:=nn (fun hu=>k101 p13 hu p14)
   let p16:=fun hu=>k292 hu p15
   let p17:=fun hu=>k111 hu p10
   let p18:=nn (fun hu=>k6 hu p16 p17)
   let p19:=fun hu=>k436 hu
   let p20:=fun hu=>k415 a2 hu
   let p21:=nn (fun hu=>k89 hu p19 p20)
   let p22:=fun hu=>k228 hu p21
   let p23:=nn (fun hu=>k18 p22 hu a0)
   let p24:=fun hu=>k310 p23 hu
   let p25:=fun hu=>k159 a2 hu
   let p26:=nn (fun hu=>k97 hu p24 p25)
   let p27:=fun hu=>k514 p10 p9 p7 hu
   let p28:=fun hu=>k635 hu a2
   let p29:=nn (fun hu=>k43 p27 p28 hu)
   let p30:=fun hu=>k327 p29 hu
   let p31:=nn (fun hu=>k447 p26 p30 p27 a0 hu p15)
   k280 p18 p31
  have k643:c 9 = 2 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k641 hu a0 a1)
   let p1:=nn (fun hu=>k642 hu a0 a1)
   let p2:=fun hu=>k219 p1 hu
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k336 p1 hu
   let p5:=nn (fun hu=>k93 hu p3 p4)
   let p6:=fun hu=>k153 p5 hu
   let p7:=nn (fun hu=>k556 p0 hu p2 p6)
   let p8:=fun hu=>k292 p7 hu
   let p9:=fun hu=>k422 a0 hu
   let p10:=nn (fun hu=>k101 hu p8 p9)
   let p11:=fun hu=>k439 hu
   let p12:=fun hu=>k205 a0 hu
   let p13:=nn (fun hu=>k56 p11 hu p12)
   let p14:=fun hu=>k333 p13 hu
   let p15:=fun hu=>k124 a1 hu
   let p16:=nn (fun hu=>k64 hu p14 p15)
   let p17:=fun hu=>k320 p16 hu
   let p18:=fun hu=>k170 a0 hu
   let p19:=nn (fun hu=>k102 p17 hu p18)
   let p20:=fun hu=>k134 p19 hu
   let p21:=fun hu=>k385 p0 hu
   let p22:=nn (fun hu=>k105 hu p20 p21)
   k262 p10 p22
  have k644:c 62 ≠ 2 → c 11 = 2 → c 60 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a2
   let p1:=fun hu=>k219 a1 hu
   let p2:=fun hu=>k437 hu
   let p3:=fun hu=>k336 a1 hu
   let p4:=nn (fun hu=>k93 hu p2 p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k556 hu p0 p1 p5
   let p7:=fun hu=>k580 hu a0 p6 p5
   let p8:=fun hu=>k263 a2 hu
   let p9:=nn (fun hu=>k105 hu p8 a0)
   let p10:=fun hu=>k383 hu p9
   let p11:=nn (fun hu=>k69 p10 hu p6)
   let p12:=nn (fun hu=>k561 p11 hu a0 p5)
   let p13:=fun hu=>k5 p12 hu
   let p14:=fun hu=>k390 p12 hu
   let p15:=fun hu=>k635 hu a3
   let p16:=nn (fun hu=>k638 hu p7 p13 p14 p15)
   let p17:=fun hu=>k133 hu p9
   let p18:=fun hu=>k407 p16 hu
   let p19:=nn (fun hu=>k57 p18 p14 hu)
   let p20:=fun hu=>k117 p19 hu
   let p21:=nn (fun hu=>k102 p17 hu p20)
   let p22:=fun hu=>k321 hu p21
   let p23:=fun hu=>k124 a3 hu
   let p24:=nn (fun hu=>k64 hu p22 p23)
   let p25:=fun hu=>k350 hu p24
   let p26:=fun hu=>k227 hu p19
   let p27:=nn (fun hu=>k28 p25 hu p26)
   let p28:=fun hu=>k301 p27 hu
   let p29:=fun hu=>k131 hu a2
   let p30:=nn (fun hu=>k461 p16 hu p28 p5 p0 p29 p14 p6)
   let p31:=fun hu=>k465 hu p28 p5 p0 p6
   let p32:=nn (fun hu=>k470 p16 p25 hu p14)
   let p33:=fun hu=>k242 p32 hu
   let p34:=nn (fun hu=>k85 p31 hu p33)
   k145 p30 p34
  have k645:c 11 = 2 → c 60 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k421 hu a1
   let p1:=fun hu=>k643 hu a2
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k168 p2 hu
   let p4:=nn (fun hu=>k644 hu a0 a1 a2)
   let p5:=fun hu=>k135 hu p4
   let p6:=nn (fun hu=>k102 p3 hu p5)
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k124 a2 hu
   let p9:=nn (fun hu=>k64 hu p7 p8)
   let p10:=fun hu=>k350 hu p9
   let p11:=fun hu=>k258 hu p4
   let p12:=fun hu=>k385 hu p4
   let p13:=fun hu=>k637 hu a1 p11 p12 a2
   let p14:=fun hu=>k116 hu p6
   let p15:=fun hu=>k635 hu a2
   let p16:=nn (fun hu=>k638 hu p13 p11 p14 p15)
   let p17:=nn (fun hu=>k470 p16 p10 hu p14)
   let p18:=fun hu=>k139 p17 hu
   let p19:=nn (fun hu=>k28 p10 hu p18)
   let p20:=fun hu=>k301 p19 hu
   let p21:=fun hu=>k437 hu
   let p22:=fun hu=>k336 a0 hu
   let p23:=nn (fun hu=>k93 hu p21 p22)
   let p24:=fun hu=>k153 p23 hu
   let p25:=fun hu=>k292 hu a1
   let p26:=fun hu=>k465 hu p20 p24 p25 p12
   let p27:=fun hu=>k131 hu a1
   let p28:=fun hu=>k242 p17 hu
   let p29:=nn (fun hu=>k636 p13 p25 p27 p28 hu p4 p12 p14 p10)
   let p30:=fun hu=>k145 p29 hu
   k85 p26 p30 p28
  have k646:c 62 = 2 → c 40 ≠ 2 → c 60 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 hu a0
   let p1:=fun hu=>k637 hu a2 p0 a1 a3
   let p2:=fun hu=>k421 hu a2
   let p3:=fun hu=>k643 hu a3
   let p4:=nn (fun hu=>k15 hu p2 p3)
   let p5:=fun hu=>k168 p4 hu
   let p6:=fun hu=>k135 hu a0
   let p7:=nn (fun hu=>k102 p5 hu p6)
   let p8:=fun hu=>k116 hu p7
   let p9:=fun hu=>k635 hu a3
   let p10:=nn (fun hu=>k638 hu p1 p0 p8 p9)
   let p11:=fun hu=>k436 hu
   let p12:=fun hu=>k415 a3 hu
   let p13:=nn (fun hu=>k89 hu p11 p12)
   let p14:=fun hu=>k228 hu p13
   let p15:=fun hu=>k645 hu a2 a3
   let p16:=nn (fun hu=>k18 p14 hu p15)
   let p17:=fun hu=>k310 p16 hu
   let p18:=fun hu=>k159 a3 hu
   let p19:=nn (fun hu=>k97 hu p17 p18)
   let p20:=fun hu=>k300 hu p19
   let p21:=nn (fun hu=>k470 p10 p20 hu p8)
   let p22:=fun hu=>k488 hu p1 a1
   let p23:=fun hu=>k292 hu a2
   let p24:=fun hu=>k465 hu p17 p22 p23 a1
   let p25:=fun hu=>k131 hu a2
   let p26:=nn (fun hu=>k464 hu p17 p22 p1 p23 p25 p8 a0)
   let p27:=fun hu=>k145 p26 hu
   let p28:=nn (fun hu=>k85 p24 p27 hu)
   k242 p21 p28
  have k647:c 57 ≠ 0 → c 40 = 1 → c 62 ≠ 2 → c 40 ≠ 2 → c 50 ≠ 0 → c 17 ≠ 0 → c 12 ≠ 1 → c 2 ≠ 1 → c 35 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k580 hu a2 a3 a0
   let p1:=nn (fun hu=>k561 a1 hu a2 a0)
   let p2:=fun hu=>k5 p1 hu
   let p3:=fun hu=>k390 p1 hu
   let p4:=nn (fun hu=>k638 hu p0 p2 p3 a9)
   let p5:=nn (fun hu=>k470 p4 a5 hu p3)
   let p6:=nn (fun hu=>k557 a1 hu a2 a0)
   let p7:=fun hu=>k267 hu p6
   let p8:=fun hu=>k95 hu p6
   let p9:=nn (fun hu=>k462 hu a6 a0 a7 a3)
   let p10:=fun hu=>k280 hu p9
   let p11:=nn (fun hu=>k6 p10 a7 hu)
   let p12:=fun hu=>k174 p11 hu
   let p13:=fun hu=>k443 hu p7 p8 p12 a8
   let p14:=nn (fun hu=>k85 a4 p13 hu)
   k242 p5 p14
  have k648:c 40 ≠ 2 → c 60 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a2 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k645 hu a1 a2
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k310 p5 hu
   let p7:=fun hu=>k159 a2 hu
   let p8:=nn (fun hu=>k97 hu p6 p7)
   let p9:=fun hu=>k300 hu p8
   let p10:=fun hu=>k635 hu a2
   let p11:=fun hu=>k353 hu p8
   let p12:=fun hu=>k263 a1 hu
   let p13:=fun hu=>k646 hu a0 a1 a2
   let p14:=nn (fun hu=>k105 hu p12 p13)
   let p15:=fun hu=>k383 hu p14
   let p16:=nn (fun hu=>k69 p15 hu a0)
   let p17:=fun hu=>k218 p5 hu
   let p18:=fun hu=>k292 hu a1
   let p19:=fun hu=>k131 hu a1
   let p20:=nn (fun hu=>k647 hu p16 p13 a0 p11 p9 p17 p18 p19 p10)
   let p21:=fun hu=>k485 hu p6 p20
   let p22:=nn (fun hu=>k85 p11 hu p21)
   let p23:=fun hu=>k285 hu p20
   let p24:=fun hu=>k450 hu p21 p23 p18
   let p25:=fun hu=>k523 p22 hu p19 p24
   let p26:=nn (fun hu=>k43 hu p10 p25)
   let p27:=fun hu=>k407 p26 hu
   let p28:=nn (fun hu=>k488 p20 hu a0)
   let p29:=nn (fun hu=>k637 p28 a1 hu a0 a2)
   let p30:=fun hu=>k391 p29 hu
   let p31:=nn (fun hu=>k57 p27 hu p30)
   let p32:=fun hu=>k226 hu p31
   let p33:=fun hu=>k231 hu p26
   let p34:=fun hu=>k241 hu p22
   let p35:=nn (fun hu=>k10 p33 p34 hu)
   let p36:=fun hu=>k139 p35 hu
   k28 p9 p32 p36
  have k649:c 60 = 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a1 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k645 hu a0 a1
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k310 p5 hu
   let p7:=fun hu=>k159 a1 hu
   let p8:=nn (fun hu=>k97 hu p6 p7)
   let p9:=fun hu=>k300 hu p8
   let p10:=fun hu=>k635 hu a1
   let p11:=fun hu=>k353 hu p8
   let p12:=fun hu=>k292 hu a0
   let p13:=nn (fun hu=>k648 hu a0 a1)
   let p14:=fun hu=>k111 hu p13
   let p15:=nn (fun hu=>k6 hu p12 p14)
   let p16:=fun hu=>k280 p15 hu
   let p17:=fun hu=>k218 p5 hu
   let p18:=nn (fun hu=>k19 p16 p17 hu)
   let p19:=fun hu=>k314 p18 hu
   let p20:=nn (fun hu=>k85 p11 hu p19)
   let p21:=fun hu=>k131 hu a0
   let p22:=fun hu=>k172 p15 hu
   let p23:=fun hu=>k523 p20 hu p21 p22
   let p24:=nn (fun hu=>k43 hu p10 p23)
   let p25:=fun hu=>k231 hu p24
   let p26:=fun hu=>k241 hu p20
   let p27:=nn (fun hu=>k10 p25 p26 hu)
   let p28:=fun hu=>k139 p27 hu
   let p29:=nn (fun hu=>k28 p9 hu p28)
   let p30:=fun hu=>k407 p24 hu
   let p31:=fun hu=>k263 a0 hu
   let p32:=nn (fun hu=>k514 p13 p31 hu p24)
   let p33:=fun hu=>k117 hu p32
   let p34:=nn (fun hu=>k57 p30 hu p33)
   k226 p29 p34
  have k650:c 11 = 2 → c 2 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k219 a0 hu
   let p4:=nn (fun hu=>k556 a2 a1 p3 hu)
   k153 p2 p4
  have k651:c 27 = 0 → c 5 ≠ 1 → c 17 ≠ 0 → c 40 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 hu a0
   let p1:=nn (fun hu=>k10 p0 a1 hu)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k28 a2 hu p2)
   let p4:=fun hu=>k351 p3 hu
   let p5:=fun hu=>k536 hu a4 p4
   let p6:=fun hu=>k407 a0 hu
   let p7:=nn (fun hu=>k543 hu p2 p6 a4 p4)
   let p8:=fun hu=>k117 p7 hu
   let p9:=nn (fun hu=>k102 p5 hu p8)
   let p10:=nn (fun hu=>k514 a3 hu p8 a0)
   k134 p9 p10
  have k652:c 2 ≠ 1 → c 40 = 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a2 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k650 hu a0 a1
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k310 p5 hu
   let p7:=fun hu=>k159 a2 hu
   let p8:=nn (fun hu=>k97 hu p6 p7)
   let p9:=fun hu=>k353 hu p8
   let p10:=fun hu=>k111 hu a1
   let p11:=nn (fun hu=>k6 hu a0 p10)
   let p12:=fun hu=>k280 p11 hu
   let p13:=fun hu=>k218 p5 hu
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   let p15:=fun hu=>k314 p14 hu
   let p16:=nn (fun hu=>k85 p9 hu p15)
   let p17:=fun hu=>k241 hu p16
   let p18:=fun hu=>k300 hu p8
   let p19:=fun hu=>k643 hu a2
   let p20:=fun hu=>k651 hu p17 p18 a1 p19
   let p21:=fun hu=>k635 hu a2
   let p22:=nn (fun hu=>k43 p20 p21 hu)
   let p23:=fun hu=>k233 hu p22
   let p24:=nn (fun hu=>k10 hu p17 p23)
   let p25:=fun hu=>k172 p11 hu
   let p26:=nn (fun hu=>k523 p16 p22 hu p25)
   let p27:=fun hu=>k327 p22 hu
   let p28:=fun hu=>k526 hu p19
   let p29:=nn (fun hu=>k553 p26 hu p27 p28)
   k340 p24 p29
  have k653:c 50 = 1 → c 8 ≠ 0 → c 27 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k233 hu a2
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=nn (fun hu=>k523 a0 a2 hu a1)
   let p4:=fun hu=>k327 a2 hu
   let p5:=nn (fun hu=>k553 p3 hu p4 a3)
   k340 p2 p5
  have k654:c 50 = 0 → c 12 ≠ 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a2 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k353 a0 hu
   let p5:=fun hu=>k159 a2 hu
   let p6:=nn (fun hu=>k97 p4 hu p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k312 hu a0
   let p9:=nn (fun hu=>k19 p8 a1 hu)
   let p10:=fun hu=>k219 hu p9
   k18 p3 p7 p10
  have k655:c 50 = 2 → c 40 = 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k385 a1 hu
   let p1:=fun hu=>k314 hu a0
   let p2:=fun hu=>k242 hu a0
   let p3:=fun hu=>k146 hu a0
   let p4:=nn (fun hu=>k652 hu a1 a2)
   let p5:=fun hu=>k281 p4 hu
   let p6:=nn (fun hu=>k19 hu p5 p1)
   let p7:=fun hu=>k285 p6 hu
   let p8:=fun hu=>k643 hu a2
   let p9:=fun hu=>k635 hu a2
   let p10:=nn (fun hu=>k562 p0 hu p1 p2 p3 p7 p8 p9)
   let p11:=fun hu=>k87 hu a0
   let p12:=fun hu=>k159 a2 hu
   let p13:=nn (fun hu=>k625 p10 p11 hu p12)
   let p14:=fun hu=>k173 p4 hu
   let p15:=nn (fun hu=>k13 hu p14 p3)
   let p16:=fun hu=>k140 p15 hu
   let p17:=nn (fun hu=>k554 p4 hu p3 p8)
   let p18:=fun hu=>k261 hu p17
   let p19:=nn (fun hu=>k27 p16 hu p18)
   k341 p13 p19
  have k656:c 40 = 2 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k652 hu a0 a1)
   let p1:=fun hu=>k281 p0 hu
   let p2:=fun hu=>k654 hu p1 a1
   let p3:=fun hu=>k655 hu a0 a1
   let p4:=nn (fun hu=>k85 p2 hu p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k159 a1 hu
   let p7:=fun hu=>k625 hu p2 p5 p6
   let p8:=fun hu=>k643 hu a1
   let p9:=fun hu=>k651 hu p5 p7 a0 p8
   let p10:=fun hu=>k635 hu a1
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k526 hu p8
   let p13:=nn (fun hu=>k653 p4 hu p11 p12)
   let p14:=fun hu=>k327 p11 hu
   let p15:=nn (fun hu=>k554 p0 p14 hu p8)
   k14 p13 p15
  have k657:c 61 = 1 → c 62 ≠ 0 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 hu a0
   let p1:=fun hu=>k643 hu a2
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k420 p2 hu
   let p4:=fun hu=>k649 hu a2
   let p5:=fun hu=>k134 a0 hu
   let p6:=nn (fun hu=>k105 a1 p5 hu)
   let p7:=fun hu=>k264 hu p6
   k101 p3 p4 p7
  have k658:c 27 = 2 → c 2 ≠ 0 → c 50 = 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k643 hu a3
   let p1:=fun hu=>k526 hu p0
   let p2:=nn (fun hu=>k653 a2 hu a0 p1)
   let p3:=fun hu=>k327 a0 hu
   let p4:=fun hu=>k649 hu a3
   let p5:=nn (fun hu=>k559 p3 p4 a1 hu p0)
   k14 p2 p5
  have k659:c 2 = 1 → c 50 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k635 hu a2
   let p1:=fun hu=>k7 hu a0
   let p2:=fun hu=>k658 hu p1 a1 a2
   let p3:=nn (fun hu=>k43 hu p0 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k241 hu a1
   let p6:=nn (fun hu=>k10 p4 p5 hu)
   let p7:=fun hu=>k139 p6 hu
   let p8:=fun hu=>k407 p3 hu
   let p9:=fun hu=>k643 hu a2
   let p10:=fun hu=>k86 hu a1
   let p11:=fun hu=>k159 a2 hu
   let p12:=fun hu=>k625 hu p10 p5 p11
   let p13:=nn (fun hu=>k28 p12 hu p7)
   let p14:=fun hu=>k351 p13 hu
   let p15:=nn (fun hu=>k543 hu p7 p8 p9 p14)
   let p16:=fun hu=>k536 hu p9 p14
   let p17:=fun hu=>k110 a0 hu
   let p18:=fun hu=>k656 hu a2
   let p19:=nn (fun hu=>k69 hu p17 p18)
   let p20:=fun hu=>k383 p19 hu
   let p21:=fun hu=>k657 hu p20 a2
   let p22:=nn (fun hu=>k102 p16 p21 hu)
   k117 p15 p22
  have k660:c 27 = 0 → c 50 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k643 hu a2
   let p1:=fun hu=>k86 hu a1
   let p2:=fun hu=>k241 hu a1
   let p3:=fun hu=>k159 a2 hu
   let p4:=fun hu=>k625 hu p1 p2 p3
   let p5:=fun hu=>k231 hu a0
   let p6:=nn (fun hu=>k10 p5 p2 hu)
   let p7:=fun hu=>k139 p6 hu
   let p8:=nn (fun hu=>k28 p4 hu p7)
   let p9:=fun hu=>k351 p8 hu
   let p10:=fun hu=>k536 hu p0 p9
   let p11:=fun hu=>k407 a0 hu
   let p12:=nn (fun hu=>k543 hu p7 p11 p0 p9)
   let p13:=fun hu=>k117 p12 hu
   let p14:=nn (fun hu=>k102 p10 hu p13)
   let p15:=nn (fun hu=>k657 p14 hu a2)
   let p16:=fun hu=>k262 hu p15
   let p17:=fun hu=>k649 hu a2
   let p18:=fun hu=>k659 hu a1 a2
   let p19:=fun hu=>k651 a0 p2 p4 hu p0
   let p20:=fun hu=>k88 a1 hu
   let p21:=fun hu=>k265 a0 hu
   let p22:=fun hu=>k391 hu p12
   let p23:=fun hu=>k480 hu p21 p22
   let p24:=fun hu=>k488 hu p23 p19
   let p25:=fun hu=>k354 a1 hu
   let p26:=nn (fun hu=>k544 p18 p19 hu p20 p24 p25)
   let p27:=fun hu=>k280 hu p26
   let p28:=nn (fun hu=>k6 p27 p18 hu)
   let p29:=fun hu=>k293 p28 hu
   k101 p16 p17 p29
  have k661:c 50 = 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k660 hu a0 a1
   let p1:=fun hu=>k635 hu a1
   let p2:=nn (fun hu=>k43 p0 p1 hu)
   let p3:=nn (fun hu=>k658 p2 hu a0 a1)
   let p4:=fun hu=>k643 hu a1
   let p5:=fun hu=>k526 hu p4
   let p6:=nn (fun hu=>k653 a0 hu p2 p5)
   k172 p3 p6
  have k662:c 57 = 0 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k415 a1 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k153 hu a0
   let p5:=fun hu=>k437 hu
   let p6:=nn (fun hu=>k93 p4 p5 hu)
   let p7:=fun hu=>k336 hu p6
   let p8:=nn (fun hu=>k18 p3 hu p7)
   let p9:=fun hu=>k218 p8 hu
   let p10:=fun hu=>k654 hu p9 a1
   let p11:=fun hu=>k661 hu a1
   let p12:=fun hu=>k310 p8 hu
   let p13:=fun hu=>k485 hu p12 a0
   k85 p10 p11 p13
  have k663:c 12 ≠ 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k643 hu a1
   let p1:=fun hu=>k526 hu p0
   let p2:=fun hu=>k649 hu a1
   let p3:=fun hu=>k654 hu a0 a1
   let p4:=fun hu=>k661 hu a1
   let p5:=nn (fun hu=>k85 p3 p4 hu)
   let p6:=fun hu=>k314 hu p5
   let p7:=nn (fun hu=>k19 hu a0 p6)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k635 hu a1
   let p10:=fun hu=>k146 hu p5
   let p11:=nn (fun hu=>k559 hu p2 p8 p10 p0)
   let p12:=fun hu=>k327 hu p11
   let p13:=nn (fun hu=>k43 hu p9 p12)
   let p14:=fun hu=>k231 hu p13
   let p15:=fun hu=>k242 hu p5
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k341 p16 hu
   let p18:=fun hu=>k261 hu p11
   let p19:=nn (fun hu=>k27 hu p17 p18)
   let p20:=fun hu=>k140 hu p19
   let p21:=nn (fun hu=>k13 p20 hu p10)
   let p22:=fun hu=>k173 hu p21
   let p23:=nn (fun hu=>k6 p8 p22 hu)
   let p24:=fun hu=>k293 p23 hu
   let p25:=nn (fun hu=>k101 hu p2 p24)
   let p26:=fun hu=>k420 hu p25
   let p27:=nn (fun hu=>k15 p26 hu p0)
   let p28:=fun hu=>k307 p27 hu
   let p29:=fun hu=>k130 hu p25
   let p30:=fun hu=>k418 p21 hu
   let p31:=nn (fun hu=>k59 p29 p30 hu)
   let p32:=fun hu=>k424 hu p31
   k53 p1 p28 p32
  have k664:c 2 ≠ 0 → c 16 ≠ 1 → c 8 ≠ 2 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k643 hu a3
   let p1:=fun hu=>k526 hu p0
   let p2:=fun hu=>k649 hu a3
   let p3:=nn (fun hu=>k663 hu a3)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k6 a0 p4 hu)
   let p6:=fun hu=>k293 p5 hu
   let p7:=nn (fun hu=>k101 hu p2 p6)
   let p8:=fun hu=>k420 hu p7
   let p9:=nn (fun hu=>k15 p8 hu p0)
   let p10:=fun hu=>k307 p9 hu
   let p11:=nn (fun hu=>k53 p1 p10 hu)
   let p12:=fun hu=>k130 hu p7
   let p13:=nn (fun hu=>k559 hu p2 a0 a2 p0)
   let p14:=fun hu=>k261 hu p13
   let p15:=nn (fun hu=>k27 hu a1 p14)
   let p16:=fun hu=>k140 hu p15
   let p17:=nn (fun hu=>k13 p16 hu a2)
   let p18:=fun hu=>k418 p17 hu
   let p19:=nn (fun hu=>k59 p12 p18 hu)
   k424 p11 p19
  have k665:c 27 = 0 → c 50 = 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k231 hu a0
   let p1:=fun hu=>k242 hu a1
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k146 hu a1
   let p5:=nn (fun hu=>k664 hu p3 p4 a2)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k656 hu a2
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k384 p8 hu
   let p10:=fun hu=>k291 p5 hu
   let p11:=fun hu=>k649 hu a2
   let p12:=nn (fun hu=>k101 p10 p11 hu)
   let p13:=fun hu=>k264 p12 hu
   let p14:=nn (fun hu=>k105 hu p9 p13)
   let p15:=fun hu=>k133 hu p14
   let p16:=fun hu=>k314 hu a1
   let p17:=fun hu=>k662 hu a2
   let p18:=fun hu=>k643 hu a2
   let p19:=fun hu=>k44 a0 hu
   let p20:=nn (fun hu=>k562 p13 hu p16 p1 p4 p17 p18 p19)
   let p21:=fun hu=>k350 p20 hu
   let p22:=fun hu=>k124 a2 hu
   let p23:=nn (fun hu=>k64 p21 hu p22)
   let p24:=fun hu=>k321 p23 hu
   let p25:=fun hu=>k407 a0 hu
   let p26:=nn (fun hu=>k561 p8 hu p13 p17)
   let p27:=fun hu=>k390 p26 hu
   let p28:=nn (fun hu=>k57 p25 p27 hu)
   let p29:=fun hu=>k117 p28 hu
   k102 p15 p24 p29
  have k666:c 50 = 2 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k665 hu a0 a1
   let p1:=fun hu=>k635 hu a1
   let p2:=nn (fun hu=>k43 p0 p1 hu)
   let p3:=fun hu=>k327 p2 hu
   let p4:=fun hu=>k649 hu a1
   let p5:=fun hu=>k146 hu a0
   let p6:=fun hu=>k643 hu a1
   let p7:=nn (fun hu=>k559 p3 p4 hu p5 p6)
   let p8:=fun hu=>k291 p7 hu
   let p9:=fun hu=>k314 hu a0
   let p10:=fun hu=>k662 hu a1
   let p11:=nn (fun hu=>k558 p2 hu p9 p5 p10 p6)
   let p12:=fun hu=>k264 hu p11
   k101 p8 p4 p12
  have k667:c 2 = 0 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k661 hu a1
   let p1:=fun hu=>k666 hu a1
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k662 hu a1
   let p4:=fun hu=>k7 a0 hu
   let p5:=fun hu=>k656 hu a1
   let p6:=nn (fun hu=>k465 p2 hu p3 p4 p5)
   let p7:=fun hu=>k301 hu p6
   let p8:=fun hu=>k291 a0 hu
   let p9:=fun hu=>k649 hu a1
   let p10:=nn (fun hu=>k101 p8 p9 hu)
   let p11:=fun hu=>k264 p10 hu
   let p12:=fun hu=>k580 hu p11 p5 p3
   let p13:=fun hu=>k109 a0 hu
   let p14:=nn (fun hu=>k69 p13 hu p5)
   let p15:=nn (fun hu=>k561 p14 hu p11 p3)
   let p16:=fun hu=>k5 p15 hu
   let p17:=fun hu=>k390 p15 hu
   let p18:=fun hu=>k635 hu a1
   let p19:=nn (fun hu=>k638 hu p12 p16 p17 p18)
   let p20:=fun hu=>k407 p19 hu
   let p21:=nn (fun hu=>k57 p20 p17 hu)
   let p22:=fun hu=>k227 hu p21
   let p23:=nn (fun hu=>k28 hu p7 p22)
   let p24:=fun hu=>k350 p23 hu
   let p25:=fun hu=>k384 p14 hu
   let p26:=nn (fun hu=>k105 hu p25 p11)
   let p27:=fun hu=>k133 hu p26
   let p28:=fun hu=>k117 p21 hu
   let p29:=nn (fun hu=>k102 p27 hu p28)
   let p30:=fun hu=>k321 hu p29
   let p31:=fun hu=>k124 a1 hu
   k64 p24 p30 p31
  have k668:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k661 hu a0
   let p1:=fun hu=>k666 hu a0
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k667 hu a0
   let p5:=nn (fun hu=>k663 hu a0)
   let p6:=fun hu=>k281 hu p5
   let p7:=nn (fun hu=>k6 p4 p6 hu)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k13 p3 hu p8)
   let p10:=nn (fun hu=>k664 p4 hu p8 a0)
   k141 p9 p10
  have k669:c 4 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k606 a0 hu)
   k668 p0
  have k670:c 25 = 0 → False :=fun a0=>
   let p0:=fun hu=>k296 hu a0
   let p1:=nn (fun hu=>k606 p0 hu)
   k668 p1
  have k671:c 64 = 0 → False :=fun a0=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k606 p0 hu)
   k668 p1
  have k672:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k428 hu a0
   let p1:=nn (fun hu=>k606 p0 hu)
   k668 p1
  have k673:c 34 = 0 → c 45 ≠ 2 → c 24 ≠ 0 → c 44 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 0 → c 28 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k187 hu a0
   let p1:=fun hu=>k607 hu p0 a1 a6 a7 a8 a9
   let p2:=fun hu=>k127 a0 hu
   let p3:=fun hu=>k611 hu p1 p0 p2 a1 a2 a3 a4 a5 a7 a8
   k669 p3
  have k674:c 45 ≠ 2 → c 24 ≠ 0 → c 44 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 0 → c 21 ≠ 1 → c 34 ≠ 1 → c 28 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k670 hu
   let p1:=fun hu=>k672 hu
   let p2:=fun hu=>k673 hu a0 a1 a2 a3 a4 a5 a6 a9 a10
   let p3:=nn (fun hu=>k58 p2 a8 hu)
   let p4:=fun hu=>k363 hu p3
   let p5:=nn (fun hu=>k47 a9 hu p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=nn (fun hu=>k32 p1 p6 hu)
   let p8:=nn (fun hu=>k607 p7 hu a0 a5 a6 a9 a10)
   let p9:=fun hu=>k208 p8 hu
   let p10:=nn (fun hu=>k75 p9 hu a0)
   let p11:=fun hu=>k405 p10 hu
   let p12:=fun hu=>k129 p3 hu
   let p13:=nn (fun hu=>k78 hu p11 p12)
   let p14:=fun hu=>k176 hu p13
   let p15:=fun hu=>k438 hu
   let p16:=fun hu=>k671 hu
   let p17:=fun hu=>k365 p5 hu
   let p18:=nn (fun hu=>k108 p16 p17 hu)
   let p19:=fun hu=>k403 hu p18
   let p20:=nn (fun hu=>k70 a3 hu p19)
   let p21:=fun hu=>k359 p20 hu
   let p22:=nn (fun hu=>k73 p15 p21 hu)
   let p23:=fun hu=>k156 hu p22
   let p24:=nn (fun hu=>k71 p14 hu p23)
   let p25:=fun hu=>k294 hu p24
   let p26:=fun hu=>k399 hu p13
   let p27:=nn (fun hu=>k36 p26 a7 hu)
   let p28:=fun hu=>k299 p27 hu
   k41 p0 p25 p28
  have k675:c 42 = 1 → c 47 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a1)
   let p2:=fun hu=>k399 hu p1
   let p3:=fun hu=>k670 hu
   let p4:=fun hu=>k294 hu a0
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k299 hu p5
   k36 p2 a2 p6
  have k676:c 63 = 0 → c 20 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=nn (fun hu=>k33 p0 hu a1)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k386 hu a0
   let p4:=nn (fun hu=>k99 p3 a3 hu)
   let p5:=fun hu=>k330 hu p4
   let p6:=fun hu=>k192 hu p4
   let p7:=nn (fun hu=>k61 hu a2 p5)
   let p8:=fun hu=>k376 hu p7
   let p9:=fun hu=>k248 p7 hu
   let p10:=fun hu=>k223 p7 hu
   let p11:=fun hu=>k193 hu p7
   let p12:=fun hu=>k274 p7 hu
   let p13:=fun hu=>k269 p1 hu
   let p14:=nn (fun hu=>k38 hu p13 p6)
   let p15:=fun hu=>k201 p14 hu
   let p16:=fun hu=>k380 p1 hu
   let p17:=fun hu=>k112 hu a0
   let p18:=nn (fun hu=>k674 hu p8 p9 p10 p11 p12 p15 p16 p2 p17 a2)
   let p19:=fun hu=>k406 p18 hu
   let p20:=fun hu=>k675 hu p19 p16
   let p21:=fun hu=>k222 hu p18
   let p22:=fun hu=>k671 hu
   let p23:=nn (fun hu=>k519 p5 p6 p0 p20 p21 p2 hu p22)
   let p24:=fun hu=>k363 p23 hu
   let p25:=nn (fun hu=>k58 hu p2 p24)
   let p26:=fun hu=>k187 hu p25
   let p27:=fun hu=>k672 hu
   let p28:=fun hu=>k126 hu p23
   let p29:=nn (fun hu=>k32 p27 hu p28)
   let p30:=fun hu=>k196 hu p29
   let p31:=fun hu=>k210 hu p18
   k29 p26 p30 p31
  have k677:c 36 = 0 → c 15 ≠ 0 → c 52 ≠ 2 → c 21 ≠ 1 → c 22 ≠ 0 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k99 p0 a5 hu)
   let p2:=fun hu=>k192 hu p1
   let p3:=nn (fun hu=>k38 a4 hu p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k90 hu p4 a2)
   let p6:=fun hu=>k214 hu p5
   let p7:=fun hu=>k274 a0 hu
   let p8:=fun hu=>k371 p3 hu
   let p9:=nn (fun hu=>k83 p7 p8 hu)
   let p10:=fun hu=>k375 hu p9
   let p11:=nn (fun hu=>k65 p6 hu p10)
   let p12:=fun hu=>k357 hu p11
   let p13:=fun hu=>k670 hu
   let p14:=nn (fun hu=>k500 p5 hu a3 p13)
   let p15:=fun hu=>k394 hu p14
   k23 a1 p12 p15
  have k678:c 15 ≠ 0 → c 52 ≠ 2 → c 21 ≠ 1 → c 45 = 2 → c 22 ≠ 0 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k677 hu a0 a1 a2 a4 a6
   let p1:=nn (fun hu=>k61 p0 a5 hu)
   let p2:=fun hu=>k195 hu p1
   let p3:=fun hu=>k250 p1 hu
   let p4:=fun hu=>k406 a3 hu
   let p5:=fun hu=>k675 hu p4 a2
   let p6:=fun hu=>k499 hu p3 p5
   let p7:=fun hu=>k222 hu a3
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=nn (fun hu=>k51 hu p9 p2)
   let p11:=fun hu=>k198 hu p10
   let p12:=fun hu=>k247 hu a3
   let p13:=nn (fun hu=>k16 p11 hu p12)
   let p14:=fun hu=>k289 p13 hu
   let p15:=fun hu=>k492 hu p2 p11 p14 a5
   let p16:=nn (fun hu=>k23 a0 p14 hu)
   let p17:=fun hu=>k358 p16 hu
   let p18:=nn (fun hu=>k65 p15 hu p17)
   let p19:=fun hu=>k394 p16 hu
   let p20:=fun hu=>k670 hu
   let p21:=fun hu=>k500 hu p19 a2 p20
   let p22:=nn (fun hu=>k90 p21 hu a1)
   k215 p18 p22
  have k679:c 21 ≠ 1 → c 45 = 2 → c 20 = 0 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k672 hu
   let p1:=fun hu=>k379 a2 hu
   let p2:=nn (fun hu=>k36 p1 a0 hu)
   let p3:=fun hu=>k239 p2 hu
   let p4:=fun hu=>k268 a2 hu
   let p5:=nn (fun hu=>k678 hu p3 a0 a1 p4 a3 a4)
   let p6:=fun hu=>k234 p5 hu
   let p7:=fun hu=>k210 hu a1
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k196 p8 hu
   let p10:=fun hu=>k392 p5 hu
   let p11:=fun hu=>k670 hu
   let p12:=fun hu=>k299 p2 hu
   let p13:=nn (fun hu=>k41 p11 hu p12)
   let p14:=fun hu=>k166 p13 hu
   let p15:=nn (fun hu=>k67 p10 p14 hu)
   let p16:=fun hu=>k152 hu p15
   k32 p0 p9 p16
  have k680:c 15 = 0 → c 34 ≠ 1 → c 42 ≠ 2 → c 47 = 0 → c 21 ≠ 2 → c 10 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a5)
   let p2:=fun hu=>k356 a0 hu
   let p3:=fun hu=>k671 hu
   k516 a3 p1 a4 a2 a6 a1 p2 p3
  have k681:c 36 = 0 → c 41 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k671 hu
   let p1:=fun hu=>k223 a0 hu
   let p2:=nn (fun hu=>k70 p1 hu a1)
   let p3:=fun hu=>k402 p2 hu
   let p4:=fun hu=>k119 hu a0
   let p5:=nn (fun hu=>k22 p4 a2 hu)
   let p6:=fun hu=>k207 p5 hu
   k108 p0 p3 p6
  have k682:c 38 = 0 → c 49 ≠ 2 → c 52 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 a0 hu
   let p1:=nn (fun hu=>k83 p0 hu a1)
   let p2:=fun hu=>k371 hu p1
   let p3:=fun hu=>k214 a0 hu
   let p4:=nn (fun hu=>k90 p3 a2 hu)
   let p5:=fun hu=>k203 hu p4
   k38 a3 p2 p5
  have k683:c 45 = 2 → c 20 = 0 → c 14 ≠ 1 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k679 hu a0 a1 a3 a4)
   let p1:=fun hu=>k400 p0 hu
   let p2:=fun hu=>k406 a0 hu
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k670 hu
   let p6:=fun hu=>k298 p0 hu
   let p7:=nn (fun hu=>k41 p5 p6 hu)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k71 p4 hu p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k222 hu a0
   let p12:=nn (fun hu=>k54 hu p10 p11)
   let p13:=fun hu=>k277 hu p12
   let p14:=fun hu=>k438 hu
   let p15:=fun hu=>k155 p9 hu
   let p16:=nn (fun hu=>k73 p14 p15 hu)
   let p17:=fun hu=>k360 hu p16
   let p18:=fun hu=>k681 hu p17 a2
   let p19:=nn (fun hu=>k61 p18 a3 hu)
   let p20:=fun hu=>k195 hu p19
   let p21:=nn (fun hu=>k51 p13 hu p20)
   let p22:=fun hu=>k199 hu p21
   let p23:=fun hu=>k247 hu a0
   let p24:=nn (fun hu=>k16 hu p22 p23)
   let p25:=fun hu=>k378 hu p19
   let p26:=fun hu=>k276 p19 hu
   let p27:=fun hu=>k238 p0 hu
   let p28:=fun hu=>k268 a1 hu
   let p29:=fun hu=>k682 hu p26 p27 p28
   let p30:=nn (fun hu=>k510 p24 p25 p29 hu)
   let p31:=fun hu=>k393 p30 hu
   let p32:=fun hu=>k167 p7 hu
   let p33:=nn (fun hu=>k67 hu p31 p32)
   let p34:=fun hu=>k337 p33 hu
   let p35:=fun hu=>k211 p24 hu
   let p36:=nn (fun hu=>k40 p35 hu p25)
   let p37:=fun hu=>k180 p36 hu
   let p38:=nn (fun hu=>k65 p29 p37 hu)
   let p39:=fun hu=>k216 p38 hu
   k90 p34 p27 p39
  have k684:c 15 = 1 → c 39 ≠ 2 → c 38 ≠ 0 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k337 p1 hu
   let p3:=fun hu=>k357 a0 hu
   let p4:=nn (fun hu=>k65 a2 p3 hu)
   let p5:=fun hu=>k216 p4 hu
   k90 p2 a3 p5
  have k685:c 18 = 1 → c 47 ≠ 1 → c 45 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a2)
   let p2:=fun hu=>k404 p1 hu
   let p3:=fun hu=>k188 a0 hu
   let p4:=nn (fun hu=>k58 a3 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   k78 p2 a1 p5
  have k686:c 18 ≠ 2 → c 18 ≠ 1 → c 10 ≠ 0 → c 15 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k29 hu a1 a0)
   let p1:=fun hu=>k208 p0 hu
   let p2:=fun hu=>k511 hu p1 a0 a3
   let p3:=nn (fun hu=>k16 a2 hu p2)
   let p4:=nn (fun hu=>k75 p1 hu a4)
   k246 p3 p4
  have k687:c 21 = 1 → c 36 = 2 → c 45 ≠ 2 → c 22 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k670 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=nn (fun hu=>k41 p0 p1 hu)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k276 a1 hu
   let p5:=fun hu=>k238 a0 hu
   let p6:=fun hu=>k682 hu p4 p5 a3
   let p7:=fun hu=>k684 hu p3 p6 p5
   let p8:=fun hu=>k400 a0 hu
   let p9:=fun hu=>k685 hu p8 a2 a4
   let p10:=fun hu=>k378 hu a1
   let p11:=fun hu=>k510 hu p10 p6 p7
   let p12:=nn (fun hu=>k686 hu p9 p11 p7 a2)
   let p13:=fun hu=>k236 hu p12
   let p14:=nn (fun hu=>k23 hu p7 p13)
   let p15:=fun hu=>k392 p14 hu
   let p16:=fun hu=>k672 hu
   let p17:=fun hu=>k197 p12 hu
   let p18:=nn (fun hu=>k32 p16 hu p17)
   let p19:=fun hu=>k151 p18 hu
   k67 p15 p19 p3
  have k688:c 47 = 0 → c 31 ≠ 0 → c 42 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu a0
   let p1:=nn (fun hu=>k75 p0 hu a3)
   let p2:=fun hu=>k221 hu p1
   let p3:=fun hu=>k176 hu a0
   let p4:=nn (fun hu=>k71 p3 a2 hu)
   let p5:=fun hu=>k273 hu p4
   k54 a1 p2 p5
  have k689:c 36 = 2 → c 45 ≠ 2 → c 21 ≠ 0 → c 22 ≠ 0 → c 34 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k250 a0 hu
   let p2:=fun hu=>k687 hu a0 a1 a3 a4
   let p3:=nn (fun hu=>k36 a2 p2 hu)
   let p4:=fun hu=>k401 p3 hu
   let p5:=fun hu=>k675 hu p4 p2
   let p6:=fun hu=>k499 hu p1 p5
   let p7:=fun hu=>k688 hu p6 p5 a1
   let p8:=nn (fun hu=>k78 p7 hu p4)
   let p9:=fun hu=>k405 hu p8
   let p10:=nn (fun hu=>k75 hu p9 a1)
   let p11:=fun hu=>k245 hu p10
   let p12:=fun hu=>k239 p3 hu
   let p13:=fun hu=>k670 hu
   let p14:=fun hu=>k224 a0 hu
   let p15:=fun hu=>k501 hu p8 p12 a5 p13 p14
   let p16:=fun hu=>k128 hu p8
   let p17:=nn (fun hu=>k58 a4 p16 hu)
   let p18:=fun hu=>k189 hu p17
   let p19:=nn (fun hu=>k29 p15 hu p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k492 hu p0 p11 p20 a5
   let p22:=fun hu=>k672 hu
   let p23:=fun hu=>k196 p19 hu
   let p24:=nn (fun hu=>k32 p22 p23 hu)
   let p25:=fun hu=>k152 p24 hu
   let p26:=fun hu=>k500 hu p25 p2 p13
   let p27:=fun hu=>k522 hu p20 p25 p26
   let p28:=nn (fun hu=>k65 p21 hu p27)
   let p29:=nn (fun hu=>k90 p26 hu p12)
   k215 p28 p29
  have k690:c 47 = 1 → c 52 ≠ 1 → c 45 ≠ 2 → c 21 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k672 hu
   let p1:=fun hu=>k405 hu a0
   let p2:=nn (fun hu=>k75 hu p1 a2)
   let p3:=fun hu=>k208 hu p2
   let p4:=fun hu=>k128 hu a0
   let p5:=nn (fun hu=>k58 a4 p4 hu)
   let p6:=fun hu=>k189 hu p5
   let p7:=nn (fun hu=>k29 p3 hu p6)
   let p8:=fun hu=>k196 p7 hu
   let p9:=nn (fun hu=>k32 p0 p8 hu)
   let p10:=fun hu=>k400 hu a0
   let p11:=nn (fun hu=>k36 a3 p10 hu)
   let p12:=fun hu=>k239 p11 hu
   let p13:=nn (fun hu=>k90 hu a1 p12)
   let p14:=fun hu=>k670 hu
   let p15:=nn (fun hu=>k500 p13 hu p10 p14)
   k152 p9 p15
  have k691:c 21 ≠ 1 → c 47 ≠ 1 → c 36 = 0 → c 45 ≠ 2 → c 21 ≠ 0 → c 22 ≠ 0 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k36 a4 a0 hu)
   let p1:=fun hu=>k239 p0 hu
   let p2:=nn (fun hu=>k677 a2 hu p1 a0 a5 a7)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k401 p0 hu
   let p5:=nn (fun hu=>k78 hu a1 p4)
   let p6:=fun hu=>k404 hu p5
   let p7:=nn (fun hu=>k75 p6 hu a3)
   let p8:=fun hu=>k246 hu p7
   let p9:=nn (fun hu=>k16 p3 p8 hu)
   let p10:=fun hu=>k200 p9 hu
   let p11:=fun hu=>k24 p2 hu
   let p12:=fun hu=>k274 a2 hu
   let p13:=fun hu=>k328 a2 hu
   let p14:=nn (fun hu=>k99 p13 a7 hu)
   let p15:=fun hu=>k192 hu p14
   let p16:=nn (fun hu=>k38 a5 hu p15)
   let p17:=fun hu=>k371 p16 hu
   let p18:=nn (fun hu=>k83 p12 p17 hu)
   let p19:=fun hu=>k375 hu p18
   k493 p10 p3 p11 p12 p19 a6
  have k692:c 63 = 1 → c 20 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k33 hu p0 a1)
   let p2:=fun hu=>k148 hu a0
   let p3:=fun hu=>k683 hu p1 p2 a2 a3
   let p4:=fun hu=>k379 p1 hu
   let p5:=fun hu=>k268 p1 hu
   let p6:=fun hu=>k163 p1 hu
   let p7:=fun hu=>k689 hu p3 p4 p5 p6 a2
   let p8:=nn (fun hu=>k61 hu a2 p7)
   let p9:=fun hu=>k248 p8 hu
   let p10:=fun hu=>k438 hu
   let p11:=nn (fun hu=>k681 p8 hu p2)
   let p12:=fun hu=>k360 p11 hu
   let p13:=nn (fun hu=>k73 p10 hu p12)
   let p14:=fun hu=>k323 p13 hu
   let p15:=nn (fun hu=>k74 p9 p14 hu)
   let p16:=fun hu=>k186 hu p15
   let p17:=fun hu=>k155 hu p13
   let p18:=fun hu=>k670 hu
   let p19:=fun hu=>k328 p8 hu
   let p20:=nn (fun hu=>k99 p19 a3 hu)
   let p21:=fun hu=>k192 hu p20
   let p22:=nn (fun hu=>k38 p5 hu p21)
   let p23:=fun hu=>k202 p22 hu
   let p24:=fun hu=>k690 hu p23 p3 p4 p6
   let p25:=nn (fun hu=>k691 hu p24 p8 p3 p4 p5 a2 a3)
   let p26:=fun hu=>k298 p25 hu
   let p27:=nn (fun hu=>k41 p18 p26 hu)
   let p28:=fun hu=>k295 p27 hu
   let p29:=nn (fun hu=>k71 hu p17 p28)
   let p30:=fun hu=>k176 p29 hu
   let p31:=fun hu=>k610 hu p16 p17 p30
   let p32:=nn (fun hu=>k75 hu p31 p3)
   let p33:=fun hu=>k193 hu p8
   let p34:=nn (fun hu=>k609 p32 hu p16 p33)
   let p35:=fun hu=>k289 p34 hu
   let p36:=fun hu=>k208 hu p32
   let p37:=fun hu=>k685 hu p24 p3 p6
   let p38:=nn (fun hu=>k29 p36 p37 hu)
   let p39:=fun hu=>k236 hu p38
   let p40:=nn (fun hu=>k23 hu p35 p39)
   let p41:=fun hu=>k392 p40 hu
   let p42:=fun hu=>k672 hu
   let p43:=fun hu=>k197 p38 hu
   let p44:=nn (fun hu=>k32 p42 hu p43)
   let p45:=fun hu=>k151 p44 hu
   let p46:=fun hu=>k167 p27 hu
   k67 p41 p45 p46
  have k693:c 20 = 0 → c 58 = 0 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k328 hu a1
   let p1:=nn (fun hu=>k61 p0 a2 hu)
   let p2:=fun hu=>k379 a0 hu
   let p3:=fun hu=>k190 hu a1
   let p4:=fun hu=>k163 a0 hu
   let p5:=nn (fun hu=>k689 p1 hu p2 p3 p4 a2)
   let p6:=nn (fun hu=>k679 hu p5 a0 a2 a3)
   let p7:=fun hu=>k400 p6 hu
   let p8:=fun hu=>k406 p5 hu
   let p9:=nn (fun hu=>k78 hu p7 p8)
   let p10:=fun hu=>k176 hu p9
   let p11:=fun hu=>k670 hu
   let p12:=fun hu=>k298 p6 hu
   let p13:=nn (fun hu=>k41 p11 p12 hu)
   let p14:=fun hu=>k295 p13 hu
   let p15:=nn (fun hu=>k71 p10 hu p14)
   let p16:=fun hu=>k272 hu p15
   let p17:=fun hu=>k222 hu p5
   let p18:=nn (fun hu=>k54 hu p16 p17)
   let p19:=fun hu=>k277 hu p18
   let p20:=fun hu=>k378 hu p1
   let p21:=fun hu=>k276 p1 hu
   let p22:=fun hu=>k238 p6 hu
   let p23:=fun hu=>k682 hu p21 p22 p3
   let p24:=fun hu=>k167 p13 hu
   let p25:=fun hu=>k684 hu p24 p23 p22
   let p26:=fun hu=>k510 hu p20 p23 p25
   let p27:=fun hu=>k247 hu p5
   let p28:=nn (fun hu=>k16 p26 hu p27)
   let p29:=fun hu=>k199 p28 hu
   let p30:=fun hu=>k195 hu p1
   k51 p19 p29 p30
  have k694:c 15 = 0 → c 52 ≠ 2 → c 18 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=fun hu=>k24 a0 hu
   let p2:=fun hu=>k672 hu
   let p3:=fun hu=>k234 a0 hu
   let p4:=nn (fun hu=>k29 p3 hu a2)
   let p5:=fun hu=>k196 p4 hu
   let p6:=nn (fun hu=>k32 p2 p5 hu)
   let p7:=fun hu=>k152 p6 hu
   let p8:=fun hu=>k670 hu
   let p9:=fun hu=>k500 hu p7 a3 p8
   let p10:=fun hu=>k522 hu p1 p7 p9
   let p11:=nn (fun hu=>k65 p0 hu p10)
   let p12:=nn (fun hu=>k90 p9 hu a1)
   k215 p11 p12
  have k695:c 18 = 1 → c 39 ≠ 2 → c 52 = 1 → c 45 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k215 hu a2
   let p1:=fun hu=>k235 hu a0
   let p2:=fun hu=>k91 hu a2
   let p3:=fun hu=>k522 hu p1 a1 p2
   let p4:=nn (fun hu=>k65 hu p0 p3)
   let p5:=fun hu=>k209 a0 hu
   let p6:=nn (fun hu=>k75 hu p5 a3)
   let p7:=fun hu=>k245 hu p6
   k492 p4 a4 p7 p1 a5
  have k696:c 18 = 0 → c 45 ≠ 2 → c 52 ≠ 2 → c 34 ≠ 1 → c 36 = 2 → c 22 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=nn (fun hu=>k689 a4 a1 hu a5 p0 a6)
   let p2:=fun hu=>k399 p1 hu
   let p3:=fun hu=>k208 a0 hu
   let p4:=nn (fun hu=>k75 p3 hu a1)
   let p5:=fun hu=>k405 p4 hu
   let p6:=nn (fun hu=>k58 p0 a3 hu)
   let p7:=fun hu=>k129 p6 hu
   k78 p2 p5 p7
  have k697:c 20 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k672 hu
   let p1:=fun hu=>k676 hu a0 a1 a2
   let p2:=fun hu=>k692 hu a0 a1 a2
   let p3:=nn (fun hu=>k107 p1 p2 hu)
   let p4:=fun hu=>k388 hu p3
   let p5:=nn (fun hu=>k99 hu a2 p4)
   let p6:=fun hu=>k693 hu p5 a1 a2
   let p7:=nn (fun hu=>k33 p6 hu a0)
   let p8:=nn (fun hu=>k517 p7 p1 a2 hu)
   let p9:=fun hu=>k203 p8 hu
   let p10:=fun hu=>k164 p7 hu
   let p11:=fun hu=>k114 hu p3
   let p12:=fun hu=>k491 hu p10 p0 p11
   let p13:=fun hu=>k380 p7 hu
   let p14:=fun hu=>k694 hu p9 p12 p13
   let p15:=fun hu=>k190 hu p5
   let p16:=fun hu=>k678 p14 p9 p13 hu p15 a1 a2
   let p17:=fun hu=>k328 hu p5
   let p18:=nn (fun hu=>k61 p17 a1 hu)
   let p19:=fun hu=>k696 hu p16 p9 p10 p18 p15 a1
   let p20:=nn (fun hu=>k29 p19 hu p12)
   let p21:=fun hu=>k196 p20 hu
   let p22:=nn (fun hu=>k32 p0 p21 hu)
   let p23:=fun hu=>k152 p22 hu
   let p24:=fun hu=>k670 hu
   let p25:=fun hu=>k500 hu p23 p13 p24
   let p26:=fun hu=>k195 hu p18
   let p27:=fun hu=>k695 p20 p23 hu p16 p26 a1
   k90 p25 p27 p9
  have k698:c 18 = 1 → c 15 ≠ 0 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a2)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k23 a1 p3 hu)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k16 p2 hu p5)
   let p7:=nn (fun hu=>k697 hu a3 a4)
   let p8:=fun hu=>k188 a0 hu
   let p9:=fun hu=>k672 hu
   let p10:=fun hu=>k196 a0 hu
   let p11:=nn (fun hu=>k32 p9 p10 hu)
   let p12:=fun hu=>k126 p11 hu
   let p13:=fun hu=>k671 hu
   let p14:=nn (fun hu=>k521 p7 a3 a4 p1 hu p8 p3 p12 p13)
   k212 p6 p14
  have k699:c 34 ≠ 1 → c 18 ≠ 1 → c 15 ≠ 0 → c 52 ≠ 1 → c 22 ≠ 0 → c 52 ≠ 0 → c 21 ≠ 1 → c 45 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k669 hu)
   let p1:=nn (fun hu=>k58 hu a0 a8)
   let p2:=fun hu=>k187 hu p1
   let p3:=nn (fun hu=>k29 p2 a1 hu)
   let p4:=fun hu=>k197 p3 hu
   let p5:=fun hu=>k127 p1 hu
   let p6:=fun hu=>k236 hu p3
   let p7:=nn (fun hu=>k23 a2 hu p6)
   let p8:=nn (fun hu=>k90 a5 a3 hu)
   let p9:=fun hu=>k339 hu p8
   let p10:=nn (fun hu=>k684 p7 p9 hu a3)
   let p11:=fun hu=>k179 hu p10
   let p12:=nn (fun hu=>k682 p10 hu a3 a4)
   let p13:=fun hu=>k276 hu p12
   let p14:=nn (fun hu=>k61 hu a9 p13)
   let p15:=fun hu=>k248 p14 hu
   let p16:=fun hu=>k223 p14 hu
   let p17:=fun hu=>k193 hu p14
   let p18:=fun hu=>k361 hu p1
   k611 p0 p4 p2 p5 a7 p11 p15 p16 p17 a5 p18
  have k700:c 43 = 1 → c 44 ≠ 0 → c 29 ≠ 0 → c 10 ≠ 1 → c 47 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k323 a0 hu
   let p1:=nn (fun hu=>k74 a1 p0 hu)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k609 hu a3 p2 a2
   let p4:=fun hu=>k155 hu a0
   let p5:=fun hu=>k610 hu p2 p4 a4
   k75 p3 p5 a5
  have k701:c 14 = 1 → c 28 ≠ 1 → c 63 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k107 hu p0 a2)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k671 hu
   let p4:=fun hu=>k206 a0 hu
   let p5:=nn (fun hu=>k108 p3 p4 hu)
   let p6:=fun hu=>k366 hu p5
   k47 p2 a1 p6
  have k702:c 10 = 1 → c 18 ≠ 1 → c 15 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k23 a2 p0 hu)
   let p2:=fun hu=>k17 hu a0
   let p3:=nn (fun hu=>k686 hu a1 p2 p0 a3)
   k236 p1 p3
  have k703:c 36 = 2 → c 10 = 0 → c 15 ≠ 1 → c 52 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k378 hu a0
   let p1:=nn (fun hu=>k510 a1 p0 hu a2)
   let p2:=fun hu=>k276 a0 hu
   k682 p1 p2 a3 a4
  have k704:c 15 ≠ 1 → c 14 ≠ 1 → c 18 ≠ 1 → c 15 ≠ 0 → c 52 ≠ 1 → c 22 ≠ 0 → c 47 ≠ 0 → c 45 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k23 a3 a0 hu)
   let p1:=fun hu=>k236 p0 hu
   let p2:=nn (fun hu=>k686 p1 a2 hu a0 a7)
   let p3:=fun hu=>k703 hu p2 a0 a4 a5
   let p4:=nn (fun hu=>k61 hu a8 p3)
   let p5:=nn (fun hu=>k681 p4 hu a1)
   let p6:=fun hu=>k438 hu
   let p7:=fun hu=>k248 p4 hu
   let p8:=fun hu=>k193 hu p4
   let p9:=fun hu=>k702 hu a2 a3 a7
   let p10:=fun hu=>k700 hu p7 p8 p9 a6 a7
   let p11:=nn (fun hu=>k73 p6 p10 hu)
   k360 p5 p11
  have k705:c 15 ≠ 0 → c 22 ≠ 0 → c 21 ≠ 1 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k698 hu a0 a3 a4 a5
   let p1:=nn (fun hu=>k697 hu a4 a5)
   let p2:=fun hu=>k270 p1 hu
   let p3:=nn (fun hu=>k38 a1 hu p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k381 p1 hu
   let p6:=nn (fun hu=>k36 hu a2 p5)
   let p7:=fun hu=>k237 p6 hu
   let p8:=fun hu=>k165 p1 hu
   let p9:=nn (fun hu=>k699 hu p0 a0 p4 a1 p7 a2 a3 p8 a4)
   let p10:=fun hu=>k362 hu p9
   let p11:=fun hu=>k255 p1 hu
   let p12:=fun hu=>k701 hu p10 p11
   let p13:=fun hu=>k399 p6 hu
   let p14:=nn (fun hu=>k704 hu p12 p0 a0 p4 a1 p13 a3 a4)
   let p15:=nn (fun hu=>k90 p7 p4 hu)
   let p16:=fun hu=>k339 hu p15
   let p17:=nn (fun hu=>k684 p14 p16 hu p4)
   let p18:=nn (fun hu=>k682 p17 hu p4 a1)
   let p19:=fun hu=>k276 hu p18
   let p20:=nn (fun hu=>k61 hu a4 p19)
   let p21:=nn (fun hu=>k681 p20 hu p12)
   let p22:=fun hu=>k438 hu
   let p23:=fun hu=>k248 p20 hu
   let p24:=fun hu=>k193 hu p20
   let p25:=fun hu=>k702 hu p0 a0 a3
   let p26:=fun hu=>k700 hu p23 p24 p25 p13 a3
   let p27:=nn (fun hu=>k73 p22 p26 hu)
   k360 p21 p27
  have k706:c 22 ≠ 0 → c 21 ≠ 1 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k697 hu a3 a4)
   let p1:=nn (fun hu=>k705 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k356 p1 hu
   let p3:=fun hu=>k381 p0 hu
   let p4:=nn (fun hu=>k36 hu a1 p3)
   let p5:=fun hu=>k237 p4 hu
   let p6:=fun hu=>k270 p0 hu
   let p7:=nn (fun hu=>k38 a0 hu p6)
   let p8:=fun hu=>k202 p7 hu
   let p9:=nn (fun hu=>k90 p5 p8 hu)
   let p10:=fun hu=>k216 hu p9
   let p11:=nn (fun hu=>k65 p2 hu p10)
   let p12:=fun hu=>k180 hu p11
   let p13:=fun hu=>k672 hu
   let p14:=nn (fun hu=>k608 p1 p10 hu p5)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k32 p13 p15 hu)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k288 hu p1
   let p19:=fun hu=>k24 p1 hu
   let p20:=nn (fun hu=>k686 p17 hu p18 p19 a2)
   let p21:=fun hu=>k188 p20 hu
   let p22:=fun hu=>k126 p16 hu
   let p23:=fun hu=>k671 hu
   let p24:=fun hu=>k521 p0 a3 a4 hu p12 p21 p19 p22 p23
   let p25:=fun hu=>k209 p20 hu
   k75 p24 p25 a2
  have k707:c 34 ≠ 1 → c 24 ≠ 0 → c 44 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 0 → c 21 ≠ 1 → c 45 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k58 hu a0 a9)
   let p1:=fun hu=>k187 hu p0
   let p2:=fun hu=>k361 hu p0
   let p3:=fun hu=>k607 hu p1 a8 a5 a6 p2 a10
   let p4:=fun hu=>k127 p0 hu
   let p5:=fun hu=>k611 hu p3 p1 p4 a8 a1 a2 a3 a4 a6 p2
   k669 p5
  have k708:c 21 ≠ 1 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k672 hu
   let p1:=nn (fun hu=>k706 hu a0 a1 a2 a3)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k99 p2 a3 hu)
   let p4:=fun hu=>k330 hu p3
   let p5:=nn (fun hu=>k61 hu a2 p4)
   let p6:=fun hu=>k376 hu p5
   let p7:=fun hu=>k248 p5 hu
   let p8:=fun hu=>k223 p5 hu
   let p9:=fun hu=>k193 hu p5
   let p10:=fun hu=>k370 p1 hu
   let p11:=fun hu=>k201 p1 hu
   let p12:=nn (fun hu=>k697 hu a2 a3)
   let p13:=fun hu=>k165 p12 hu
   let p14:=nn (fun hu=>k707 hu p6 p7 p8 p9 p10 p11 a0 a1 p13 a2)
   let p15:=fun hu=>k188 hu p14
   let p16:=fun hu=>k438 hu
   let p17:=fun hu=>k362 hu p14
   let p18:=fun hu=>k255 p12 hu
   let p19:=fun hu=>k701 hu p17 p18
   let p20:=nn (fun hu=>k681 p5 hu p19)
   let p21:=fun hu=>k360 p20 hu
   let p22:=nn (fun hu=>k73 p16 hu p21)
   let p23:=fun hu=>k381 p12 hu
   let p24:=nn (fun hu=>k36 hu a0 p23)
   let p25:=fun hu=>k399 p24 hu
   let p26:=nn (fun hu=>k700 p22 p7 p9 hu p25 a1)
   let p27:=fun hu=>k17 hu p26
   let p28:=nn (fun hu=>k702 p26 p15 hu a1)
   let p29:=fun hu=>k24 p28 hu
   let p30:=nn (fun hu=>k686 hu p15 p27 p29 a1)
   let p31:=fun hu=>k197 p30 hu
   let p32:=nn (fun hu=>k32 p0 hu p31)
   let p33:=fun hu=>k212 p26 hu
   let p34:=nn (fun hu=>k40 p6 p33 hu)
   let p35:=fun hu=>k181 p34 hu
   let p36:=nn (fun hu=>k608 p28 p35 hu p11)
   k151 p32 p36
  have k709:c 10 = 1 → c 38 ≠ 2 → c 52 ≠ 0 → c 18 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k672 hu
   let p1:=fun hu=>k17 hu a0
   let p2:=fun hu=>k289 a0 hu
   let p3:=nn (fun hu=>k686 hu a3 p1 p2 a4)
   let p4:=fun hu=>k197 p3 hu
   let p5:=nn (fun hu=>k32 p0 hu p4)
   let p6:=nn (fun hu=>k702 a0 a3 hu a4)
   let p7:=nn (fun hu=>k608 p6 a1 hu a2)
   k151 p5 p7
  have k710:c 43 = 1 → c 10 ≠ 1 → c 44 ≠ 0 → c 29 ≠ 0 → c 42 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k71 hu p0 a4)
   let p2:=nn (fun hu=>k700 a0 a2 a3 a1 hu a5)
   k176 p1 p2
  have k711:c 22 = 0 → c 18 ≠ 1 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k99 p0 a4 hu)
   let p2:=fun hu=>k330 hu p1
   let p3:=nn (fun hu=>k61 hu a3 p2)
   let p4:=fun hu=>k376 hu p3
   let p5:=fun hu=>k248 p3 hu
   let p6:=fun hu=>k223 p3 hu
   let p7:=fun hu=>k193 hu p3
   let p8:=fun hu=>k370 a0 hu
   let p9:=fun hu=>k201 a0 hu
   let p10:=fun hu=>k438 hu
   let p11:=nn (fun hu=>k708 hu a2 a3 a4)
   let p12:=fun hu=>k238 p11 hu
   let p13:=nn (fun hu=>k90 p9 p12 hu)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k709 hu p14 p9 a1 a2
   let p16:=fun hu=>k670 hu
   let p17:=fun hu=>k298 p11 hu
   let p18:=nn (fun hu=>k41 p16 p17 hu)
   let p19:=fun hu=>k295 p18 hu
   let p20:=fun hu=>k710 hu p15 p5 p7 p19 a2
   let p21:=nn (fun hu=>k73 p10 p20 hu)
   let p22:=fun hu=>k360 hu p21
   let p23:=nn (fun hu=>k681 p3 p22 hu)
   let p24:=nn (fun hu=>k697 hu a3 a4)
   let p25:=fun hu=>k255 p24 hu
   let p26:=nn (fun hu=>k701 p23 hu p25)
   let p27:=fun hu=>k48 hu p26
   let p28:=fun hu=>k673 hu a2 p4 p5 p6 p7 p8 p9 p27 a3
   let p29:=fun hu=>k362 p26 hu
   let p30:=fun hu=>k165 p24 hu
   k58 p28 p29 p30
  have k712:c 36 = 0 → c 41 ≠ 2 → c 44 ≠ 0 → c 29 ≠ 0 → c 52 ≠ 0 → c 45 ≠ 2 → c 63 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k376 hu a0
   let p1:=fun hu=>k223 a0 hu
   let p2:=fun hu=>k274 a0 hu
   let p3:=nn (fun hu=>k681 a0 a1 hu)
   let p4:=nn (fun hu=>k701 p3 hu a6)
   let p5:=fun hu=>k48 hu p4
   let p6:=fun hu=>k673 hu a5 p0 a2 p1 a3 p2 a4 p5 a8
   let p7:=fun hu=>k362 p4 hu
   k58 p6 p7 a7
  have k713:c 36 = 2 → c 52 ≠ 0 → c 22 ≠ 0 → c 18 ≠ 1 → c 21 = 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k670 hu
   let p1:=fun hu=>k298 a4 hu
   let p2:=nn (fun hu=>k41 p0 p1 hu)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k276 a0 hu
   let p5:=fun hu=>k238 a4 hu
   let p6:=fun hu=>k682 hu p4 p5 a2
   let p7:=fun hu=>k684 hu p3 p6 p5
   let p8:=nn (fun hu=>k687 a4 a0 a5 a2 hu)
   let p9:=fun hu=>k187 hu p8
   let p10:=nn (fun hu=>k29 p9 a3 hu)
   let p11:=fun hu=>k236 hu p10
   let p12:=nn (fun hu=>k23 hu p7 p11)
   let p13:=nn (fun hu=>k90 a1 p5 hu)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k672 hu
   let p16:=fun hu=>k197 p10 hu
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k151 p17 hu
   k608 p12 p14 p18 a1
  have k714:c 29 ≠ 0 → c 36 = 0 → c 10 ≠ 1 → c 52 ≠ 0 → c 42 ≠ 2 → c 45 ≠ 2 → c 63 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k248 a1 hu
   let p1:=nn (fun hu=>k712 a1 hu p0 a0 a3 a5 a6 a7 a8)
   let p2:=fun hu=>k438 hu
   let p3:=fun hu=>k710 hu a2 p0 a0 a4 a5
   let p4:=nn (fun hu=>k73 p2 p3 hu)
   k360 p1 p4
  have k715:c 36 = 0 → c 10 ≠ 1 → c 36 ≠ 1 → c 52 ≠ 0 → c 42 ≠ 2 → c 45 ≠ 2 → c 63 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k193 hu a0
   k714 p0 a0 a1 a3 a4 a5 a6 a7 a2
  have k716:c 52 ≠ 0 → c 22 ≠ 0 → c 18 ≠ 1 → c 21 = 1 → c 45 ≠ 2 → c 63 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k713 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k61 hu a7 p0)
   let p2:=fun hu=>k238 a3 hu
   let p3:=nn (fun hu=>k90 a0 p2 hu)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k709 hu p4 a0 a2 a4
   let p6:=fun hu=>k670 hu
   let p7:=fun hu=>k298 a3 hu
   let p8:=nn (fun hu=>k41 p6 p7 hu)
   let p9:=fun hu=>k295 p8 hu
   k715 p1 p5 a7 a0 p9 a4 a5 a6
  have k717:c 18 ≠ 1 → c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k672 hu
   let p1:=fun hu=>k711 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k708 hu a1 a2 a3)
   let p3:=nn (fun hu=>k697 hu a2 a3)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k165 p3 hu
   let p6:=nn (fun hu=>k716 hu p1 a0 p2 a1 p4 p5 a2)
   let p7:=fun hu=>k337 hu p6
   let p8:=fun hu=>k670 hu
   let p9:=fun hu=>k298 p2 hu
   let p10:=nn (fun hu=>k41 p8 p9 hu)
   let p11:=fun hu=>k167 p10 hu
   let p12:=nn (fun hu=>k67 p7 hu p11)
   let p13:=fun hu=>k151 hu p12
   let p14:=nn (fun hu=>k32 p0 p13 hu)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k214 hu p6
   let p17:=fun hu=>k238 p2 hu
   let p18:=fun hu=>k684 hu p11 p16 p17
   let p19:=nn (fun hu=>k686 p15 a0 hu p18 a1)
   let p20:=fun hu=>k703 hu p19 p18 p17 p1
   let p21:=nn (fun hu=>k61 hu a2 p20)
   let p22:=fun hu=>k438 hu
   let p23:=fun hu=>k17 p19 hu
   let p24:=fun hu=>k248 p21 hu
   let p25:=fun hu=>k193 hu p21
   let p26:=fun hu=>k295 p10 hu
   let p27:=fun hu=>k710 hu p23 p24 p25 p26 a1
   let p28:=nn (fun hu=>k73 p22 p27 hu)
   let p29:=fun hu=>k360 hu p28
   let p30:=nn (fun hu=>k681 p21 p29 hu)
   let p31:=nn (fun hu=>k29 hu a0 p15)
   let p32:=fun hu=>k187 p31 hu
   let p33:=nn (fun hu=>k58 p32 hu p5)
   let p34:=fun hu=>k362 hu p33
   k701 p30 p34 p4
  have k718:c 45 ≠ 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k717 hu a0 a1 a2)
   let p1:=nn (fun hu=>k708 hu a0 a1 a2)
   let p2:=fun hu=>k400 p1 hu
   let p3:=nn (fun hu=>k685 p0 p2 a0 hu)
   let p4:=fun hu=>k361 hu p3
   let p5:=fun hu=>k672 hu
   let p6:=fun hu=>k196 p0 hu
   let p7:=nn (fun hu=>k32 p5 p6 hu)
   let p8:=fun hu=>k126 p7 hu
   let p9:=nn (fun hu=>k47 p4 hu p8)
   let p10:=fun hu=>k113 p9 hu
   let p11:=nn (fun hu=>k697 hu a1 a2)
   let p12:=fun hu=>k255 p11 hu
   let p13:=nn (fun hu=>k107 hu p10 p12)
   let p14:=fun hu=>k386 hu p13
   let p15:=nn (fun hu=>k99 p14 a2 hu)
   let p16:=fun hu=>k330 hu p15
   let p17:=nn (fun hu=>k61 hu a1 p16)
   let p18:=fun hu=>k274 p17 hu
   let p19:=nn (fun hu=>k698 p0 hu a0 a1 a2)
   let p20:=fun hu=>k356 p19 hu
   let p21:=fun hu=>k209 p0 hu
   let p22:=nn (fun hu=>k75 hu p21 a0)
   let p23:=fun hu=>k188 p0 hu
   let p24:=fun hu=>k235 hu p0
   let p25:=fun hu=>k671 hu
   let p26:=nn (fun hu=>k521 p11 a1 a2 p22 hu p23 p24 p8 p25)
   let p27:=fun hu=>k180 p26 hu
   let p28:=nn (fun hu=>k65 p20 p27 hu)
   let p29:=fun hu=>k152 p7 hu
   let p30:=nn (fun hu=>k522 p28 p24 p29 hu)
   let p31:=fun hu=>k201 hu p30
   let p32:=fun hu=>k270 p11 hu
   let p33:=nn (fun hu=>k38 p31 hu p32)
   let p34:=fun hu=>k371 p33 hu
   let p35:=fun hu=>k375 p28 hu
   k83 p18 p34 p35
  have k719:c 52 = 0 → c 47 ≠ 2 → c 10 ≠ 2 → c 31 ≠ 2 → c 21 ≠ 2 → c 63 ≠ 2 → c 34 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k237 hu a0
   let p2:=nn (fun hu=>k36 p1 hu a4)
   let p3:=fun hu=>k400 p2 hu
   let p4:=nn (fun hu=>k78 hu p3 a1)
   let p5:=fun hu=>k176 hu p4
   let p6:=fun hu=>k670 hu
   let p7:=fun hu=>k298 p2 hu
   let p8:=nn (fun hu=>k41 p6 p7 hu)
   let p9:=fun hu=>k295 p8 hu
   let p10:=nn (fun hu=>k71 p5 hu p9)
   let p11:=fun hu=>k155 p10 hu
   let p12:=nn (fun hu=>k73 p0 p11 hu)
   let p13:=fun hu=>k360 hu p12
   let p14:=fun hu=>k127 hu p4
   let p15:=nn (fun hu=>k58 p14 hu a6)
   let p16:=fun hu=>k362 hu p15
   let p17:=fun hu=>k701 hu p16 a5
   let p18:=fun hu=>k681 hu p13 p17
   let p19:=nn (fun hu=>k61 p18 a7 hu)
   let p20:=fun hu=>k378 hu p19
   let p21:=fun hu=>k214 hu a0
   let p22:=fun hu=>k167 p8 hu
   let p23:=fun hu=>k91 a0 hu
   let p24:=fun hu=>k684 hu p22 p21 p23
   let p25:=fun hu=>k510 hu p20 p21 p24
   let p26:=nn (fun hu=>k16 p25 hu a2)
   let p27:=fun hu=>k272 hu p10
   let p28:=nn (fun hu=>k54 hu p27 a3)
   let p29:=fun hu=>k277 hu p28
   let p30:=fun hu=>k195 hu p19
   let p31:=nn (fun hu=>k51 p29 hu p30)
   k199 p26 p31
  have k720:c 21 = 1 → c 42 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a2)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k670 hu
   let p4:=fun hu=>k298 a0 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k295 p5 hu
   k71 p2 a1 p6
  have k721:c 36 = 2 → c 36 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k672 hu
   let p1:=nn (fun hu=>k718 hu a1 a2)
   let p2:=fun hu=>k406 p1 hu
   let p3:=fun hu=>k247 hu p1
   let p4:=fun hu=>k222 hu p1
   let p5:=nn (fun hu=>k697 hu a1 a2)
   let p6:=fun hu=>k381 p5 hu
   let p7:=fun hu=>k255 p5 hu
   let p8:=fun hu=>k165 p5 hu
   let p9:=fun hu=>k719 hu p2 p3 p4 p6 p7 p8 a1
   let p10:=fun hu=>k330 a0 hu
   let p11:=nn (fun hu=>k99 hu a2 p10)
   let p12:=fun hu=>k190 hu p11
   let p13:=fun hu=>k270 p5 hu
   let p14:=nn (fun hu=>k38 p12 hu p13)
   let p15:=fun hu=>k202 p14 hu
   let p16:=nn (fun hu=>k90 p9 p15 hu)
   let p17:=fun hu=>k339 hu p16
   let p18:=fun hu=>k276 a0 hu
   let p19:=fun hu=>k682 hu p18 p15 p12
   let p20:=fun hu=>k684 hu p17 p19 p15
   let p21:=fun hu=>k703 a0 hu p20 p15 p12
   let p22:=nn (fun hu=>k16 p21 hu p3)
   let p23:=fun hu=>k199 p22 hu
   let p24:=fun hu=>k195 hu a0
   let p25:=nn (fun hu=>k51 hu p23 p24)
   let p26:=fun hu=>k277 p25 hu
   let p27:=nn (fun hu=>k54 p26 hu p4)
   let p28:=fun hu=>k272 p27 hu
   let p29:=fun hu=>k720 hu p28 p2
   let p30:=nn (fun hu=>k36 hu p29 p6)
   let p31:=fun hu=>k399 p30 hu
   let p32:=nn (fun hu=>k78 p31 hu p2)
   let p33:=fun hu=>k128 hu p32
   let p34:=nn (fun hu=>k58 hu p33 p8)
   let p35:=fun hu=>k187 hu p34
   let p36:=fun hu=>k210 hu p1
   let p37:=nn (fun hu=>k29 p35 hu p36)
   let p38:=fun hu=>k196 p37 hu
   let p39:=fun hu=>k361 hu p34
   let p40:=fun hu=>k386 p11 hu
   let p41:=nn (fun hu=>k107 p40 hu p7)
   let p42:=fun hu=>k113 hu p41
   let p43:=nn (fun hu=>k47 p39 p42 hu)
   let p44:=fun hu=>k126 hu p43
   k32 p0 p38 p44
  have k722:c 19 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k32 hu a0 a1)
   let p1:=fun hu=>k428 hu p0
   let p2:=nn (fun hu=>k606 p1 hu)
   k668 p2
  have k723:c 25 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k41 hu a0 a1)
   let p1:=fun hu=>k296 hu p0
   let p2:=nn (fun hu=>k606 p1 hu)
   k668 p2
  have k724:c 43 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k73 hu a0 a1)
   k438 p0
  have k725:c 64 ≠ 1 → c 64 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k108 hu a0 a1)
   let p1:=fun hu=>k331 hu p0
   let p2:=nn (fun hu=>k606 p1 hu)
   k668 p2
  have k726:c 18 = 2 → c 28 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k491 a0 a2 hu a1)
   k672 p0
  have k727:c 39 ≠ 2 → c 21 ≠ 1 → c 52 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k500 a2 a0 a1 hu)
   k670 p0
  have k728:c 18 = 0 → c 47 = 1 → c 52 ≠ 2 → c 36 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k501 a0 a1 a2 a3 hu a4)
   k670 p0
  have k729:c 47 = 1 → c 64 = 2 → c 36 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k502 a0 a3 a2 hu a1
   let p1:=fun hu=>k332 hu a1
   k606 p0 p1
  have k730:c 25 = 2 → c 28 ≠ 2 → c 52 ≠ 2 → c 47 ≠ 1 → c 15 ≠ 2 → c 20 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k506 a0 a4 a6 a3 a2 hu a5 a1
   let p1:=fun hu=>k297 hu a0
   k606 p0 p1
  have k731:c 20 ≠ 2 → c 58 = 1 → c 64 = 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k509 a3 a1 hu a0 a2
   let p1:=fun hu=>k332 hu a2
   k606 p0 p1
  have k732:c 42 ≠ 1 → c 34 ≠ 1 → c 28 ≠ 2 → c 20 ≠ 0 → c 22 ≠ 2 → c 31 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k519 a6 a4 a3 a0 a5 a1 a2 hu)
   k671 p0
  have k733:c 19 = 2 → c 15 = 0 → c 45 = 2 → c 15 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k520 a2 a4 a1 a3 a0 hu
   let p1:=fun hu=>k429 hu a0
   k606 p0 p1
  have k734:c 19 ≠ 2 → c 18 ≠ 0 → c 41 ≠ 0 → c 45 ≠ 2 → c 44 ≠ 0 → c 28 ≠ 0 → c 24 ≠ 0 → c 29 ≠ 0 → c 47 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k611 hu a0 a1 a8 a3 a6 a4 a2 a7 a9 a5
   k669 p0
  have k735:c 34 = 0 → c 28 ≠ 1 → c 24 ≠ 0 → c 49 ≠ 0 → c 44 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 36 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k187 hu a0
   let p1:=fun hu=>k361 hu a0
   let p2:=nn (fun hu=>k673 a0 hu a2 a4 a5 a6 a3 a8 p1 a7)
   let p3:=fun hu=>k210 hu p2
   let p4:=nn (fun hu=>k29 p0 hu p3)
   let p5:=nn (fun hu=>k47 p1 a1 hu)
   let p6:=fun hu=>k126 hu p5
   let p7:=nn (fun hu=>k722 hu p6)
   k196 p4 p7
  have k736:c 36 = 0 → c 52 ≠ 0 → c 31 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 hu a3
   let p1:=nn (fun hu=>k495 a0 p0 a2 hu)
   let p2:=fun hu=>k403 p1 hu
   let p3:=nn (fun hu=>k725 hu p2)
   let p4:=fun hu=>k365 hu p3
   let p5:=fun hu=>k376 hu a0
   let p6:=fun hu=>k274 a0 hu
   let p7:=fun hu=>k248 a0 hu
   let p8:=fun hu=>k223 a0 hu
   let p9:=fun hu=>k193 hu a0
   let p10:=fun hu=>k62 a0 hu
   let p11:=fun hu=>k735 hu p4 p5 p6 p7 p8 p9 p10 a1
   let p12:=fun hu=>k128 hu a3
   let p13:=nn (fun hu=>k58 p11 p12 hu)
   let p14:=fun hu=>k363 hu p13
   let p15:=nn (fun hu=>k47 hu p4 p14)
   let p16:=fun hu=>k112 p15 hu
   let p17:=fun hu=>k165 hu p13
   let p18:=nn (fun hu=>k697 p17 p10 hu)
   let p19:=fun hu=>k387 p18 hu
   let p20:=fun hu=>k119 hu a0
   let p21:=fun hu=>k206 hu p3
   let p22:=nn (fun hu=>k22 p20 p21 hu)
   let p23:=fun hu=>k149 p22 hu
   k107 p16 p19 p23
  have k737:c 18 = 1 → c 49 ≠ 0 → c 41 ≠ 2 → c 36 ≠ 1 → c 52 ≠ 0 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k722 p0 hu)
   let p2:=nn (fun hu=>k497 a0 a5 a1 hu a3 a2)
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k522 p2 p3 hu a4)
   k152 p1 p4
  have k738:c 49 ≠ 0 → c 18 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 1 → c 52 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k79 hu a7
   let p1:=fun hu=>k737 hu a0 a3 a5 a6 p0
   let p2:=nn (fun hu=>k29 hu p1 a1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k405 hu a7
   let p5:=nn (fun hu=>k75 p3 p4 hu)
   let p6:=fun hu=>k247 hu p5
   let p7:=nn (fun hu=>k16 a2 hu p6)
   let p8:=nn (fun hu=>k728 p2 a7 hu a5 a3)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k493 a4 a2 hu a0 p9 a5)
   k289 p7 p10
  have k739:c 18 ≠ 2 → c 10 ≠ 0 → c 22 ≠ 1 → c 41 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 1 → c 52 ≠ 0 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k738 hu a0 a1 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k370 hu p0
   let p2:=nn (fun hu=>k38 p1 a2 hu)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k694 hu p3 a0 a8
   let p5:=fun hu=>k728 hu a7 p3 a5 a3
   let p6:=nn (fun hu=>k29 p5 hu a0)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k23 p4 p7 hu)
   let p9:=fun hu=>k373 hu p0
   let p10:=nn (fun hu=>k90 a6 hu p3)
   let p11:=fun hu=>k215 hu p10
   let p12:=nn (fun hu=>k65 p9 p11 hu)
   k358 p8 p12
  have k740:c 36 ≠ 1 → c 36 ≠ 0 → c 52 ≠ 0 → c 29 ≠ 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k61 a1 a0 hu)
   let p1:=fun hu=>k195 hu p0
   let p2:=nn (fun hu=>k51 hu a3 p1)
   let p3:=fun hu=>k198 hu p2
   let p4:=nn (fun hu=>k721 p0 a0 hu)
   let p5:=fun hu=>k191 hu p4
   let p6:=fun hu=>k224 p0 hu
   let p7:=nn (fun hu=>k739 hu p3 p5 p6 p1 a0 a2 a4 a5)
   let p8:=fun hu=>k128 hu a4
   let p9:=nn (fun hu=>k726 p7 hu p8)
   let p10:=fun hu=>k50 hu p9
   let p11:=fun hu=>k114 p9 hu
   let p12:=fun hu=>k701 hu p10 p11
   let p13:=fun hu=>k121 hu p0
   let p14:=nn (fun hu=>k22 hu p12 p13)
   let p15:=fun hu=>k387 p4 hu
   let p16:=nn (fun hu=>k107 hu p15 p11)
   k147 p14 p16
  have k741:c 38 ≠ 2 → c 10 ≠ 0 → c 39 ≠ 1 → c 15 ≠ 2 → c 45 ≠ 2 → c 18 ≠ 1 → c 24 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k608 hu a0 a2 a7
   let p1:=fun hu=>k702 hu a5 p0 a4
   let p2:=nn (fun hu=>k16 a1 p1 hu)
   let p3:=fun hu=>k213 p2 hu
   let p4:=nn (fun hu=>k40 hu a6 p3)
   let p5:=nn (fun hu=>k23 p0 hu a3)
   let p6:=fun hu=>k357 p5 hu
   let p7:=nn (fun hu=>k65 hu p6 a0)
   k179 p4 p7
  have k742:c 22 = 2 → c 20 ≠ 0 → c 63 ≠ 2 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=nn (fun hu=>k99 hu a3 p0)
   let p2:=fun hu=>k386 p1 hu
   let p3:=fun hu=>k270 hu a0
   let p4:=nn (fun hu=>k33 a1 hu p3)
   let p5:=fun hu=>k254 p4 hu
   k107 p2 p5 a2
  have k743:c 18 = 2 → c 24 ≠ 1 → c 58 ≠ 1 → c 49 ≠ 1 → c 52 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 hu a5
   let p1:=fun hu=>k210 a0 hu
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k245 hu p2
   let p4:=fun hu=>k197 a0 hu
   let p5:=nn (fun hu=>k722 hu p4)
   let p6:=fun hu=>k151 p5 hu
   let p7:=fun hu=>k236 hu a0
   let p8:=fun hu=>k31 hu a0
   let p9:=nn (fun hu=>k741 hu p3 p6 p7 p1 p8 a1 a4)
   let p10:=fun hu=>k375 p9 hu
   let p11:=nn (fun hu=>k83 hu a3 p10)
   let p12:=fun hu=>k370 hu p11
   let p13:=fun hu=>k216 p9 hu
   let p14:=nn (fun hu=>k90 a4 hu p13)
   let p15:=fun hu=>k202 hu p14
   let p16:=fun hu=>k128 hu a5
   let p17:=fun hu=>k189 a0 hu
   let p18:=nn (fun hu=>k58 hu p16 p17)
   let p19:=fun hu=>k163 hu p18
   let p20:=nn (fun hu=>k726 a0 hu p16)
   let p21:=fun hu=>k114 p20 hu
   let p22:=fun hu=>k742 hu p19 p21 a2
   k38 p12 p15 p22
  have k744:c 28 = 2 → c 18 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 a0 hu
   let p1:=nn (fun hu=>k58 hu a2 p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k126 hu a0
   let p4:=nn (fun hu=>k722 hu p3)
   let p5:=fun hu=>k196 hu p4
   k29 p2 p5 a1
  have k745:c 22 = 2 → c 38 ≠ 2 → c 49 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k372 a0 hu
   let p1:=nn (fun hu=>k83 hu a2 p0)
   let p2:=fun hu=>k373 hu p1
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k90 a3 hu p3)
   let p5:=fun hu=>k215 hu p4
   k65 p2 p5 a1
  have k746:c 22 ≠ 2 → c 22 ≠ 1 → c 28 ≠ 2 → c 36 ≠ 2 → c 31 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k177 hu a5
   let p1:=fun hu=>k128 hu a5
   let p2:=nn (fun hu=>k38 hu a1 a0)
   let p3:=fun hu=>k268 hu p2
   k732 p0 p1 a2 p3 a0 a4 a3
  have k747:c 22 = 2 → c 18 ≠ 2 → c 24 ≠ 1 → c 49 ≠ 1 → c 52 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=fun hu=>k694 hu p0 a1 a6
   let p2:=nn (fun hu=>k745 a0 hu a3 a4)
   let p3:=fun hu=>k358 hu p2
   let p4:=nn (fun hu=>k23 p1 hu p3)
   let p5:=fun hu=>k235 p4 hu
   let p6:=nn (fun hu=>k29 hu p5 a1)
   let p7:=fun hu=>k208 p6 hu
   let p8:=fun hu=>k181 hu p2
   let p9:=nn (fun hu=>k40 hu a2 p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=fun hu=>k289 hu p4
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k247 p12 hu
   k75 p7 a5 p13
  have k748:c 52 ≠ 0 → c 31 = 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 hu a2
   let p1:=fun hu=>k128 hu a2
   let p2:=fun hu=>k55 a1 hu
   let p3:=fun hu=>k736 hu a0 p2 a2
   let p4:=fun hu=>k278 hu a1
   let p5:=nn (fun hu=>k740 hu p3 a0 p4 a2 a3)
   let p6:=fun hu=>k377 hu p5
   let p7:=fun hu=>k329 p5 hu
   let p8:=fun hu=>k275 p5 hu
   let p9:=fun hu=>k743 hu p6 p7 p8 a0 a2
   let p10:=fun hu=>k744 hu p9 p1
   let p11:=fun hu=>k221 a1 hu
   let p12:=fun hu=>k747 hu p9 p6 p8 a0 p11 a3
   let p13:=fun hu=>k63 p5 hu
   let p14:=nn (fun hu=>k732 p0 p1 p10 hu p12 p2 p13)
   let p15:=fun hu=>k379 p14 hu
   let p16:=nn (fun hu=>k36 p15 a3 hu)
   let p17:=nn (fun hu=>k746 p12 hu p10 p13 p2 a2)
   let p18:=fun hu=>k202 p17 hu
   let p19:=nn (fun hu=>k90 a0 p18 hu)
   k239 p16 p19
  have k749:c 34 ≠ 0 → c 24 ≠ 1 → c 52 = 0 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k92 a2 hu
   let p1:=fun hu=>k128 hu a3
   let p2:=nn (fun hu=>k58 a0 p1 hu)
   let p3:=fun hu=>k189 hu p2
   let p4:=fun hu=>k694 hu p0 p3 a4
   let p5:=nn (fun hu=>k727 hu a4 a2)
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k23 p4 hu p6)
   let p8:=fun hu=>k289 hu p7
   let p9:=fun hu=>k91 a2 hu
   let p10:=fun hu=>k237 hu a2
   let p11:=nn (fun hu=>k690 a3 p9 hu p10 a0)
   let p12:=fun hu=>k247 hu p11
   let p13:=nn (fun hu=>k16 hu p8 p12)
   let p14:=fun hu=>k211 p13 hu
   let p15:=fun hu=>k214 hu a2
   let p16:=fun hu=>k357 p7 hu
   let p17:=nn (fun hu=>k65 p15 p16 hu)
   let p18:=fun hu=>k181 hu p17
   k40 p14 a1 p18
  have k750:c 36 = 1 → c 52 = 0 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a1
   let p1:=fun hu=>k377 hu a0
   let p2:=nn (fun hu=>k749 hu p1 a1 a2 a3)
   let p3:=fun hu=>k163 hu p2
   let p4:=fun hu=>k237 hu a1
   let p5:=nn (fun hu=>k36 p4 a3 hu)
   let p6:=fun hu=>k381 hu p5
   let p7:=nn (fun hu=>k33 p3 hu p6)
   let p8:=fun hu=>k269 p7 hu
   let p9:=nn (fun hu=>k38 p0 p8 hu)
   let p10:=fun hu=>k361 hu p2
   let p11:=nn (fun hu=>k727 hu a3 a1)
   let p12:=fun hu=>k152 hu p11
   let p13:=nn (fun hu=>k722 hu p12)
   let p14:=fun hu=>k125 p13 hu
   let p15:=nn (fun hu=>k47 p10 p14 hu)
   let p16:=fun hu=>k114 p15 hu
   let p17:=fun hu=>k329 a0 hu
   k742 p9 p3 p16 p17
  have k751:c 36 = 2 → c 63 ≠ 1 → c 36 ≠ 1 → c 18 ≠ 1 → c 52 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k729 a5 hu a2 a4
   let p1:=nn (fun hu=>k725 hu p0)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=nn (fun hu=>k22 hu p2 p3)
   let p5:=fun hu=>k224 a0 hu
   let p6:=fun hu=>k728 hu a5 a4 a2 p5
   let p7:=nn (fun hu=>k29 p6 a3 hu)
   let p8:=fun hu=>k128 hu a5
   let p9:=nn (fun hu=>k726 p7 hu p8)
   let p10:=fun hu=>k114 p9 hu
   let p11:=nn (fun hu=>k107 hu a1 p10)
   k147 p4 p11
  have k752:c 31 = 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k748 hu a0 a1 a2)
   let p1:=fun hu=>k237 hu p0
   let p2:=nn (fun hu=>k36 p1 a2 hu)
   let p3:=fun hu=>k381 hu p2
   let p4:=fun hu=>k750 hu p0 a1 a2
   let p5:=nn (fun hu=>k697 p3 p4 hu)
   let p6:=fun hu=>k387 p5 hu
   let p7:=nn (fun hu=>k727 hu a2 p0)
   let p8:=fun hu=>k152 hu p7
   let p9:=nn (fun hu=>k722 hu p8)
   let p10:=fun hu=>k196 hu p9
   let p11:=fun hu=>k92 p0 hu
   let p12:=fun hu=>k751 hu p6 p4 p10 p11 a1
   let p13:=nn (fun hu=>k61 hu p4 p12)
   let p14:=fun hu=>k119 hu p13
   let p15:=fun hu=>k729 a1 hu p4 p11
   let p16:=nn (fun hu=>k725 hu p15)
   let p17:=fun hu=>k206 hu p16
   let p18:=nn (fun hu=>k22 p14 p17 hu)
   let p19:=fun hu=>k149 p18 hu
   let p20:=nn (fun hu=>k107 hu p6 p19)
   let p21:=fun hu=>k112 hu p20
   let p22:=fun hu=>k125 p9 hu
   let p23:=nn (fun hu=>k47 p21 p22 hu)
   let p24:=fun hu=>k128 hu a1
   let p25:=nn (fun hu=>k744 p23 hu p24)
   let p26:=fun hu=>k248 p13 hu
   let p27:=fun hu=>k185 a0 hu
   let p28:=nn (fun hu=>k74 p26 p27 hu)
   let p29:=fun hu=>k324 hu p28
   let p30:=nn (fun hu=>k724 hu p29)
   let p31:=fun hu=>k193 hu p13
   let p32:=fun hu=>k376 hu p13
   let p33:=fun hu=>k214 hu p0
   let p34:=fun hu=>k274 p13 hu
   let p35:=fun hu=>k201 hu p0
   let p36:=fun hu=>k191 hu p5
   let p37:=nn (fun hu=>k38 p35 p36 hu)
   let p38:=fun hu=>k372 p37 hu
   let p39:=nn (fun hu=>k83 p34 hu p38)
   let p40:=fun hu=>k374 hu p39
   let p41:=nn (fun hu=>k65 p33 p40 hu)
   let p42:=fun hu=>k181 hu p41
   let p43:=nn (fun hu=>k40 p32 hu p42)
   let p44:=fun hu=>k212 hu p43
   let p45:=fun hu=>k79 hu a1
   let p46:=nn (fun hu=>k700 p30 p26 p31 p44 p45 hu)
   k210 p25 p46
  have k753:c 52 = 0 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k36 p0 a2 hu)
   let p2:=fun hu=>k381 hu p1
   let p3:=fun hu=>k750 hu a0 a1 a2
   let p4:=nn (fun hu=>k697 p2 p3 hu)
   let p5:=fun hu=>k387 p4 hu
   let p6:=nn (fun hu=>k727 hu a2 a0)
   let p7:=fun hu=>k152 hu p6
   let p8:=nn (fun hu=>k722 hu p7)
   let p9:=fun hu=>k196 hu p8
   let p10:=fun hu=>k92 a0 hu
   let p11:=fun hu=>k751 hu p5 p3 p9 p10 a1
   let p12:=nn (fun hu=>k61 hu p3 p11)
   let p13:=fun hu=>k119 hu p12
   let p14:=fun hu=>k729 a1 hu p3 p10
   let p15:=nn (fun hu=>k725 hu p14)
   let p16:=fun hu=>k206 hu p15
   let p17:=nn (fun hu=>k22 p13 p16 hu)
   let p18:=fun hu=>k149 p17 hu
   let p19:=nn (fun hu=>k107 hu p5 p18)
   let p20:=fun hu=>k112 hu p19
   let p21:=fun hu=>k125 p8 hu
   let p22:=nn (fun hu=>k47 p20 p21 hu)
   let p23:=fun hu=>k128 hu a1
   let p24:=nn (fun hu=>k744 p22 hu p23)
   let p25:=nn (fun hu=>k681 p12 hu p16)
   let p26:=fun hu=>k360 p25 hu
   let p27:=nn (fun hu=>k724 hu p26)
   let p28:=fun hu=>k248 p12 hu
   let p29:=fun hu=>k193 hu p12
   let p30:=fun hu=>k376 hu p12
   let p31:=fun hu=>k214 hu a0
   let p32:=fun hu=>k274 p12 hu
   let p33:=fun hu=>k201 hu a0
   let p34:=fun hu=>k191 hu p4
   let p35:=nn (fun hu=>k38 p33 p34 hu)
   let p36:=fun hu=>k372 p35 hu
   let p37:=nn (fun hu=>k83 p32 hu p36)
   let p38:=fun hu=>k374 hu p37
   let p39:=nn (fun hu=>k65 p31 p38 hu)
   let p40:=fun hu=>k181 hu p39
   let p41:=nn (fun hu=>k40 p30 hu p40)
   let p42:=fun hu=>k212 hu p41
   let p43:=fun hu=>k79 hu a1
   let p44:=nn (fun hu=>k700 p27 p28 p29 p42 p43 hu)
   k210 p24 p44
  have k754:c 28 = 2 → c 36 ≠ 1 → c 52 ≠ 0 → c 34 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 a0 hu
   let p1:=nn (fun hu=>k58 hu a3 p0)
   let p2:=nn (fun hu=>k744 a0 hu a3)
   let p3:=fun hu=>k210 p2 hu
   let p4:=nn (fun hu=>k718 p3 a1 hu)
   let p5:=fun hu=>k387 p4 hu
   let p6:=fun hu=>k114 a0 hu
   let p7:=nn (fun hu=>k107 hu p5 p6)
   let p8:=fun hu=>k147 hu p7
   let p9:=fun hu=>k50 hu a0
   let p10:=fun hu=>k701 hu p9 p6
   let p11:=nn (fun hu=>k22 p8 p10 hu)
   let p12:=fun hu=>k121 p11 hu
   let p13:=nn (fun hu=>k61 hu a1 p12)
   let p14:=fun hu=>k376 hu p13
   let p15:=fun hu=>k248 p13 hu
   let p16:=fun hu=>k223 p13 hu
   let p17:=fun hu=>k193 hu p13
   let p18:=fun hu=>k274 p13 hu
   let p19:=fun hu=>k49 hu a0
   k673 p1 p3 p14 p15 p16 p17 p18 a2 p19 a1
  have k755:c 64 = 2 → c 58 = 1 → c 36 ≠ 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k128 hu a3
   let p1:=nn (fun hu=>k731 hu a1 a0 a4)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k177 hu a3
   let p6:=fun hu=>k191 hu a1
   let p7:=nn (fun hu=>k729 a3 a0 a2 hu)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k38 hu p6 p8)
   let p10:=fun hu=>k370 p9 hu
   let p11:=fun hu=>k216 hu p7
   let p12:=fun hu=>k403 hu a0
   let p13:=fun hu=>k496 p5 hu p10 p11 a2 p12
   let p14:=fun hu=>k366 hu a0
   let p15:=fun hu=>k726 hu p14 p0
   k29 p4 p13 p15
  have k756:c 58 = 1 → c 36 ≠ 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k753 hu a2 a3
   let p1:=fun hu=>k128 hu a2
   let p2:=fun hu=>k79 hu a2
   let p3:=fun hu=>k754 hu a1 p0 p1 p2
   let p4:=fun hu=>k726 hu p3 p1
   let p5:=fun hu=>k191 hu a0
   let p6:=fun hu=>k755 hu a0 a1 a2 a3
   let p7:=nn (fun hu=>k725 hu p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k365 hu p7
   let p10:=nn (fun hu=>k47 hu p9 p3)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k387 a0 hu
   let p13:=nn (fun hu=>k107 p11 p12 hu)
   let p14:=fun hu=>k149 hu p13
   let p15:=nn (fun hu=>k22 hu p8 p14)
   let p16:=fun hu=>k119 p15 hu
   let p17:=nn (fun hu=>k61 p16 a1 hu)
   let p18:=fun hu=>k224 p17 hu
   let p19:=nn (fun hu=>k740 a1 p16 p0 hu a2 a3)
   let p20:=fun hu=>k52 p19 hu
   let p21:=nn (fun hu=>k739 p4 hu p5 p18 p20 a1 p0 a2 a3)
   let p22:=fun hu=>k245 p21 hu
   let p23:=fun hu=>k405 hu a2
   let p24:=fun hu=>k250 p17 hu
   let p25:=fun hu=>k177 hu a2
   let p26:=fun hu=>k499 hu p24 p25
   let p27:=fun hu=>k752 hu a2 a3
   let p28:=nn (fun hu=>k54 p26 p27 hu)
   let p29:=fun hu=>k222 p28 hu
   k75 p22 p23 p29
  have k757:c 36 ≠ 1 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k177 hu a1
   let p1:=fun hu=>k128 hu a1
   let p2:=fun hu=>k753 hu a1 a2
   let p3:=fun hu=>k79 hu a1
   let p4:=fun hu=>k754 hu a0 p2 p1 p3
   let p5:=fun hu=>k756 hu a0 a1 a2
   let p6:=nn (fun hu=>k697 hu a0 p5)
   let p7:=fun hu=>k35 hu p6
   let p8:=fun hu=>k270 p6 hu
   let p9:=nn (fun hu=>k718 hu a0 p5)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k721 hu a0 p5
   k732 p0 p1 p4 p7 p8 p10 p11
  have k758:c 31 ≠ 2 → c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k177 hu a1
   let p1:=fun hu=>k128 hu a1
   let p2:=nn (fun hu=>k757 hu a1 a2)
   let p3:=fun hu=>k377 hu p2
   let p4:=fun hu=>k329 p2 hu
   let p5:=fun hu=>k275 p2 hu
   let p6:=fun hu=>k753 hu a1 a2
   let p7:=fun hu=>k743 hu p3 p4 p5 p6 a1
   let p8:=fun hu=>k744 hu p7 p1
   let p9:=fun hu=>k405 hu a1
   let p10:=fun hu=>k747 hu p7 p3 p5 p6 p9 a2
   let p11:=fun hu=>k63 p2 hu
   let p12:=nn (fun hu=>k732 p0 p1 p8 hu p10 a0 p11)
   let p13:=fun hu=>k379 p12 hu
   let p14:=nn (fun hu=>k36 p13 a2 hu)
   let p15:=nn (fun hu=>k746 p10 hu p8 p11 a0 a1)
   let p16:=fun hu=>k202 p15 hu
   let p17:=nn (fun hu=>k90 p6 p16 hu)
   k239 p14 p17
  have k759:c 20 = 0 → c 45 ≠ 2 → c 22 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k379 a0 hu
   let p3:=fun hu=>k163 a0 hu
   let p4:=nn (fun hu=>k690 a3 hu a1 p2 p3)
   k202 p1 p4
  have k760:c 20 = 2 → c 28 ≠ 2 → c 14 ≠ 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k58 hu a3 p0)
   let p2:=fun hu=>k361 hu p1
   let p3:=nn (fun hu=>k47 p2 hu a1)
   let p4:=fun hu=>k113 p3 hu
   let p5:=fun hu=>k255 a0 hu
   let p6:=nn (fun hu=>k107 hu p4 p5)
   let p7:=fun hu=>k147 hu p6
   let p8:=fun hu=>k365 p3 hu
   let p9:=nn (fun hu=>k725 p8 hu)
   let p10:=fun hu=>k207 hu p9
   k22 p7 a2 p10
  have k761:c 47 = 1 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k758 hu a0 a1)
   let p1:=fun hu=>k222 p0 hu
   let p2:=nn (fun hu=>k757 hu a0 a1)
   let p3:=fun hu=>k377 hu p2
   let p4:=fun hu=>k329 p2 hu
   let p5:=fun hu=>k275 p2 hu
   let p6:=fun hu=>k753 hu a0 a1
   let p7:=fun hu=>k743 hu p3 p4 p5 p6 a0
   let p8:=fun hu=>k405 hu a0
   let p9:=fun hu=>k747 hu p7 p3 p5 p6 p8 a1
   let p10:=fun hu=>k759 hu p1 p9 a0
   let p11:=fun hu=>k128 hu a0
   let p12:=fun hu=>k744 hu p7 p11
   let p13:=fun hu=>k120 hu p2
   let p14:=fun hu=>k760 hu p12 p13 p11
   let p15:=nn (fun hu=>k33 p10 hu p14)
   let p16:=nn (fun hu=>k517 p15 hu p4 p9)
   let p17:=fun hu=>k112 hu p16
   let p18:=nn (fun hu=>k47 p17 hu p12)
   let p19:=fun hu=>k365 p18 hu
   let p20:=fun hu=>k147 hu p16
   let p21:=nn (fun hu=>k22 p20 p13 hu)
   let p22:=fun hu=>k207 p21 hu
   k725 p19 p22
  have k762:c 52 ≠ 0 → c 22 = 2 → c 36 = 1 → c 34 ≠ 1 → c 28 ≠ 2 → c 18 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k761 hu a6
   let p1:=fun hu=>k377 hu a2
   let p2:=fun hu=>k275 a2 hu
   let p3:=nn (fun hu=>k747 a1 a5 p1 p2 a0 hu a6)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k29 hu p4 a5)
   let p6:=fun hu=>k187 p5 hu
   let p7:=nn (fun hu=>k58 p6 a3 hu)
   let p8:=fun hu=>k129 p7 hu
   let p9:=nn (fun hu=>k78 hu p0 p8)
   let p10:=fun hu=>k194 hu a2
   let p11:=nn (fun hu=>k745 a1 hu p2 a0)
   let p12:=fun hu=>k181 hu p11
   let p13:=nn (fun hu=>k40 hu p1 p12)
   let p14:=fun hu=>k211 hu p13
   let p15:=fun hu=>k246 hu p3
   let p16:=nn (fun hu=>k16 p14 p15 hu)
   let p17:=fun hu=>k200 p16 hu
   let p18:=nn (fun hu=>k51 hu p10 p17)
   let p19:=fun hu=>k277 p18 hu
   let p20:=fun hu=>k203 a1 hu
   let p21:=fun hu=>k358 hu p11
   let p22:=fun hu=>k270 hu a1
   let p23:=fun hu=>k730 hu a4 p20 p0 p21 p22 a6
   let p24:=nn (fun hu=>k723 hu p23)
   let p25:=fun hu=>k294 p24 hu
   let p26:=fun hu=>k76 p3 hu
   k688 p9 p19 p25 p26
  have k763:c 22 = 2 → c 36 = 1 → c 34 ≠ 1 → c 28 ≠ 2 → c 18 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 hu a1
   let p1:=fun hu=>k377 hu a1
   let p2:=nn (fun hu=>k762 hu a0 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k214 hu p2
   let p4:=fun hu=>k203 a0 hu
   let p5:=fun hu=>k694 hu p4 a4 a5
   let p6:=nn (fun hu=>k727 hu a5 p2)
   let p7:=fun hu=>k394 hu p6
   let p8:=nn (fun hu=>k23 p5 hu p7)
   let p9:=fun hu=>k357 p8 hu
   let p10:=nn (fun hu=>k65 p3 p9 hu)
   let p11:=fun hu=>k181 hu p10
   let p12:=nn (fun hu=>k40 hu p1 p11)
   let p13:=fun hu=>k211 hu p12
   let p14:=fun hu=>k289 hu p8
   let p15:=nn (fun hu=>k16 p13 p14 hu)
   let p16:=fun hu=>k200 p15 hu
   let p17:=nn (fun hu=>k51 hu p0 p16)
   let p18:=fun hu=>k761 hu a5
   let p19:=fun hu=>k237 hu p2
   let p20:=nn (fun hu=>k36 p19 a5 hu)
   let p21:=fun hu=>k401 p20 hu
   let p22:=nn (fun hu=>k78 hu p18 p21)
   let p23:=fun hu=>k675 hu p21 a5
   let p24:=fun hu=>k247 p15 hu
   let p25:=nn (fun hu=>k688 p22 hu p23 p24)
   k277 p17 p25
  have k764:c 36 = 1 → c 34 ≠ 1 → c 28 ≠ 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k120 hu a0
   let p1:=fun hu=>k760 hu a2 p0 a1
   let p2:=nn (fun hu=>k33 a4 hu p1)
   let p3:=fun hu=>k329 a0 hu
   let p4:=fun hu=>k763 hu a0 a1 a2 a3 a5
   let p5:=nn (fun hu=>k517 p2 hu p3 p4)
   let p6:=fun hu=>k112 hu p5
   let p7:=nn (fun hu=>k47 p6 hu a2)
   let p8:=fun hu=>k365 p7 hu
   let p9:=fun hu=>k147 hu p5
   let p10:=nn (fun hu=>k22 p9 p0 hu)
   let p11:=fun hu=>k207 p10 hu
   k725 p8 p11
  have k765:c 20 ≠ 2 → c 64 = 2 → c 36 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k697 a0 a2 hu)
   k731 a0 p0 a1 a3
  have k766:c 28 = 1 → c 36 ≠ 1 → c 34 ≠ 1 → c 18 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k722 p0 hu)
   let p2:=fun hu=>k365 a0 hu
   let p3:=nn (fun hu=>k725 p2 hu)
   let p4:=nn (fun hu=>k765 hu p3 a1 a4)
   let p5:=fun hu=>k165 p4 hu
   let p6:=nn (fun hu=>k58 hu a2 p5)
   let p7:=fun hu=>k187 hu p6
   let p8:=fun hu=>k127 p6 hu
   let p9:=fun hu=>k761 hu a4
   let p10:=nn (fun hu=>k78 p8 p9 hu)
   let p11:=fun hu=>k406 hu p10
   let p12:=fun hu=>k152 p1 hu
   let p13:=fun hu=>k727 p12 a4 hu
   let p14:=fun hu=>k48 hu a0
   let p15:=nn (fun hu=>k607 p1 p7 p11 hu p13 p14 a1)
   let p16:=fun hu=>k370 hu p15
   let p17:=nn (fun hu=>k718 p11 a1 hu)
   let p18:=fun hu=>k191 hu p17
   let p19:=fun hu=>k270 p4 hu
   k38 p16 p18 p19
  have k767:c 34 ≠ 1 → c 28 ≠ 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k764 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k766 hu p0 a0 a2 a4
   let p2:=nn (fun hu=>k47 hu p1 a1)
   let p3:=fun hu=>k361 p2 hu
   let p4:=nn (fun hu=>k58 p3 a0 hu)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k697 p5 p0 hu)
   let p7:=fun hu=>k731 p5 p6 hu a4
   let p8:=nn (fun hu=>k725 hu p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k112 p2 hu
   let p11:=nn (fun hu=>k33 a3 hu p5)
   let p12:=fun hu=>k254 p11 hu
   let p13:=nn (fun hu=>k107 p10 p12 hu)
   let p14:=fun hu=>k149 hu p13
   let p15:=nn (fun hu=>k22 hu p9 p14)
   let p16:=fun hu=>k119 p15 hu
   let p17:=nn (fun hu=>k61 p16 p0 hu)
   let p18:=fun hu=>k195 hu p17
   let p19:=fun hu=>k250 p17 hu
   let p20:=fun hu=>k129 p4 hu
   let p21:=fun hu=>k675 hu p20 a4
   let p22:=fun hu=>k499 hu p19 p21
   let p23:=fun hu=>k761 hu a4
   let p24:=nn (fun hu=>k78 hu p23 p20)
   let p25:=fun hu=>k176 hu p24
   let p26:=nn (fun hu=>k71 p25 p21 hu)
   let p27:=fun hu=>k273 hu p26
   let p28:=nn (fun hu=>k54 p22 hu p27)
   let p29:=fun hu=>k278 hu p28
   let p30:=nn (fun hu=>k51 hu p29 p18)
   let p31:=fun hu=>k198 hu p30
   let p32:=nn (fun hu=>k688 p24 p22 p21 hu)
   let p33:=fun hu=>k247 hu p32
   let p34:=nn (fun hu=>k16 p31 hu p33)
   let p35:=fun hu=>k289 p34 hu
   let p36:=fun hu=>k492 hu p18 p31 p35 p0
   let p37:=fun hu=>k399 hu p24
   let p38:=nn (fun hu=>k36 p37 a4 hu)
   let p39:=fun hu=>k239 p38 hu
   let p40:=fun hu=>k694 hu p39 a2 a4
   let p41:=nn (fun hu=>k23 p40 p35 hu)
   let p42:=fun hu=>k358 p41 hu
   let p43:=nn (fun hu=>k65 p36 hu p42)
   let p44:=fun hu=>k394 p41 hu
   let p45:=fun hu=>k727 p44 a4 hu
   let p46:=nn (fun hu=>k90 p45 hu p39)
   k215 p43 p46
  have k768:c 10 ≠ 0 → c 39 ≠ 2 → c 24 ≠ 1 → c 49 ≠ 1 → c 45 ≠ 2 → c 52 ≠ 0 → c 22 ≠ 2 → c 18 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k686 a8 a7 a0 hu a4)
   let p1:=fun hu=>k393 p0 hu
   let p2:=fun hu=>k26 p0 hu
   let p3:=nn (fun hu=>k741 hu a0 p1 p2 a4 a7 a2 a5)
   let p4:=fun hu=>k375 p3 hu
   let p5:=nn (fun hu=>k83 hu a3 p4)
   let p6:=fun hu=>k370 hu p5
   let p7:=fun hu=>k66 hu p3
   let p8:=nn (fun hu=>k684 p0 a1 p7 hu)
   let p9:=fun hu=>k202 hu p8
   k38 p6 p9 a6
  have k769:c 31 ≠ 2 → c 44 ≠ 1 → c 45 = 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k610 a2 a0 hu a3)
   let p1:=fun hu=>k155 p0 hu
   let p2:=nn (fun hu=>k724 p1 hu)
   let p3:=fun hu=>k221 hu a2
   let p4:=nn (fun hu=>k54 hu p3 a0)
   let p5:=fun hu=>k184 p4 hu
   let p6:=nn (fun hu=>k74 p5 a1 hu)
   k324 p2 p6
  have k770:c 28 ≠ 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k767 hu a0 a1 a2 a3)
   let p1:=fun hu=>k164 hu p0
   let p2:=nn (fun hu=>k33 a2 p1 hu)
   let p3:=fun hu=>k381 p2 hu
   let p4:=nn (fun hu=>k36 hu a3 p3)
   let p5:=fun hu=>k237 p4 hu
   let p6:=fun hu=>k399 p4 hu
   let p7:=fun hu=>k761 hu a3
   let p8:=nn (fun hu=>k78 p6 p7 hu)
   let p9:=fun hu=>k406 hu p8
   let p10:=fun hu=>k362 hu p0
   let p11:=nn (fun hu=>k47 hu p10 a0)
   let p12:=fun hu=>k112 p11 hu
   let p13:=fun hu=>k255 p2 hu
   let p14:=nn (fun hu=>k107 p12 hu p13)
   let p15:=fun hu=>k387 hu p14
   let p16:=nn (fun hu=>k718 p9 hu p15)
   let p17:=fun hu=>k194 hu p16
   let p18:=fun hu=>k249 p16 hu
   let p19:=fun hu=>k188 hu p0
   let p20:=nn (fun hu=>k29 hu p19 a1)
   let p21:=fun hu=>k208 p20 hu
   let p22:=nn (fun hu=>k75 p21 hu p9)
   let p23:=nn (fun hu=>k769 hu p18 p22 p6)
   let p24:=fun hu=>k279 hu p23
   let p25:=nn (fun hu=>k51 hu p17 p24)
   let p26:=fun hu=>k198 hu p25
   let p27:=fun hu=>k377 hu p16
   let p28:=fun hu=>k275 p16 hu
   let p29:=fun hu=>k270 p2 hu
   let p30:=nn (fun hu=>k768 p26 hu p27 p28 p9 p5 p29 p19 a1)
   let p31:=fun hu=>k339 p30 hu
   let p32:=nn (fun hu=>k90 p5 hu p31)
   let p33:=fun hu=>k202 hu p32
   let p34:=nn (fun hu=>k38 hu p33 p29)
   let p35:=fun hu=>k68 hu p30
   let p36:=nn (fun hu=>k686 a1 p19 p26 hu p9)
   let p37:=fun hu=>k26 p36 hu
   let p38:=nn (fun hu=>k741 hu p26 p35 p37 p9 p19 p27 p5)
   let p39:=fun hu=>k375 p38 hu
   let p40:=nn (fun hu=>k83 hu p28 p39)
   k370 p34 p40
  have k771:c 36 = 1 → c 45 ≠ 2 → c 47 ≠ 0 → c 52 ≠ 0 → c 22 ≠ 2 → c 39 ≠ 1 → c 18 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k194 hu a0
   let p1:=fun hu=>k249 a0 hu
   let p2:=nn (fun hu=>k29 hu a6 a7)
   let p3:=fun hu=>k208 p2 hu
   let p4:=nn (fun hu=>k75 p3 hu a1)
   let p5:=nn (fun hu=>k769 hu p1 p4 a2)
   let p6:=fun hu=>k279 hu p5
   let p7:=nn (fun hu=>k51 hu p0 p6)
   let p8:=fun hu=>k198 hu p7
   let p9:=fun hu=>k377 hu a0
   let p10:=fun hu=>k275 a0 hu
   let p11:=nn (fun hu=>k768 p8 hu p9 p10 a1 a3 a4 a6 a7)
   let p12:=fun hu=>k339 p11 hu
   let p13:=nn (fun hu=>k90 a3 hu p12)
   let p14:=fun hu=>k202 hu p13
   let p15:=nn (fun hu=>k38 hu p14 a4)
   let p16:=nn (fun hu=>k686 a7 a6 p8 hu a1)
   let p17:=fun hu=>k26 p16 hu
   let p18:=nn (fun hu=>k741 hu p8 a5 p17 a1 a6 p9 a3)
   let p19:=fun hu=>k375 p18 hu
   let p20:=nn (fun hu=>k83 hu p10 p19)
   k370 p15 p20
  have k772:c 18 ≠ 2 → c 20 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k770 hu a0 a1 a2)
   let p1:=fun hu=>k50 hu p0
   let p2:=fun hu=>k114 p0 hu
   let p3:=fun hu=>k701 hu p1 p2
   let p4:=nn (fun hu=>k744 p0 a0 hu)
   let p5:=fun hu=>k188 hu p4
   let p6:=nn (fun hu=>k29 hu p5 a0)
   let p7:=fun hu=>k234 hu p6
   let p8:=fun hu=>k164 hu p4
   let p9:=nn (fun hu=>k33 a1 p8 hu)
   let p10:=fun hu=>k381 p9 hu
   let p11:=nn (fun hu=>k36 hu a2 p10)
   let p12:=fun hu=>k399 p11 hu
   let p13:=fun hu=>k761 hu a2
   let p14:=nn (fun hu=>k78 p12 p13 hu)
   let p15:=fun hu=>k406 hu p14
   let p16:=fun hu=>k702 hu p5 p7 p15
   let p17:=fun hu=>k237 p11 hu
   let p18:=fun hu=>k270 p9 hu
   let p19:=fun hu=>k126 hu p0
   let p20:=nn (fun hu=>k722 hu p19)
   let p21:=fun hu=>k151 p20 hu
   let p22:=fun hu=>k771 hu p15 p12 p17 p18 p21 p5 a0
   let p23:=fun hu=>k178 hu p14
   let p24:=fun hu=>k363 p0 hu
   let p25:=fun hu=>k715 hu p16 p22 p17 p23 p15 p2 p24
   let p26:=nn (fun hu=>k61 p25 p22 hu)
   let p27:=fun hu=>k121 hu p26
   let p28:=nn (fun hu=>k22 hu p3 p27)
   let p29:=nn (fun hu=>k718 p15 p22 hu)
   let p30:=fun hu=>k387 p29 hu
   let p31:=nn (fun hu=>k107 hu p30 p2)
   k147 p28 p31
  have k773:c 63 ≠ 2 → c 21 = 0 → c 36 ≠ 1 → c 18 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a3 hu
   let p1:=fun hu=>k30 hu a3
   let p2:=fun hu=>k210 a3 hu
   let p3:=nn (fun hu=>k718 p2 a2 hu)
   let p4:=fun hu=>k387 p3 hu
   let p5:=nn (fun hu=>k107 hu p4 a0)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k722 hu p0)
   let p8:=fun hu=>k125 p7 hu
   let p9:=fun hu=>k701 hu p8 a0
   let p10:=nn (fun hu=>k22 p6 p9 hu)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k61 hu a2 p11)
   let p13:=fun hu=>k223 p12 hu
   let p14:=fun hu=>k248 p12 hu
   let p15:=fun hu=>k112 hu p5
   let p16:=fun hu=>k376 hu p12
   let p17:=fun hu=>k193 hu p12
   let p18:=fun hu=>k399 a1 hu
   let p19:=fun hu=>k237 a1 hu
   k734 p0 p1 p13 p2 p14 p15 p16 p17 p18 p19
  have k774:c 63 = 2 → c 18 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k33 a2 hu p0)
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k726 a1 p2 hu)
   k164 p1 p3
  have k775:c 21 = 2 → c 34 ≠ 2 → c 20 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k401 a0 hu
   let p1:=nn (fun hu=>k78 hu a3 p0)
   let p2:=fun hu=>k127 hu p1
   let p3:=fun hu=>k381 hu a0
   let p4:=nn (fun hu=>k33 a2 hu p3)
   let p5:=fun hu=>k164 p4 hu
   k58 p2 p5 a1
  have k776:c 10 = 0 → c 44 ≠ 1 → c 29 ≠ 1 → c 47 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k51 p0 a2 hu)
   let p2:=fun hu=>k279 p1 hu
   let p3:=fun hu=>k245 a0 hu
   let p4:=nn (fun hu=>k75 p3 hu a4)
   k769 p2 a1 p4 a3
  have k777:c 20 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k772 hu a0 a1)
   let p1:=fun hu=>k774 hu p0 a0
   let p2:=fun hu=>k189 p0 hu
   let p3:=fun hu=>k761 hu a1
   let p4:=fun hu=>k775 hu p2 a0 p3
   let p5:=nn (fun hu=>k36 hu a1 p4)
   let p6:=nn (fun hu=>k773 p1 p5 hu p0)
   let p7:=fun hu=>k275 p6 hu
   let p8:=fun hu=>k249 p6 hu
   let p9:=fun hu=>k194 hu p6
   let p10:=fun hu=>k399 p5 hu
   let p11:=fun hu=>k210 p0 hu
   let p12:=fun hu=>k776 hu p8 p9 p10 p11
   let p13:=fun hu=>k197 p0 hu
   let p14:=nn (fun hu=>k722 hu p13)
   let p15:=fun hu=>k151 p14 hu
   let p16:=fun hu=>k236 hu p0
   let p17:=fun hu=>k31 hu p0
   let p18:=fun hu=>k377 hu p6
   let p19:=fun hu=>k237 p5 hu
   let p20:=nn (fun hu=>k741 hu p12 p15 p16 p11 p17 p18 p19)
   let p21:=fun hu=>k375 p20 hu
   let p22:=nn (fun hu=>k83 hu p7 p21)
   let p23:=fun hu=>k370 hu p22
   let p24:=fun hu=>k216 p20 hu
   let p25:=nn (fun hu=>k90 p19 hu p24)
   let p26:=fun hu=>k202 hu p25
   let p27:=fun hu=>k329 p6 hu
   let p28:=fun hu=>k742 hu a0 p1 p27
   k38 p23 p26 p28
  have k778:c 36 = 1 → c 18 = 2 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k777 hu a2)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k761 hu a2
   let p3:=fun hu=>k379 p0 hu
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k401 p4 hu
   let p6:=nn (fun hu=>k78 hu p2 p5)
   let p7:=fun hu=>k404 hu p6
   let p8:=fun hu=>k210 a1 hu
   let p9:=nn (fun hu=>k75 p7 hu p8)
   let p10:=fun hu=>k246 hu p9
   let p11:=fun hu=>k675 hu p5 a2
   let p12:=nn (fun hu=>k688 p6 hu p11 p8)
   let p13:=fun hu=>k277 hu p12
   let p14:=fun hu=>k194 hu a0
   let p15:=nn (fun hu=>k51 p13 p14 hu)
   let p16:=fun hu=>k200 hu p15
   let p17:=nn (fun hu=>k16 hu p10 p16)
   let p18:=fun hu=>k211 p17 hu
   let p19:=fun hu=>k377 hu a0
   let p20:=nn (fun hu=>k40 p18 p19 hu)
   let p21:=fun hu=>k181 p20 hu
   let p22:=fun hu=>k275 a0 hu
   let p23:=fun hu=>k288 p17 hu
   let p24:=fun hu=>k236 hu a1
   let p25:=nn (fun hu=>k23 p23 hu p24)
   let p26:=fun hu=>k357 p25 hu
   let p27:=nn (fun hu=>k65 hu p26 p21)
   let p28:=fun hu=>k214 p27 hu
   let p29:=fun hu=>k745 hu p21 p22 p28
   let p30:=nn (fun hu=>k38 p1 hu p29)
   let p31:=fun hu=>k239 p4 hu
   let p32:=nn (fun hu=>k90 p28 hu p31)
   k202 p30 p32
  have k779:c 18 = 2 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k778 hu a0 a1
   let p1:=fun hu=>k210 a0 hu
   let p2:=nn (fun hu=>k777 hu a1)
   let p3:=fun hu=>k379 p2 hu
   let p4:=fun hu=>k268 p2 hu
   let p5:=fun hu=>k163 p2 hu
   let p6:=fun hu=>k689 hu p1 p3 p4 p5 p0
   let p7:=nn (fun hu=>k61 hu p0 p6)
   let p8:=fun hu=>k119 hu p7
   let p9:=fun hu=>k35 p2 hu
   let p10:=nn (fun hu=>k697 p9 p0 hu)
   let p11:=fun hu=>k731 p9 p10 hu a1
   let p12:=nn (fun hu=>k725 hu p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k253 p2 hu
   let p15:=fun hu=>k387 p10 hu
   let p16:=nn (fun hu=>k107 p14 p15 hu)
   let p17:=fun hu=>k149 hu p16
   k22 p8 p13 p17
  have k780:c 36 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k777 hu a1)
   let p1:=fun hu=>k35 p0 hu
   let p2:=nn (fun hu=>k697 p1 a0 hu)
   let p3:=fun hu=>k731 p1 p2 hu a1
   let p4:=nn (fun hu=>k725 hu p3)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k253 p0 hu
   let p7:=fun hu=>k387 p2 hu
   let p8:=nn (fun hu=>k107 p6 p7 hu)
   let p9:=fun hu=>k149 hu p8
   let p10:=nn (fun hu=>k22 hu p5 p9)
   let p11:=fun hu=>k119 p10 hu
   let p12:=nn (fun hu=>k61 p11 a0 hu)
   let p13:=fun hu=>k195 hu p12
   let p14:=fun hu=>k250 p12 hu
   let p15:=fun hu=>k379 p0 hu
   let p16:=nn (fun hu=>k36 p15 a1 hu)
   let p17:=fun hu=>k401 p16 hu
   let p18:=fun hu=>k675 hu p17 a1
   let p19:=fun hu=>k499 hu p14 p18
   let p20:=fun hu=>k761 hu a1
   let p21:=nn (fun hu=>k78 hu p20 p17)
   let p22:=fun hu=>k176 hu p21
   let p23:=nn (fun hu=>k71 p22 p18 hu)
   let p24:=fun hu=>k273 hu p23
   let p25:=nn (fun hu=>k54 p19 hu p24)
   let p26:=fun hu=>k278 hu p25
   let p27:=nn (fun hu=>k51 hu p26 p13)
   let p28:=fun hu=>k198 hu p27
   let p29:=nn (fun hu=>k688 p21 p19 p18 hu)
   let p30:=fun hu=>k247 hu p29
   let p31:=nn (fun hu=>k16 p28 hu p30)
   let p32:=fun hu=>k289 p31 hu
   let p33:=fun hu=>k239 p16 hu
   let p34:=fun hu=>k779 hu a1
   let p35:=fun hu=>k694 hu p33 p34 a1
   let p36:=nn (fun hu=>k23 p35 p32 hu)
   let p37:=fun hu=>k358 p36 hu
   let p38:=nn (fun hu=>k493 p13 p28 p32 hu p37 a0)
   let p39:=fun hu=>k268 p0 hu
   let p40:=fun hu=>k191 hu p2
   let p41:=nn (fun hu=>k38 p39 p40 hu)
   let p42:=fun hu=>k394 p36 hu
   let p43:=fun hu=>k727 p42 a1 hu
   let p44:=nn (fun hu=>k745 p41 p37 hu p43)
   k84 p38 p44
  have k781:c 52 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k777 hu a2)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k779 hu a2
   let p3:=nn (fun hu=>k780 hu a2)
   let p4:=fun hu=>k377 hu p3
   let p5:=fun hu=>k275 p3 hu
   let p6:=fun hu=>k747 hu p2 p4 p5 a0 a1 a2
   let p7:=nn (fun hu=>k38 p1 hu p6)
   let p8:=fun hu=>k202 p7 hu
   let p9:=fun hu=>k379 p0 hu
   let p10:=nn (fun hu=>k36 p9 a2 hu)
   let p11:=fun hu=>k239 p10 hu
   k90 a0 p8 p11
  have k782:c 45 = 2 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k76 hu a0
   let p1:=nn (fun hu=>k781 hu p0 a1)
   let p2:=fun hu=>k92 p1 hu
   let p3:=fun hu=>k210 hu a0
   let p4:=fun hu=>k694 hu p2 p3 a1
   let p5:=nn (fun hu=>k727 hu a1 p1)
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k23 p4 hu p6)
   let p8:=fun hu=>k289 hu p7
   let p9:=fun hu=>k247 hu a0
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k211 p10 hu
   let p12:=nn (fun hu=>k780 hu a1)
   let p13:=fun hu=>k377 hu p12
   let p14:=fun hu=>k214 hu p1
   let p15:=fun hu=>k357 p7 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k181 hu p16
   k40 p11 p13 p17
  have k783:c 52 = 0 → c 21 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k780 hu a1)
   let p1:=fun hu=>k377 hu p0
   let p2:=fun hu=>k214 hu a0
   let p3:=fun hu=>k92 a0 hu
   let p4:=fun hu=>k779 hu a1
   let p5:=fun hu=>k694 hu p3 p4 a1
   let p6:=nn (fun hu=>k727 hu a1 a0)
   let p7:=fun hu=>k394 hu p6
   let p8:=nn (fun hu=>k23 p5 hu p7)
   let p9:=fun hu=>k357 p8 hu
   let p10:=nn (fun hu=>k65 p2 p9 hu)
   let p11:=fun hu=>k181 hu p10
   let p12:=nn (fun hu=>k40 hu p1 p11)
   let p13:=fun hu=>k211 hu p12
   let p14:=fun hu=>k761 hu a1
   let p15:=fun hu=>k782 hu a1
   let p16:=nn (fun hu=>k777 hu a1)
   let p17:=fun hu=>k163 p16 hu
   let p18:=fun hu=>k685 hu p14 p15 p17
   let p19:=fun hu=>k702 hu p18 p5 p15
   let p20:=fun hu=>k237 hu a0
   let p21:=nn (fun hu=>k36 p20 a1 hu)
   let p22:=fun hu=>k401 p21 hu
   let p23:=nn (fun hu=>k78 hu p14 p22)
   let p24:=fun hu=>k675 hu p22 a1
   let p25:=nn (fun hu=>k688 p23 hu p24 p15)
   let p26:=fun hu=>k277 hu p25
   let p27:=fun hu=>k194 hu p0
   let p28:=nn (fun hu=>k51 p26 p27 hu)
   let p29:=fun hu=>k200 hu p28
   k16 p13 p19 p29
  have k784:c 21 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k783 hu a0
   let p1:=nn (fun hu=>k781 p0 hu a0)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k761 hu a0
   let p4:=nn (fun hu=>k777 hu a0)
   let p5:=fun hu=>k379 p4 hu
   let p6:=nn (fun hu=>k36 p5 a0 hu)
   let p7:=fun hu=>k401 p6 hu
   let p8:=nn (fun hu=>k78 hu p3 p7)
   let p9:=fun hu=>k675 hu p7 a0
   let p10:=fun hu=>k782 hu a0
   let p11:=nn (fun hu=>k688 p8 hu p9 p10)
   let p12:=fun hu=>k277 hu p11
   let p13:=nn (fun hu=>k780 hu a0)
   let p14:=fun hu=>k194 hu p13
   let p15:=nn (fun hu=>k51 p12 p14 hu)
   let p16:=fun hu=>k200 hu p15
   let p17:=nn (fun hu=>k16 hu p2 p16)
   let p18:=fun hu=>k377 hu p13
   let p19:=fun hu=>k268 p4 hu
   let p20:=fun hu=>k239 p6 hu
   let p21:=nn (fun hu=>k90 p0 hu p20)
   let p22:=fun hu=>k202 hu p21
   let p23:=nn (fun hu=>k38 p19 p22 hu)
   let p24:=fun hu=>k275 p13 hu
   let p25:=nn (fun hu=>k745 p23 hu p24 p0)
   let p26:=fun hu=>k181 hu p25
   let p27:=nn (fun hu=>k40 hu p18 p26)
   k211 p17 p27
  have k785:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k37 hu a0
   k784 p0
  have k786:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   k784 p0
  have k787:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   k784 p0
  have k788:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k34 hu a0
   let p1:=fun hu=>k380 a0 hu
   k777 p0 p1
  have k789:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k400 hu a0
   k761 a0 p0
  have k790:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k723 hu p0)
   k787 p1
  have k791:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k72 hu a0
   let p1:=fun hu=>k178 a0 hu
   let p2:=fun hu=>k720 hu p0 p1
   k784 p2
  have k792:c 36 = 1 → c 10 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k784 hu)
   let p1:=fun hu=>k249 a0 hu
   let p2:=fun hu=>k194 hu a0
   let p3:=nn (fun hu=>k776 a1 p1 p2 hu a2)
   let p4:=fun hu=>k80 p3 hu
   let p5:=nn (fun hu=>k720 p0 hu p4)
   let p6:=fun hu=>k155 p5 hu
   let p7:=nn (fun hu=>k724 p6 hu)
   let p8:=fun hu=>k245 a1 hu
   let p9:=nn (fun hu=>k75 p8 hu a2)
   let p10:=fun hu=>k221 hu p9
   let p11:=fun hu=>k198 a1 hu
   let p12:=nn (fun hu=>k51 p11 p2 hu)
   let p13:=fun hu=>k279 p12 hu
   let p14:=nn (fun hu=>k54 hu p10 p13)
   let p15:=fun hu=>k184 p14 hu
   let p16:=nn (fun hu=>k74 p15 p1 hu)
   k324 p7 p16
  have k793:c 24 ≠ 1 → c 45 ≠ 2 → c 15 = 1 → c 15 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k786 hu
   let p1:=nn (fun hu=>k90 a4 p0 hu)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k393 a2 hu
   let p4:=fun hu=>k235 a2 hu
   let p5:=nn (fun hu=>k741 p2 hu p3 a3 a1 p4 a0 a4)
   let p6:=fun hu=>k792 hu p5 a1
   let p7:=fun hu=>k790 hu
   let p8:=nn (fun hu=>k684 a2 p7 hu p0)
   let p9:=fun hu=>k179 hu p8
   let p10:=nn (fun hu=>k40 p9 a0 hu)
   let p11:=fun hu=>k378 p10 hu
   let p12:=nn (fun hu=>k61 hu p6 p11)
   let p13:=fun hu=>k289 hu a2
   let p14:=fun hu=>k248 p12 hu
   let p15:=fun hu=>k198 p5 hu
   let p16:=fun hu=>k791 hu
   let p17:=fun hu=>k710 hu p13 p14 p15 p16 a1
   let p18:=nn (fun hu=>k724 p17 hu)
   let p19:=fun hu=>k360 hu p18
   let p20:=nn (fun hu=>k718 a1 p6 hu)
   let p21:=fun hu=>k191 hu p20
   let p22:=fun hu=>k203 hu p1
   let p23:=nn (fun hu=>k38 hu p21 p22)
   let p24:=fun hu=>k268 hu p23
   let p25:=fun hu=>k788 hu
   let p26:=nn (fun hu=>k33 p24 p25 hu)
   let p27:=fun hu=>k255 p26 hu
   let p28:=fun hu=>k165 p26 hu
   k712 p12 p19 p14 p15 a4 a1 p27 p28 p6
  have k794:c 45 ≠ 2 → c 15 = 1 → c 15 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 a1 hu
   let p1:=nn (fun hu=>k793 hu a0 a1 a2 a3)
   let p2:=fun hu=>k377 p1 hu
   let p3:=nn (fun hu=>k718 a0 p2 hu)
   let p4:=fun hu=>k387 p3 hu
   let p5:=fun hu=>k191 hu p3
   let p6:=fun hu=>k786 hu
   let p7:=nn (fun hu=>k90 a3 p6 hu)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k38 hu p5 p8)
   let p10:=fun hu=>k268 hu p9
   let p11:=fun hu=>k788 hu
   let p12:=nn (fun hu=>k33 p10 p11 hu)
   let p13:=fun hu=>k255 p12 hu
   let p14:=nn (fun hu=>k107 hu p4 p13)
   let p15:=fun hu=>k147 hu p14
   let p16:=fun hu=>k289 hu a1
   let p17:=fun hu=>k791 hu
   let p18:=fun hu=>k165 p12 hu
   let p19:=fun hu=>k715 hu p16 p2 a3 p17 a0 p13 p18
   let p20:=nn (fun hu=>k61 p19 p2 hu)
   let p21:=fun hu=>k121 hu p20
   let p22:=nn (fun hu=>k22 p15 hu p21)
   let p23:=nn (fun hu=>k701 p22 hu p13)
   let p24:=fun hu=>k50 p23 hu
   let p25:=fun hu=>k362 p23 hu
   let p26:=fun hu=>k726 hu p24 p25
   let p27:=nn (fun hu=>k29 hu p0 p26)
   let p28:=nn (fun hu=>k58 hu p25 p18)
   k187 p27 p28
  have k795:c 58 = 1 → c 36 ≠ 1 → c 41 ≠ 2 → c 34 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a4)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k788 hu
   let p4:=nn (fun hu=>k33 p2 p3 hu)
   let p5:=fun hu=>k165 p4 hu
   let p6:=nn (fun hu=>k58 a3 hu p5)
   let p7:=fun hu=>k362 hu p6
   let p8:=fun hu=>k255 p4 hu
   let p9:=fun hu=>k701 hu p7 p8
   let p10:=fun hu=>k681 hu a2 p9
   let p11:=fun hu=>k387 a0 hu
   let p12:=nn (fun hu=>k107 hu p11 p8)
   let p13:=fun hu=>k147 hu p12
   let p14:=nn (fun hu=>k22 p13 p9 hu)
   let p15:=fun hu=>k121 p14 hu
   k61 p10 a1 p15
  have k796:c 36 ≠ 1 → c 41 ≠ 2 → c 22 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k795 hu a0 a1 a3 a2
   let p1:=fun hu=>k721 hu a0 p0
   let p2:=nn (fun hu=>k61 hu a0 p1)
   let p3:=nn (fun hu=>k681 p2 a1 hu)
   let p4:=nn (fun hu=>k697 hu a0 p0)
   let p5:=fun hu=>k255 p4 hu
   let p6:=nn (fun hu=>k701 p3 hu p5)
   let p7:=fun hu=>k165 p4 hu
   let p8:=nn (fun hu=>k58 a3 hu p7)
   k362 p6 p8
  have k797:c 15 = 1 → c 15 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k784 hu)
   let p1:=nn (fun hu=>k794 hu a0 a1 a2)
   let p2:=fun hu=>k406 p1 hu
   let p3:=nn (fun hu=>k720 p0 hu p2)
   let p4:=fun hu=>k155 p3 hu
   let p5:=nn (fun hu=>k724 p4 hu)
   let p6:=fun hu=>k360 hu p5
   let p7:=fun hu=>k786 hu
   let p8:=nn (fun hu=>k90 a2 p7 hu)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k789 hu
   let p11:=nn (fun hu=>k78 hu p10 p2)
   let p12:=fun hu=>k127 hu p11
   let p13:=nn (fun hu=>k796 hu p6 p9 p12)
   let p14:=fun hu=>k272 hu p3
   let p15:=fun hu=>k222 hu p1
   let p16:=nn (fun hu=>k54 hu p14 p15)
   let p17:=fun hu=>k184 p16 hu
   let p18:=fun hu=>k324 p5 hu
   let p19:=nn (fun hu=>k74 p17 hu p18)
   k249 p13 p19
  have k798:c 45 = 2 → c 19 = 2 → c 15 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a2 hu
   let p1:=fun hu=>k197 hu a1
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k791 hu
   let p5:=nn (fun hu=>k733 a1 a2 a0 a3 hu)
   let p6:=fun hu=>k785 hu
   let p7:=fun hu=>k247 hu a0
   let p8:=fun hu=>k76 hu a0
   k680 a2 p3 p4 p5 p6 p7 p8
  have k799:c 36 ≠ 1 → c 15 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k797 hu a1 a2
   let p1:=nn (fun hu=>k23 hu p0 a1)
   let p2:=fun hu=>k786 hu
   let p3:=nn (fun hu=>k90 a2 p2 hu)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k608 p1 p4 hu a2)
   let p6:=fun hu=>k151 hu p5
   let p7:=nn (fun hu=>k722 p6 hu)
   let p8:=fun hu=>k234 p1 hu
   let p9:=fun hu=>k798 hu p7 p1 p0
   let p10:=nn (fun hu=>k718 p9 a0 hu)
   let p11:=fun hu=>k191 hu p10
   let p12:=fun hu=>k203 hu p3
   let p13:=nn (fun hu=>k38 hu p11 p12)
   let p14:=fun hu=>k370 p13 hu
   let p15:=fun hu=>k197 hu p7
   let p16:=fun hu=>k288 hu p1
   let p17:=nn (fun hu=>k686 p15 hu p16 p0 p9)
   let p18:=fun hu=>k789 hu
   let p19:=nn (fun hu=>k685 p17 p18 p9 hu)
   let p20:=fun hu=>k361 hu p19
   k607 p7 p8 p9 p14 a2 p20 a0
  have k800:c 15 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k788 hu
   let p1:=fun hu=>k797 hu a0 a1
   let p2:=nn (fun hu=>k23 hu p1 a0)
   let p3:=fun hu=>k786 hu
   let p4:=nn (fun hu=>k90 a1 p3 hu)
   let p5:=fun hu=>k216 hu p4
   let p6:=nn (fun hu=>k608 p2 p5 hu a1)
   let p7:=fun hu=>k151 hu p6
   let p8:=nn (fun hu=>k722 p7 hu)
   let p9:=fun hu=>k126 p8 hu
   let p10:=nn (fun hu=>k799 hu a0 a1)
   let p11:=fun hu=>k120 hu p10
   let p12:=fun hu=>k197 hu p8
   let p13:=fun hu=>k288 hu p2
   let p14:=fun hu=>k798 hu p8 p2 p1
   let p15:=nn (fun hu=>k686 p12 hu p13 p1 p14)
   let p16:=fun hu=>k188 p15 hu
   let p17:=fun hu=>k760 hu p9 p11 p16
   let p18:=nn (fun hu=>k33 hu p0 p17)
   let p19:=fun hu=>k789 hu
   let p20:=nn (fun hu=>k685 p15 p19 p14 hu)
   k163 p18 p20
  have k801:c 36 = 1 → c 28 ≠ 2 → c 45 ≠ 2 → c 15 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k788 hu
   let p1:=fun hu=>k120 hu a0
   let p2:=fun hu=>k236 a3 hu
   let p3:=fun hu=>k792 a0 hu a2
   let p4:=fun hu=>k26 hu a3
   let p5:=nn (fun hu=>k686 p2 hu p3 p4 a2)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k760 hu a1 p1 p6
   let p8:=nn (fun hu=>k33 hu p0 p7)
   let p9:=fun hu=>k789 hu
   let p10:=nn (fun hu=>k685 p5 p9 a2 hu)
   k163 p8 p10
  have k802:c 19 = 2 → c 45 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=nn (fun hu=>k800 hu a2)
   let p2:=fun hu=>k801 hu p0 a1 p1
   let p3:=nn (fun hu=>k718 a1 p2 hu)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k786 hu
   let p6:=nn (fun hu=>k90 a2 p5 hu)
   let p7:=fun hu=>k203 hu p6
   let p8:=nn (fun hu=>k38 hu p4 p7)
   let p9:=fun hu=>k370 p8 hu
   let p10:=fun hu=>k387 p3 hu
   let p11:=fun hu=>k268 hu p8
   let p12:=fun hu=>k788 hu
   let p13:=nn (fun hu=>k33 p11 p12 hu)
   let p14:=fun hu=>k255 p13 hu
   let p15:=nn (fun hu=>k107 hu p10 p14)
   let p16:=fun hu=>k112 hu p15
   let p17:=nn (fun hu=>k607 a0 hu a1 p9 a2 p16 p2)
   let p18:=fun hu=>k187 p17 hu
   let p19:=nn (fun hu=>k47 p16 hu p0)
   let p20:=fun hu=>k362 p19 hu
   let p21:=fun hu=>k165 p13 hu
   k58 p18 p20 p21
  have k803:c 45 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k800 hu a1)
   let p1:=fun hu=>k236 p0 hu
   let p2:=fun hu=>k802 hu a0 a1
   let p3:=nn (fun hu=>k722 hu p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k26 hu p0
   let p6:=nn (fun hu=>k686 p1 p4 hu p5 a0)
   let p7:=fun hu=>k792 hu p6 a0
   let p8:=fun hu=>k786 hu
   let p9:=nn (fun hu=>k90 a1 p8 hu)
   let p10:=fun hu=>k203 hu p9
   let p11:=fun hu=>k151 p3 hu
   let p12:=nn (fun hu=>k612 p0 p11 p2 hu)
   let p13:=fun hu=>k187 p12 hu
   let p14:=nn (fun hu=>k796 p7 hu p10 p13)
   let p15:=fun hu=>k360 p14 hu
   let p16:=nn (fun hu=>k724 hu p15)
   let p17:=fun hu=>k25 hu p0
   let p18:=fun hu=>k702 hu p4 p17 a0
   let p19:=fun hu=>k224 hu p14
   let p20:=nn (fun hu=>k61 hu p7 p19)
   let p21:=fun hu=>k248 p20 hu
   let p22:=fun hu=>k198 p6 hu
   let p23:=fun hu=>k791 hu
   k710 p16 p18 p21 p22 p23 a0
  have k804:c 52 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k784 hu)
   let p1:=nn (fun hu=>k803 hu a0)
   let p2:=fun hu=>k406 p1 hu
   let p3:=nn (fun hu=>k720 p0 hu p2)
   let p4:=fun hu=>k155 p3 hu
   let p5:=nn (fun hu=>k724 p4 hu)
   let p6:=fun hu=>k360 hu p5
   let p7:=fun hu=>k786 hu
   let p8:=nn (fun hu=>k90 a0 p7 hu)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k789 hu
   let p11:=nn (fun hu=>k78 hu p10 p2)
   let p12:=fun hu=>k127 hu p11
   let p13:=nn (fun hu=>k796 hu p6 p9 p12)
   let p14:=fun hu=>k272 hu p3
   let p15:=fun hu=>k222 hu p1
   let p16:=nn (fun hu=>k54 hu p14 p15)
   let p17:=fun hu=>k184 p16 hu
   let p18:=fun hu=>k324 p5 hu
   let p19:=nn (fun hu=>k74 p17 hu p18)
   k249 p13 p19
  have k805:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k201 a0 hu
   k804 p0
  have k806:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k214 a0 hu
   k804 p0
  have k807:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k337 a0 hu
   k804 p0
  have k808:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k807 hu
   let p1:=fun hu=>k393 a0 hu
   let p2:=fun hu=>k790 hu
   k67 p0 p1 p2
  have k809:c 39 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k807 hu
   let p1:=fun hu=>k790 hu
   k67 p0 a0 p1
  have k810:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k151 a0 hu
   k809 p0
  have k811:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k722 hu p0)
   k810 p1
  have k812:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k722 hu p0)
   k810 p1
  have k813:c 45 = 2 → c 15 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k806 hu
   let p1:=fun hu=>k358 a1 hu
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k374 p2 hu
   let p4:=nn (fun hu=>k782 a0 hu)
   let p5:=fun hu=>k406 a0 hu
   let p6:=nn (fun hu=>k720 p4 hu p5)
   let p7:=fun hu=>k272 hu p6
   let p8:=fun hu=>k222 hu a0
   let p9:=nn (fun hu=>k54 hu p7 p8)
   let p10:=fun hu=>k184 p9 hu
   let p11:=fun hu=>k155 p6 hu
   let p12:=nn (fun hu=>k724 p11 hu)
   let p13:=fun hu=>k324 p12 hu
   let p14:=nn (fun hu=>k74 p10 hu p13)
   let p15:=fun hu=>k249 hu p14
   let p16:=fun hu=>k360 hu p12
   let p17:=fun hu=>k789 hu
   let p18:=nn (fun hu=>k78 hu p17 p5)
   let p19:=fun hu=>k127 hu p18
   let p20:=nn (fun hu=>k796 p15 p16 hu p19)
   let p21:=fun hu=>k372 p20 hu
   let p22:=nn (fun hu=>k83 hu p3 p21)
   let p23:=fun hu=>k274 hu p22
   let p24:=nn (fun hu=>k61 p23 p15 hu)
   let p25:=fun hu=>k378 hu p24
   let p26:=fun hu=>k26 hu a1
   let p27:=fun hu=>k510 hu p25 p0 p26
   let p28:=fun hu=>k247 hu a0
   let p29:=nn (fun hu=>k16 p27 hu p28)
   let p30:=fun hu=>k277 hu p9
   let p31:=fun hu=>k195 hu p24
   let p32:=nn (fun hu=>k51 p30 hu p31)
   k199 p29 p32
  have k814:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k806 hu
   let p1:=fun hu=>k358 a0 hu
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k374 p2 hu
   let p4:=fun hu=>k805 hu
   let p5:=fun hu=>k813 hu a0
   let p6:=fun hu=>k811 hu
   let p7:=fun hu=>k801 hu p6 p5 a0
   let p8:=nn (fun hu=>k718 p5 p7 hu)
   let p9:=fun hu=>k191 hu p8
   let p10:=nn (fun hu=>k38 p4 p9 hu)
   let p11:=fun hu=>k372 p10 hu
   let p12:=nn (fun hu=>k83 hu p3 p11)
   let p13:=fun hu=>k274 hu p12
   let p14:=nn (fun hu=>k784 hu)
   let p15:=fun hu=>k788 hu
   let p16:=fun hu=>k270 hu p10
   let p17:=nn (fun hu=>k33 hu p15 p16)
   let p18:=fun hu=>k163 p17 hu
   let p19:=fun hu=>k687 p14 hu p5 p4 p18
   k61 p13 p7 p19
  have k815:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k808 hu
   let p1:=fun hu=>k814 hu
   k23 a0 p0 p1
  have k816:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k234 hu a0
   k815 p0
  have k817:c 45 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k815 hu)
   let p1:=fun hu=>k816 hu
   let p2:=fun hu=>k210 hu a0
   let p3:=nn (fun hu=>k29 p1 hu p2)
   let p4:=fun hu=>k188 p3 hu
   let p5:=fun hu=>k791 hu
   let p6:=fun hu=>k789 hu
   let p7:=fun hu=>k406 a0 hu
   let p8:=nn (fun hu=>k78 hu p6 p7)
   let p9:=fun hu=>k785 hu
   let p10:=fun hu=>k247 hu a0
   let p11:=fun hu=>k76 hu a0
   k680 p0 p4 p5 p8 p9 p10 p11
  have k818:c 18 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k816 hu
   let p1:=fun hu=>k812 hu
   k29 p0 a0 p1
  have k819:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k188 hu a0
   k818 p0
  have k820:c 34 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k818 hu)
   let p1:=fun hu=>k789 hu
   let p2:=fun hu=>k817 hu
   k685 p0 p1 p2 a0
  have k821:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k163 a0 hu
   k820 p0
  have k822:c 20 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k821 hu
   let p1:=fun hu=>k788 hu
   k33 p0 p1 a0
  have k823:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k270 hu a0
   k822 p0
  have k824:c 14 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k822 hu)
   let p1:=fun hu=>k811 hu
   let p2:=fun hu=>k819 hu
   k760 p0 p1 a0 p2
  have k825:c 22 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k805 hu
   let p1:=fun hu=>k823 hu
   k38 p0 a0 p1
  have k826:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k120 hu a0
   k824 p0
  have k827:c 58 = 1 → False :=fun a0=>
   let p0:=fun hu=>k191 hu a0
   k825 p0
  have k828:False :=
   let p0:=fun hu=>k817 hu
   let p1:=fun hu=>k826 hu
   let p2:=fun hu=>k827 hu
   k718 p0 p1 p2
  exact k828
