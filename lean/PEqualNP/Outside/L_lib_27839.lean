import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27839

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

end PEqualNP.Outside.L_lib_27839

open PEqualNP.Outside.L_lib_27839 in
theorem PEqualNP.Outside.L_lib_27839 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 19), (0, 26), (0, 32), (0, 35), (1, 5), (1, 8), (1, 31), (1, 48), (2, 6), (2, 7), (2, 23), (2, 46), (3, 17), (3, 42), (3, 44), (4, 10), (4, 33), (4, 50), (4, 51), (5, 27), (5, 45), (5, 54), (6, 31), (6, 41), (6, 60), (7, 13), (7, 29), (7, 56), (8, 21), (8, 23), (8, 27), (9, 17), (9, 28), (9, 57), (9, 59), (10, 28), (10, 36), (10, 38), (10, 41), (11, 39), (11, 42), (11, 53), (12, 24), (12, 33), (12, 39), (12, 47), (13, 21), (13, 23), (13, 52), (13, 57), (14, 16), (14, 42), (14, 44), (14, 48), (15, 17), (15, 42), (15, 52), (15, 57), (16, 30), (16, 43), (16, 55), (17, 51), (18, 42), (18, 52), (18, 57), (19, 20), (19, 22), (19, 36), (20, 42), (20, 53), (21, 26), (21, 37), (21, 60), (22, 35), (22, 42), (23, 31), (24, 25), (24, 41), (24, 60), (25, 33), (25, 43), (25, 50), (26, 27), (26, 59), (27, 35), (28, 32), (28, 51), (29, 42), (29, 46), (29, 52), (30, 42), (30, 49), (31, 55), (32, 36), (32, 59), (33, 38), (34, 39), (34, 42), (34, 47), (35, 45), (36, 39), (36, 53), (37, 52), (37, 57), (37, 59), (38, 39), (38, 53), (40, 42), (40, 44), (40, 49), (41, 46), (41, 47), (42, 45), (42, 54), (42, 56), (42, 58), (43, 49), (43, 60), (44, 50), (44, 51), (46, 56), (46, 58), (47, 58), (48, 54), (48, 55), (49, 50), (49, 55), (55, 60)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 14) (col0 42) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 19), (0, 26), (0, 32), (0, 35), (1, 5), (1, 8), (1, 31), (1, 48), (2, 6), (2, 7), (2, 23), (2, 46), (3, 17), (3, 42), (3, 44), (4, 10), (4, 33), (4, 50), (4, 51), (5, 27), (5, 45), (5, 54), (6, 31), (6, 41), (6, 60), (7, 13), (7, 29), (7, 56), (8, 21), (8, 23), (8, 27), (9, 17), (9, 28), (9, 57), (9, 59), (10, 28), (10, 36), (10, 38), (10, 41), (11, 39), (11, 42), (11, 53), (12, 24), (12, 33), (12, 39), (12, 47), (13, 21), (13, 23), (13, 52), (13, 57), (14, 16), (14, 42), (14, 44), (14, 48), (15, 17), (15, 42), (15, 52), (15, 57), (16, 30), (16, 43), (16, 55), (17, 51), (18, 42), (18, 52), (18, 57), (19, 20), (19, 22), (19, 36), (20, 42), (20, 53), (21, 26), (21, 37), (21, 60), (22, 35), (22, 42), (23, 31), (24, 25), (24, 41), (24, 60), (25, 33), (25, 43), (25, 50), (26, 27), (26, 59), (27, 35), (28, 32), (28, 51), (29, 42), (29, 46), (29, 52), (30, 42), (30, 49), (31, 55), (32, 36), (32, 59), (33, 38), (34, 39), (34, 42), (34, 47), (35, 45), (36, 39), (36, 53), (37, 52), (37, 57), (37, 59), (38, 39), (38, 53), (40, 42), (40, 44), (40, 49), (41, 46), (41, 47), (42, 45), (42, 54), (42, 56), (42, 58), (43, 49), (43, 60), (44, 50), (44, 51), (46, 56), (46, 58), (47, 58), (48, 54), (48, 55), (49, 50), (49, 55), (55, 60)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 14) (col0 42) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 14 = 0 := perm_left (col0 14) (col0 42)
  have cv0 : c 42 = 1 := perm_right (col0 14) (col0 42) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e116, h⟩ := peel h
  have ⟨e117, h⟩ := peel h
  have ⟨e118, h⟩ := peel h
  have ⟨e119, h⟩ := peel h
  have ⟨e120, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e122, h⟩ := peel h
  have ⟨e123, h⟩ := peel h
  have ⟨e124, h⟩ := peel h
  have ⟨e125, h⟩ := peel h
  have ⟨e126, h⟩ := peel h
  have ⟨e127, h⟩ := peel h
  have e128 := (peel h).1
  have k0 : c 14 ≠ 0 → False := fun h => h cu0
  have k1 : c 42 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k6 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k8 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k15 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k18 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k20 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k22 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k23 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k27 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k28 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k31 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k33 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k34 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k35 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k36 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k37 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k38 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k42 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k43 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k45 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k46 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k49 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k51 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k52 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k54 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k55 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k56 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k58 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k59 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k60 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k61 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k62 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k63 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k65 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k66 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k68 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k69 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k72 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k73 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k75 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k77 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k78 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k79 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k80 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k82 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k83 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k84 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k85 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k86 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k88 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k89 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k90 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k91 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k92 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k93 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k94 : c 57 = 0 → c 57 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k95 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k96 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k97 : c 59 = 0 → c 59 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k98 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k99 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k100 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k101 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k102 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k103 : c 0 = 1 → c 19 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k104 : c 0 = 2 → c 19 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k105 : c 0 = 0 → c 26 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k106 : c 0 = 1 → c 26 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k107 : c 0 = 2 → c 26 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k108 : c 0 = 0 → c 32 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k109 : c 0 = 1 → c 32 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k110 : c 0 = 2 → c 32 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k111 : c 0 = 1 → c 35 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k112 : c 1 = 0 → c 5 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k113 : c 1 = 1 → c 5 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k114 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k115 : c 1 = 0 → c 8 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k116 : c 1 = 1 → c 8 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k117 : c 1 = 2 → c 8 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k118 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k119 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k120 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k121 : c 1 = 1 → c 48 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k122 : c 1 = 2 → c 48 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k123 : c 2 = 0 → c 6 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k124 : c 2 = 1 → c 6 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k125 : c 2 = 2 → c 6 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k126 : c 2 = 0 → c 7 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k127 : c 2 = 1 → c 7 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k128 : c 2 = 2 → c 7 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k129 : c 2 = 0 → c 23 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k130 : c 2 = 1 → c 23 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k131 : c 2 = 2 → c 23 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k132 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k133 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k134 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k135 : c 3 = 0 → c 17 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k136 : c 3 = 1 → c 42 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k137 : c 3 = 2 → c 44 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k138 : c 4 = 0 → c 10 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k139 : c 4 = 1 → c 10 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k140 : c 4 = 2 → c 10 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k141 : c 4 = 0 → c 33 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k142 : c 4 = 1 → c 33 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k143 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k144 : c 4 = 0 → c 50 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k145 : c 4 = 1 → c 50 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k146 : c 4 = 2 → c 50 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k147 : c 4 = 0 → c 51 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k148 : c 4 = 1 → c 51 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k149 : c 4 = 2 → c 51 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k150 : c 5 = 0 → c 27 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k151 : c 5 = 1 → c 27 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k152 : c 5 = 2 → c 27 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k153 : c 5 = 0 → c 45 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k154 : c 5 = 2 → c 45 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k155 : c 5 = 0 → c 54 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k156 : c 6 = 0 → c 31 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k157 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k158 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k159 : c 6 = 0 → c 41 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k160 : c 6 = 1 → c 41 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k161 : c 6 = 2 → c 41 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k162 : c 6 = 0 → c 60 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k163 : c 6 = 1 → c 60 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k164 : c 6 = 2 → c 60 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k165 : c 7 = 0 → c 13 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k166 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k167 : c 7 = 2 → c 13 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k168 : c 7 = 0 → c 29 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k169 : c 7 = 2 → c 29 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k170 : c 8 = 0 → c 21 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k171 : c 8 = 1 → c 21 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k172 : c 8 = 2 → c 21 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k173 : c 8 = 0 → c 23 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k174 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k175 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k176 : c 8 = 0 → c 27 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k177 : c 8 = 1 → c 27 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k178 : c 8 = 2 → c 27 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k179 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k180 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k181 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k182 : c 9 = 0 → c 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k183 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k184 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k185 : c 9 = 0 → c 57 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k186 : c 9 = 1 → c 57 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k187 : c 9 = 2 → c 57 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k188 : c 9 = 0 → c 59 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k189 : c 9 = 1 → c 59 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k190 : c 9 = 2 → c 59 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k191 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k192 : c 10 = 1 → c 28 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k193 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k194 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k195 : c 10 = 1 → c 36 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k196 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k197 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k198 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k199 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k200 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k201 : c 10 = 1 → c 41 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k202 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k203 : c 11 = 0 → c 39 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k204 : c 11 = 2 → c 39 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k205 : c 11 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k206 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k207 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k208 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k209 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k210 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k211 : c 12 = 0 → c 33 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k212 : c 12 = 1 → c 33 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k213 : c 12 = 2 → c 33 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k214 : c 12 = 0 → c 39 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k215 : c 12 = 1 → c 39 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k216 : c 12 = 2 → c 39 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k217 : c 12 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k218 : c 12 = 1 → c 47 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k219 : c 12 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k220 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k221 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k222 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k223 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k224 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k225 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k226 : c 13 = 1 → c 52 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k227 : c 13 = 0 → c 57 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k228 : c 13 = 1 → c 57 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k229 : c 13 = 2 → c 57 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k230 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k231 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k232 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k233 : c 15 = 0 → c 17 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k234 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k235 : c 15 = 1 → c 42 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k236 : c 15 = 0 → c 52 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k237 : c 15 = 2 → c 52 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k238 : c 15 = 0 → c 57 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k239 : c 15 = 2 → c 57 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k240 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k241 : c 16 = 1 → c 43 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k242 : c 16 = 2 → c 43 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k243 : c 16 = 1 → c 55 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k244 : c 16 = 2 → c 55 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k245 : c 17 = 0 → c 51 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k246 : c 17 = 1 → c 51 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k247 : c 17 = 2 → c 51 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k248 : c 19 = 0 → c 20 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k249 : c 19 = 2 → c 20 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k250 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k251 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k252 : c 19 = 0 → c 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k253 : c 19 = 1 → c 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k254 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k255 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k256 : c 20 = 0 → c 53 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k257 : c 20 = 2 → c 53 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k258 : c 21 = 0 → c 26 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k259 : c 21 = 1 → c 26 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k260 : c 21 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k261 : c 21 = 0 → c 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k262 : c 21 = 1 → c 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k263 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k264 : c 21 = 0 → c 60 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k265 : c 21 = 1 → c 60 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k266 : c 21 = 2 → c 60 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k267 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k268 : c 22 = 2 → c 35 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k269 : c 22 = 1 → c 42 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k270 : c 23 = 0 → c 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k271 : c 23 = 1 → c 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k272 : c 23 = 2 → c 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k273 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k274 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k275 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k276 : c 24 = 0 → c 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k277 : c 24 = 1 → c 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k278 : c 24 = 2 → c 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k279 : c 24 = 0 → c 60 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k280 : c 24 = 1 → c 60 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k281 : c 24 = 2 → c 60 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k282 : c 25 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k283 : c 25 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k284 : c 25 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k285 : c 25 = 0 → c 43 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k286 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k287 : c 25 = 2 → c 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k288 : c 25 = 0 → c 50 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k289 : c 25 = 1 → c 50 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k290 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k291 : c 26 = 0 → c 27 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k292 : c 26 = 1 → c 27 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k293 : c 26 = 2 → c 27 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k294 : c 26 = 0 → c 59 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k295 : c 26 = 1 → c 59 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k296 : c 26 = 2 → c 59 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k297 : c 28 = 0 → c 32 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k298 : c 28 = 1 → c 32 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k299 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k300 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k301 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k302 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k303 : c 29 = 1 → c 42 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k304 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k305 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k306 : c 29 = 0 → c 52 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k307 : c 29 = 2 → c 52 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k308 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k309 : c 30 = 0 → c 49 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k310 : c 31 = 0 → c 55 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k311 : c 31 = 1 → c 55 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k312 : c 31 = 2 → c 55 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k313 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k314 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k315 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k316 : c 32 = 0 → c 59 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k317 : c 32 = 1 → c 59 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k318 : c 32 = 2 → c 59 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k319 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k320 : c 33 = 1 → c 38 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k321 : c 33 = 2 → c 38 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k322 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k323 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k324 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k325 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k326 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k327 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k328 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k329 : c 36 = 0 → c 39 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k330 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k331 : c 36 = 2 → c 39 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k332 : c 36 = 0 → c 53 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k333 : c 36 = 1 → c 53 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k334 : c 36 = 2 → c 53 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k335 : c 37 = 0 → c 52 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k336 : c 37 = 1 → c 52 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k337 : c 37 = 0 → c 57 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k338 : c 37 = 1 → c 57 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k339 : c 37 = 2 → c 57 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k340 : c 37 = 0 → c 59 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k341 : c 37 = 1 → c 59 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k342 : c 37 = 2 → c 59 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k343 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k344 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k345 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k346 : c 38 = 1 → c 53 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k347 : c 38 = 2 → c 53 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k348 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k349 : c 40 = 2 → c 44 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k350 : c 40 = 0 → c 49 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k351 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k352 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k353 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k354 : c 41 = 0 → c 47 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k355 : c 41 = 1 → c 47 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k356 : c 41 = 2 → c 47 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k357 : c 42 = 1 → c 45 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k358 : c 42 = 1 → c 54 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k359 : c 42 = 1 → c 58 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k360 : c 43 = 0 → c 49 = 0 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k361 : c 43 = 1 → c 49 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k362 : c 43 = 2 → c 49 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k363 : c 43 = 0 → c 60 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k364 : c 43 = 1 → c 60 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k365 : c 43 = 2 → c 60 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k366 : c 44 = 1 → c 50 = 1 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k367 : c 44 = 2 → c 50 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k368 : c 44 = 1 → c 51 = 1 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k369 : c 44 = 2 → c 51 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k370 : c 46 = 0 → c 58 = 0 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k371 : c 46 = 2 → c 58 = 2 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k372 : c 47 = 0 → c 58 = 0 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k373 : c 47 = 2 → c 58 = 2 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k374 : c 48 = 2 → c 54 = 2 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k375 : c 48 = 1 → c 55 = 1 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k376 : c 48 = 2 → c 55 = 2 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k377 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k378 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k379 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k380 : c 49 = 0 → c 55 = 0 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k381 : c 49 = 1 → c 55 = 1 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k382 : c 49 = 2 → c 55 = 2 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k383 : c 55 = 0 → c 60 = 0 → False := fun hu hv => e128 (hu.trans hv.symm)
  have k384 : c 55 = 1 → c 60 = 1 → False := fun hu hv => e128 (hu.trans hv.symm)
  have k385 : c 55 = 2 → c 60 = 2 → False := fun hu hv => e128 (hu.trans hv.symm)
  have k386:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k387:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k205 a0 p0
  have k388:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k230 p0 a0
  have k389:c 44 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k231 p0 a0
  have k390:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k232 p0 a0
  have k391:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k235 a0 p0
  have k392:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k255 a0 p0
  have k393:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k269 a0 p0
  have k394:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k303 a0 p0
  have k395:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k308 a0 p0
  have k396:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k324 a0 p0
  have k397:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k348 a0 p0
  have k398:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k357 p0 a0
  have k399:c 54 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k358 p0 a0
  have k400:c 58 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k359 p0 a0
  have k401:c 51 = 2 → c 53 = 2 → c 50 ≠ 2 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k369 hu a0
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k366 p2 hu
   let p4:=nn (fun hu=>k85 hu p3 a2)
   let p5:=fun hu=>k288 hu p4
   let p6:=fun hu=>k396 hu
   let p7:=fun hu=>k387 hu
   let p8:=fun hu=>k207 hu a1
   let p9:=nn (fun hu=>k26 hu p7 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k247 hu a0
   let p12:=nn (fun hu=>k34 a3 hu p11)
   let p13:=fun hu=>k180 hu p12
   let p14:=fun hu=>k190 hu a5
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k182 p15 hu
   let p17:=fun hu=>k302 hu a0
   let p18:=nn (fun hu=>k51 p16 hu p17)
   let p19:=fun hu=>k298 p18 hu
   let p20:=fun hu=>k318 hu a5
   let p21:=nn (fun hu=>k57 hu p19 p20)
   let p22:=fun hu=>k313 p21 hu
   let p23:=fun hu=>k334 hu a1
   let p24:=nn (fun hu=>k61 p22 hu p23)
   let p25:=fun hu=>k330 p24 hu
   let p26:=nn (fun hu=>k68 p10 p25 hu)
   let p27:=fun hu=>k323 hu p26
   let p28:=nn (fun hu=>k59 hu p6 p27)
   let p29:=fun hu=>k325 p28 hu
   let p30:=nn (fun hu=>k81 p29 hu a4)
   let p31:=fun hu=>k218 hu p30
   let p32:=fun hu=>k216 hu p26
   let p33:=nn (fun hu=>k27 hu p31 p32)
   let p34:=fun hu=>k208 p33 hu
   let p35:=nn (fun hu=>k44 p34 hu a6)
   let p36:=fun hu=>k274 p35 hu
   let p37:=fun hu=>k211 p33 hu
   let p38:=fun hu=>k144 hu p4
   let p39:=fun hu=>k149 hu a0
   let p40:=nn (fun hu=>k10 p38 hu p39)
   let p41:=fun hu=>k142 p40 hu
   let p42:=nn (fun hu=>k58 p37 p41 hu)
   let p43:=fun hu=>k284 hu p42
   k45 p5 p36 p43
  have k402:c 5 = 1 → c 27 ≠ 0 → c 8 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a3)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k151 a0 hu
   let p4:=nn (fun hu=>k50 a1 p3 hu)
   let p5:=fun hu=>k178 hu p4
   k19 p2 a2 p5
  have k403:c 33 = 1 → c 4 ≠ 0 → c 10 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k10 a1 p3 hu)
   let p5:=fun hu=>k140 p4 hu
   k22 p2 a2 p5
  have k404:c 50 = 0 → c 25 ≠ 1 → c 33 ≠ 0 → c 10 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k45 p0 a1 hu)
   let p2:=fun hu=>k144 hu a0
   let p3:=fun hu=>k403 hu p2 a3 a4
   let p4:=nn (fun hu=>k58 a2 p3 hu)
   k284 p1 p4
  have k405:c 4 = 0 → c 28 ≠ 0 → c 10 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k87 p0 hu a3)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k22 p3 a2 hu)
   let p5:=fun hu=>k193 p4 hu
   k51 a1 p2 p5
  have k406:c 32 = 0 → c 51 ≠ 2 → c 39 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 2 → c 50 ≠ 2 → c 47 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k313 a0 hu
   let p2:=nn (fun hu=>k61 p1 hu a4)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k405 hu p0 p3 a1
   let p5:=fun hu=>k396 hu
   let p6:=fun hu=>k330 p2 hu
   let p7:=nn (fun hu=>k68 a2 p6 hu)
   let p8:=fun hu=>k323 hu p7
   let p9:=nn (fun hu=>k59 hu p5 p8)
   let p10:=fun hu=>k325 p9 hu
   let p11:=nn (fun hu=>k81 p10 hu a6)
   let p12:=fun hu=>k218 hu p11
   let p13:=fun hu=>k216 hu p7
   let p14:=nn (fun hu=>k27 hu p12 p13)
   let p15:=fun hu=>k211 p14 hu
   let p16:=fun hu=>k403 hu p4 p3 a3
   let p17:=nn (fun hu=>k58 p15 p16 hu)
   let p18:=fun hu=>k143 hu p17
   let p19:=nn (fun hu=>k10 p4 hu p18)
   let p20:=fun hu=>k208 p14 hu
   let p21:=nn (fun hu=>k44 p20 hu a7)
   let p22:=fun hu=>k274 p21 hu
   let p23:=fun hu=>k404 hu p22 p15 p3 a3
   let p24:=nn (fun hu=>k85 p23 hu a5)
   k145 p19 p24
  have k407:c 10 = 2 → c 4 ≠ 0 → c 28 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k51 hu a2 p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k10 a1 hu p3)
   let p5:=fun hu=>k148 p4 hu
   k87 p2 p5 a3
  have k408:c 27 = 1 → c 0 ≠ 1 → c 5 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a3)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k151 hu a0
   let p4:=nn (fun hu=>k12 a2 p3 hu)
   let p5:=fun hu=>k101 hu p4
   k2 p2 a1 p5
  have k409:c 13 = 1 → c 7 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k226 a0 hu
   let p5:=nn (fun hu=>k88 a2 p4 hu)
   let p6:=fun hu=>k307 hu p5
   k53 p2 p3 p6
  have k410:c 55 = 1 → c 21 = 1 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k392 hu
   let p2:=fun hu=>k393 hu
   let p3:=fun hu=>k398 hu
   let p4:=fun hu=>k399 hu
   let p5:=fun hu=>k390 hu
   let p6:=fun hu=>k375 hu a0
   let p7:=nn (fun hu=>k83 p5 p6 hu)
   let p8:=fun hu=>k374 p7 hu
   let p9:=nn (fun hu=>k90 hu p4 p8)
   let p10:=fun hu=>k155 hu p9
   let p11:=fun hu=>k259 a1 hu
   let p12:=fun hu=>k296 hu a4
   let p13:=nn (fun hu=>k48 hu p11 p12)
   let p14:=fun hu=>k291 p13 hu
   let p15:=fun hu=>k171 hu a1
   let p16:=fun hu=>k122 hu p7
   let p17:=fun hu=>k402 hu p14 p15 p16
   let p18:=nn (fun hu=>k12 p10 p17 hu)
   let p19:=fun hu=>k154 p18 hu
   let p20:=nn (fun hu=>k78 hu p3 p19)
   let p21:=fun hu=>k327 hu p20
   let p22:=fun hu=>k105 hu p13
   let p23:=fun hu=>k101 hu p18
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k111 p24 hu
   let p26:=nn (fun hu=>k60 p21 p25 hu)
   let p27:=fun hu=>k268 hu p26
   let p28:=nn (fun hu=>k41 hu p2 p27)
   let p29:=fun hu=>k250 hu p28
   let p30:=fun hu=>k103 p24 hu
   let p31:=nn (fun hu=>k35 p29 p30 hu)
   let p32:=fun hu=>k249 p31 hu
   let p33:=nn (fun hu=>k36 hu p1 p32)
   let p34:=fun hu=>k256 p33 hu
   let p35:=fun hu=>k109 p24 hu
   let p36:=fun hu=>k318 hu a4
   let p37:=nn (fun hu=>k57 hu p35 p36)
   let p38:=fun hu=>k313 p37 hu
   let p39:=fun hu=>k254 p31 hu
   let p40:=nn (fun hu=>k61 p38 hu p39)
   let p41:=fun hu=>k333 p40 hu
   let p42:=nn (fun hu=>k89 p34 p41 hu)
   let p43:=fun hu=>k207 hu p42
   let p44:=nn (fun hu=>k26 hu p0 p43)
   let p45:=fun hu=>k395 hu
   let p46:=fun hu=>k388 hu
   let p47:=fun hu=>k243 hu a0
   let p48:=nn (fun hu=>k33 p46 p47 hu)
   let p49:=fun hu=>k240 p48 hu
   let p50:=nn (fun hu=>k54 hu p45 p49)
   let p51:=fun hu=>k309 p50 hu
   let p52:=fun hu=>k381 hu a0
   let p53:=nn (fun hu=>k84 p51 p52 hu)
   let p54:=fun hu=>k379 p53 hu
   let p55:=fun hu=>k401 hu p42 p54 a2 a3 a4 a5
   let p56:=fun hu=>k347 hu p42
   let p57:=nn (fun hu=>k406 p37 p55 hu p56 p39 p54 a3 a5)
   k203 p44 p57
  have k411:c 50 ≠ 2 → c 19 = 2 → c 32 = 0 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k392 hu
   let p2:=fun hu=>k249 a1 hu
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k256 p3 hu
   let p5:=fun hu=>k313 a2 hu
   let p6:=fun hu=>k254 a1 hu
   let p7:=nn (fun hu=>k61 p5 hu p6)
   let p8:=fun hu=>k333 p7 hu
   let p9:=nn (fun hu=>k89 p4 p8 hu)
   let p10:=fun hu=>k207 hu p9
   let p11:=nn (fun hu=>k26 hu p0 p10)
   let p12:=fun hu=>k401 hu p9 a0 a3 a4 a5 a6
   let p13:=fun hu=>k347 hu p9
   let p14:=nn (fun hu=>k406 a2 p12 hu p13 p6 a0 a4 a6)
   k203 p11 p14
  have k412:c 19 = 2 → c 32 = 0 → c 49 ≠ 0 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k281 hu a6
   let p1:=nn (fun hu=>k411 hu a0 a1 a3 a4 a5 p0)
   let p2:=fun hu=>k379 hu p1
   let p3:=nn (fun hu=>k84 a2 hu p2)
   let p4:=fun hu=>k361 hu p3
   let p5:=fun hu=>k365 hu a6
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=fun hu=>k290 hu p1
   let p9:=nn (fun hu=>k45 p7 hu p8)
   let p10:=fun hu=>k274 hu p9
   let p11:=nn (fun hu=>k44 hu p10 p0)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k387 hu
   let p14:=fun hu=>k392 hu
   let p15:=fun hu=>k249 a0 hu
   let p16:=nn (fun hu=>k36 hu p14 p15)
   let p17:=fun hu=>k256 p16 hu
   let p18:=fun hu=>k313 a1 hu
   let p19:=fun hu=>k254 a0 hu
   let p20:=nn (fun hu=>k61 p18 hu p19)
   let p21:=fun hu=>k333 p20 hu
   let p22:=nn (fun hu=>k89 p17 p21 hu)
   let p23:=fun hu=>k207 hu p22
   let p24:=nn (fun hu=>k26 hu p13 p23)
   let p25:=fun hu=>k203 p24 hu
   let p26:=fun hu=>k330 p20 hu
   let p27:=nn (fun hu=>k68 p25 p26 hu)
   let p28:=fun hu=>k216 hu p27
   let p29:=nn (fun hu=>k27 p12 hu p28)
   let p30:=fun hu=>k396 hu
   let p31:=fun hu=>k323 hu p27
   let p32:=nn (fun hu=>k59 hu p30 p31)
   let p33:=fun hu=>k325 p32 hu
   let p34:=nn (fun hu=>k81 p33 hu a4)
   k218 p29 p34
  have k413:c 53 = 2 → c 19 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k257 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k334 hu a0
   let p5:=nn (fun hu=>k61 a2 hu p4)
   let p6:=fun hu=>k253 hu p5
   k35 p3 p6 a1
  have k414:c 5 = 2 → c 35 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k154 a0 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k101 hu a0
   let p5:=nn (fun hu=>k2 a2 hu p4)
   let p6:=fun hu=>k111 p5 hu
   k60 p3 p6 a1
  have k415:c 31 = 1 → c 2 ≠ 1 → c 23 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a3)
   let p2:=fun hu=>k123 hu p1
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k42 a2 p3 hu)
   let p5:=fun hu=>k131 hu p4
   k7 p2 a1 p5
  have k416:c 5 = 0 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k112 hu a0
   let p2:=nn (fun hu=>k5 p1 hu a1)
   let p3:=fun hu=>k121 p2 hu
   let p4:=fun hu=>k155 a0 hu
   let p5:=fun hu=>k399 hu
   let p6:=nn (fun hu=>k90 p4 p5 hu)
   let p7:=fun hu=>k374 hu p6
   k83 p0 p3 p7
  have k417:c 7 ≠ 2 → c 57 = 2 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k239 hu a1
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k236 p3 hu
   let p5:=fun hu=>k409 hu a0 p4
   let p6:=fun hu=>k229 hu a1
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k220 p7 hu
   let p9:=fun hu=>k266 hu a4
   let p10:=nn (fun hu=>k37 p8 hu p9)
   let p11:=fun hu=>k233 p3 hu
   let p12:=fun hu=>k281 hu a4
   let p13:=fun hu=>k410 hu p10 p11 a2 a3 p12
   let p14:=fun hu=>k385 hu a4
   let p15:=nn (fun hu=>k91 hu p13 p14)
   let p16:=fun hu=>k310 hu p15
   let p17:=fun hu=>k165 hu p7
   let p18:=nn (fun hu=>k17 p17 hu a0)
   let p19:=fun hu=>k127 hu p18
   let p20:=fun hu=>k223 p7 hu
   let p21:=fun hu=>k164 hu a4
   let p22:=fun hu=>k415 hu p19 p20 p21
   let p23:=nn (fun hu=>k55 p16 p22 hu)
   let p24:=fun hu=>k120 hu p23
   let p25:=fun hu=>k416 hu p24
   let p26:=fun hu=>k259 p10 hu
   let p27:=fun hu=>k296 hu a3
   let p28:=nn (fun hu=>k48 hu p26 p27)
   let p29:=fun hu=>k291 p28 hu
   let p30:=fun hu=>k171 hu p10
   let p31:=fun hu=>k402 hu p29 p30 p24
   let p32:=nn (fun hu=>k12 p25 p31 hu)
   let p33:=fun hu=>k105 hu p28
   let p34:=nn (fun hu=>k414 p32 hu p33)
   let p35:=fun hu=>k268 hu p34
   let p36:=nn (fun hu=>k41 hu p0 p35)
   let p37:=fun hu=>k250 hu p36
   let p38:=fun hu=>k101 hu p32
   let p39:=nn (fun hu=>k2 p33 hu p38)
   let p40:=fun hu=>k103 p39 hu
   let p41:=fun hu=>k109 p39 hu
   let p42:=fun hu=>k318 hu a3
   let p43:=nn (fun hu=>k57 hu p41 p42)
   let p44:=fun hu=>k380 hu p15
   let p45:=fun hu=>k412 hu p43 p44 p11 a2 a3 a4
   k35 p37 p40 p45
  have k418:c 31 = 2 → c 23 ≠ 0 → c 17 ≠ 0 → c 13 ≠ 2 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k120 hu a0
   let p2:=fun hu=>k416 hu p1
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k42 a1 hu p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=nn (fun hu=>k30 hu p5 a3)
   let p7:=fun hu=>k220 p6 hu
   let p8:=fun hu=>k266 hu a6
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k259 p9 hu
   let p11:=fun hu=>k296 hu a5
   let p12:=nn (fun hu=>k48 hu p10 p11)
   let p13:=fun hu=>k291 p12 hu
   let p14:=fun hu=>k174 hu p4
   let p15:=fun hu=>k402 hu p13 p14 p1
   let p16:=nn (fun hu=>k12 p2 p15 hu)
   let p17:=fun hu=>k105 hu p12
   let p18:=nn (fun hu=>k414 p16 hu p17)
   let p19:=fun hu=>k268 hu p18
   let p20:=nn (fun hu=>k41 hu p0 p19)
   let p21:=fun hu=>k250 hu p20
   let p22:=fun hu=>k101 hu p16
   let p23:=nn (fun hu=>k2 p17 hu p22)
   let p24:=fun hu=>k103 p23 hu
   let p25:=fun hu=>k109 p23 hu
   let p26:=fun hu=>k318 hu a5
   let p27:=nn (fun hu=>k57 hu p25 p26)
   let p28:=fun hu=>k281 hu a6
   let p29:=fun hu=>k410 hu p9 a2 a4 a5 p28
   let p30:=fun hu=>k312 a0 hu
   let p31:=nn (fun hu=>k91 hu p29 p30)
   let p32:=fun hu=>k380 hu p31
   let p33:=fun hu=>k412 hu p27 p32 a2 a4 a5 a6
   k35 p21 p24 p33
  have k419:c 57 = 2 → c 58 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k373 hu a1
   let p2:=nn (fun hu=>k417 hu a0 p1 a2 a3)
   let p3:=fun hu=>k169 p2 hu
   let p4:=nn (fun hu=>k53 hu p0 p3)
   let p5:=fun hu=>k304 p4 hu
   let p6:=fun hu=>k371 hu a1
   let p7:=nn (fun hu=>k79 p5 hu p6)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k128 hu p2
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k129 p10 hu
   let p12:=fun hu=>k164 hu a3
   let p13:=fun hu=>k415 hu p8 p11 p12
   let p14:=fun hu=>k391 hu
   let p15:=fun hu=>k239 hu a0
   let p16:=nn (fun hu=>k32 hu p14 p15)
   let p17:=fun hu=>k233 p16 hu
   let p18:=fun hu=>k229 hu a0
   let p19:=fun hu=>k418 hu p11 p17 p18 p1 a2 a3
   let p20:=nn (fun hu=>k55 hu p13 p19)
   let p21:=fun hu=>k310 p20 hu
   let p22:=fun hu=>k385 hu a3
   let p23:=nn (fun hu=>k91 p21 hu p22)
   let p24:=fun hu=>k281 hu a3
   let p25:=fun hu=>k410 p23 hu p17 p1 a2 p24
   let p26:=fun hu=>k266 hu a3
   let p27:=nn (fun hu=>k37 hu p25 p26)
   let p28:=fun hu=>k170 hu p27
   let p29:=fun hu=>k118 hu p20
   let p30:=fun hu=>k390 hu
   let p31:=fun hu=>k375 hu p23
   let p32:=nn (fun hu=>k83 p30 p31 hu)
   let p33:=fun hu=>k122 hu p32
   let p34:=nn (fun hu=>k5 p29 hu p33)
   let p35:=fun hu=>k116 p34 hu
   let p36:=nn (fun hu=>k19 p28 p35 hu)
   let p37:=fun hu=>k220 hu p27
   let p38:=nn (fun hu=>k30 p37 hu p18)
   let p39:=fun hu=>k224 p38 hu
   let p40:=nn (fun hu=>k42 p11 p39 hu)
   k175 p36 p40
  have k420:c 57 = 0 → c 17 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a2)
   let p2:=fun hu=>k180 p1 hu
   let p3:=fun hu=>k238 hu a0
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k32 p3 p4 hu)
   let p6:=fun hu=>k234 p5 hu
   k34 a1 p2 p6
  have k421:c 17 ≠ 0 → c 23 ≠ 0 → c 13 ≠ 0 → c 31 ≠ 2 → c 58 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k190 hu a5
   let p1:=fun hu=>k420 hu a0 p0
   let p2:=fun hu=>k419 hu a4 a5 a6
   let p3:=nn (fun hu=>k93 p1 hu p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k30 a2 p4 hu)
   let p6:=fun hu=>k225 p5 hu
   let p7:=nn (fun hu=>k42 a1 hu p6)
   let p8:=fun hu=>k271 p7 hu
   let p9:=nn (fun hu=>k55 hu p8 a3)
   let p10:=fun hu=>k338 hu p3
   let p11:=fun hu=>k342 hu a5
   let p12:=nn (fun hu=>k65 hu p10 p11)
   let p13:=fun hu=>k261 hu p12
   let p14:=fun hu=>k266 hu a6
   let p15:=nn (fun hu=>k37 p13 hu p14)
   let p16:=fun hu=>k373 hu a4
   let p17:=fun hu=>k281 hu a6
   let p18:=fun hu=>k410 hu p15 a0 p16 a5 p17
   let p19:=fun hu=>k385 hu a6
   let p20:=nn (fun hu=>k91 hu p18 p19)
   k310 p9 p20
  have k422:c 4 = 1 → c 38 ≠ 1 → c 39 ≠ 0 → c 41 ≠ 0 → c 10 ≠ 0 → c 47 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k22 a4 p0 hu)
   let p2:=fun hu=>k202 p1 hu
   let p3:=nn (fun hu=>k72 a3 hu p2)
   let p4:=fun hu=>k277 hu p3
   let p5:=nn (fun hu=>k44 hu p4 a6)
   let p6:=fun hu=>k208 hu p5
   let p7:=fun hu=>k199 p1 hu
   let p8:=nn (fun hu=>k67 hu a1 p7)
   let p9:=fun hu=>k319 hu p8
   let p10:=fun hu=>k142 a0 hu
   let p11:=nn (fun hu=>k58 p9 p10 hu)
   let p12:=fun hu=>k213 hu p11
   let p13:=nn (fun hu=>k27 p6 hu p12)
   let p14:=fun hu=>k215 p13 hu
   let p15:=fun hu=>k355 p3 hu
   let p16:=nn (fun hu=>k81 hu p15 a5)
   let p17:=fun hu=>k325 hu p16
   let p18:=fun hu=>k396 hu
   let p19:=nn (fun hu=>k59 p17 p18 hu)
   let p20:=fun hu=>k323 p19 hu
   k68 a2 p14 p20
  have k423:c 36 = 0 → c 53 ≠ 2 → c 41 ≠ 0 → c 49 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 47 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k332 a0 hu
   let p1:=nn (fun hu=>k89 p0 hu a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k329 a0 hu
   let p4:=fun hu=>k281 hu a8
   let p5:=fun hu=>k422 hu p2 p3 a2 a4 a7 p4
   let p6:=nn (fun hu=>k10 hu p5 a5)
   let p7:=fun hu=>k144 p6 hu
   let p8:=nn (fun hu=>k85 p7 a6 hu)
   let p9:=fun hu=>k379 hu p8
   let p10:=nn (fun hu=>k84 a3 hu p9)
   let p11:=fun hu=>k361 hu p10
   let p12:=fun hu=>k365 hu a8
   let p13:=nn (fun hu=>k76 hu p11 p12)
   let p14:=fun hu=>k285 hu p13
   let p15:=fun hu=>k290 hu p8
   let p16:=nn (fun hu=>k45 p14 hu p15)
   let p17:=fun hu=>k274 hu p16
   let p18:=nn (fun hu=>k44 hu p17 p4)
   let p19:=fun hu=>k208 hu p18
   let p20:=fun hu=>k141 p6 hu
   let p21:=fun hu=>k283 p16 hu
   let p22:=nn (fun hu=>k58 p20 p21 hu)
   let p23:=fun hu=>k213 hu p22
   let p24:=nn (fun hu=>k27 p19 hu p23)
   let p25:=fun hu=>k218 p24 hu
   let p26:=nn (fun hu=>k81 hu p25 a7)
   let p27:=fun hu=>k325 hu p26
   let p28:=fun hu=>k396 hu
   let p29:=fun hu=>k215 p24 hu
   let p30:=nn (fun hu=>k68 p3 p29 hu)
   let p31:=fun hu=>k323 hu p30
   k59 p27 p28 p31
  have k424:c 36 = 2 → c 49 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k22 a2 hu p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k139 hu p1
   let p4:=nn (fun hu=>k10 hu p3 a3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k144 p4 hu
   let p7:=nn (fun hu=>k85 p6 a4 hu)
   let p8:=fun hu=>k379 hu p7
   let p9:=nn (fun hu=>k84 a1 hu p8)
   let p10:=fun hu=>k361 hu p9
   let p11:=fun hu=>k365 hu a5
   let p12:=nn (fun hu=>k76 hu p10 p11)
   let p13:=fun hu=>k285 hu p12
   let p14:=fun hu=>k290 hu p7
   let p15:=nn (fun hu=>k45 p13 hu p14)
   let p16:=fun hu=>k283 p15 hu
   let p17:=nn (fun hu=>k58 p5 p16 hu)
   let p18:=fun hu=>k321 p17 hu
   let p19:=nn (fun hu=>k67 hu p2 p18)
   let p20:=fun hu=>k343 p19 hu
   let p21:=fun hu=>k274 hu p15
   let p22:=fun hu=>k281 hu a5
   let p23:=nn (fun hu=>k44 hu p21 p22)
   let p24:=fun hu=>k208 hu p23
   let p25:=fun hu=>k213 hu p17
   let p26:=nn (fun hu=>k27 p24 hu p25)
   let p27:=fun hu=>k215 p26 hu
   let p28:=fun hu=>k331 a0 hu
   k68 p20 p27 p28
  have k425:c 39 = 1 → c 24 = 0 → c 38 ≠ 2 → c 39 ≠ 0 → c 41 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 47 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k273 a1 hu
   let p1:=fun hu=>k344 hu a0
   let p2:=fun hu=>k422 hu p1 a3 a4 a5 a8 a9
   let p3:=nn (fun hu=>k10 hu p2 a6)
   let p4:=fun hu=>k141 p3 hu
   let p5:=fun hu=>k208 hu a1
   let p6:=fun hu=>k215 hu a0
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k213 p7 hu
   let p9:=nn (fun hu=>k58 p4 hu p8)
   let p10:=fun hu=>k283 hu p9
   let p11:=fun hu=>k144 p3 hu
   let p12:=nn (fun hu=>k85 p11 a7 hu)
   let p13:=fun hu=>k290 hu p12
   k45 p0 p10 p13
  have k426:c 24 = 0 → c 38 ≠ 2 → c 39 ≠ 0 → c 41 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 47 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k425 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k68 a2 p1 hu)
   let p3:=fun hu=>k323 hu p2
   let p4:=nn (fun hu=>k59 hu p0 p3)
   let p5:=fun hu=>k325 p4 hu
   let p6:=fun hu=>k208 hu a0
   let p7:=fun hu=>k216 hu p2
   let p8:=nn (fun hu=>k27 p6 hu p7)
   let p9:=fun hu=>k218 p8 hu
   k81 p5 p9 a7
  have k427:c 55 = 0 → c 36 ≠ 1 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k380 hu a0
   let p1:=fun hu=>k424 hu p0 a2 a3 a4 a7
   let p2:=nn (fun hu=>k61 hu a1 p1)
   let p3:=fun hu=>k310 hu a0
   let p4:=nn (fun hu=>k55 p3 hu a5)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k164 hu a7
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k159 p7 hu
   let p9:=nn (fun hu=>k423 p2 hu p8 p0 a2 a3 a4 a6 a7)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k329 p2 hu
   let p12:=fun hu=>k281 hu a7
   let p13:=fun hu=>k426 hu p10 p11 p8 a2 a3 a4 a6 p12
   let p14:=nn (fun hu=>k44 p13 hu p12)
   let p15:=fun hu=>k274 p14 hu
   let p16:=fun hu=>k277 p14 hu
   let p17:=nn (fun hu=>k72 p8 p16 hu)
   let p18:=fun hu=>k202 hu p17
   let p19:=nn (fun hu=>k22 a2 hu p18)
   let p20:=fun hu=>k139 hu p19
   let p21:=nn (fun hu=>k10 hu p20 a3)
   let p22:=fun hu=>k144 p21 hu
   let p23:=nn (fun hu=>k85 p22 a4 hu)
   let p24:=fun hu=>k290 hu p23
   let p25:=nn (fun hu=>k45 hu p15 p24)
   let p26:=fun hu=>k285 p25 hu
   let p27:=fun hu=>k379 hu p23
   let p28:=nn (fun hu=>k84 p0 hu p27)
   let p29:=fun hu=>k361 hu p28
   let p30:=fun hu=>k365 hu a7
   k76 p26 p29 p30
  have k428:c 17 = 0 → c 31 ≠ 2 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 hu a0
   let p1:=fun hu=>k190 hu a3
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k245 a0 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k135 hu a0
   let p7:=fun hu=>k386 hu
   let p8:=nn (fun hu=>k9 p6 p7 hu)
   let p9:=fun hu=>k137 p8 hu
   let p10:=nn (fun hu=>k77 p5 hu p9)
   let p11:=fun hu=>k368 p10 hu
   let p12:=nn (fun hu=>k87 p4 p11 hu)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k51 hu p3 p13)
   let p15:=fun hu=>k297 p14 hu
   let p16:=fun hu=>k318 hu a3
   let p17:=nn (fun hu=>k57 p15 hu p16)
   let p18:=fun hu=>k314 p17 hu
   let p19:=fun hu=>k395 hu
   let p20:=fun hu=>k388 hu
   let p21:=fun hu=>k191 hu p14
   let p22:=fun hu=>k149 hu p12
   let p23:=fun hu=>k366 p10 hu
   let p24:=fun hu=>k427 hu p18 p21 p22 p23 a1 a2 a4
   let p25:=fun hu=>k385 hu a4
   let p26:=nn (fun hu=>k91 p24 hu p25)
   let p27:=fun hu=>k243 hu p26
   let p28:=nn (fun hu=>k33 p20 p27 hu)
   let p29:=fun hu=>k240 p28 hu
   let p30:=nn (fun hu=>k54 hu p19 p29)
   let p31:=fun hu=>k309 p30 hu
   let p32:=fun hu=>k424 hu p31 p21 p22 p23 a4
   let p33:=nn (fun hu=>k61 hu p18 p32)
   let p34:=fun hu=>k329 p33 hu
   let p35:=fun hu=>k381 hu p26
   let p36:=nn (fun hu=>k84 p31 p35 hu)
   let p37:=fun hu=>k379 p36 hu
   let p38:=nn (fun hu=>k85 hu p23 p37)
   let p39:=fun hu=>k311 hu p26
   let p40:=nn (fun hu=>k55 hu p39 a1)
   let p41:=fun hu=>k156 hu p40
   let p42:=fun hu=>k164 hu a4
   let p43:=nn (fun hu=>k14 p41 hu p42)
   let p44:=fun hu=>k160 p43 hu
   let p45:=fun hu=>k144 hu p38
   let p46:=nn (fun hu=>k10 p45 hu p22)
   let p47:=fun hu=>k139 p46 hu
   let p48:=nn (fun hu=>k22 p21 p47 hu)
   let p49:=fun hu=>k202 p48 hu
   let p50:=nn (fun hu=>k72 hu p44 p49)
   let p51:=fun hu=>k276 hu p50
   let p52:=fun hu=>k281 hu a4
   let p53:=nn (fun hu=>k44 p51 hu p52)
   let p54:=fun hu=>k274 p53 hu
   let p55:=fun hu=>k199 p48 hu
   let p56:=nn (fun hu=>k404 p38 p54 hu p47 p55)
   let p57:=fun hu=>k319 p56 hu
   let p58:=nn (fun hu=>k67 p57 hu p55)
   let p59:=fun hu=>k344 p58 hu
   let p60:=fun hu=>k211 hu p56
   let p61:=fun hu=>k209 hu p53
   let p62:=nn (fun hu=>k27 p60 p61 hu)
   let p63:=fun hu=>k216 p62 hu
   k68 p34 p59 p63
  have k429:c 5 = 2 → c 49 ≠ 0 → c 0 ≠ 0 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k393 hu
   let p1:=nn (fun hu=>k414 a0 hu a2)
   let p2:=fun hu=>k268 hu p1
   let p3:=nn (fun hu=>k41 hu p0 p2)
   let p4:=fun hu=>k250 hu p3
   let p5:=fun hu=>k101 hu a0
   let p6:=nn (fun hu=>k2 a2 hu p5)
   let p7:=fun hu=>k103 p6 hu
   let p8:=fun hu=>k109 p6 hu
   let p9:=fun hu=>k318 hu a5
   let p10:=nn (fun hu=>k57 hu p8 p9)
   let p11:=fun hu=>k412 hu p10 a1 a3 a4 a5 a6
   k35 p4 p7 p11
  have k430:c 23 ≠ 0 → c 31 ≠ 2 → c 58 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu a2
   let p1:=fun hu=>k428 hu a1 p0 a3 a4
   let p2:=nn (fun hu=>k421 p1 a0 hu a1 a2 a3 a4)
   let p3:=fun hu=>k220 p2 hu
   let p4:=fun hu=>k266 hu a4
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k281 hu a4
   let p7:=fun hu=>k410 hu p5 p1 p0 a3 p6
   let p8:=fun hu=>k385 hu a4
   let p9:=nn (fun hu=>k91 hu p7 p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=nn (fun hu=>k55 p10 hu a1)
   let p12:=fun hu=>k164 hu a4
   let p13:=nn (fun hu=>k415 p11 hu a0 p12)
   let p14:=fun hu=>k133 p13 hu
   let p15:=fun hu=>k371 hu a2
   let p16:=nn (fun hu=>k79 hu p14 p15)
   let p17:=fun hu=>k304 hu p16
   let p18:=fun hu=>k394 hu
   let p19:=fun hu=>k165 hu p2
   let p20:=fun hu=>k127 p13 hu
   let p21:=nn (fun hu=>k17 p19 p20 hu)
   let p22:=fun hu=>k169 p21 hu
   k53 p17 p18 p22
  have k431:c 31 ≠ 2 → c 58 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k430 hu a0 a1 a2 a3)
   let p1:=fun hu=>k173 hu p0
   let p2:=fun hu=>k373 hu a1
   let p3:=fun hu=>k428 hu a0 p2 a2 a3
   let p4:=fun hu=>k190 hu a2
   let p5:=fun hu=>k420 hu p3 p4
   let p6:=fun hu=>k419 hu a1 a2 a3
   let p7:=nn (fun hu=>k93 p5 hu p6)
   let p8:=fun hu=>k338 hu p7
   let p9:=fun hu=>k342 hu a2
   let p10:=nn (fun hu=>k65 hu p8 p9)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k266 hu a3
   let p13:=nn (fun hu=>k37 p11 hu p12)
   let p14:=fun hu=>k171 hu p13
   let p15:=nn (fun hu=>k19 p1 p14 hu)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k416 hu p16
   let p18:=fun hu=>k259 p13 hu
   let p19:=fun hu=>k296 hu a2
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k291 p20 hu
   let p22:=fun hu=>k402 hu p21 p14 p16
   let p23:=fun hu=>k270 p0 hu
   let p24:=nn (fun hu=>k55 p23 hu a0)
   let p25:=fun hu=>k311 p24 hu
   let p26:=fun hu=>k385 hu a3
   let p27:=nn (fun hu=>k91 hu p25 p26)
   let p28:=fun hu=>k380 hu p27
   let p29:=fun hu=>k105 hu p20
   let p30:=fun hu=>k429 hu p28 p29 p3 p2 a2 a3
   k12 p17 p22 p30
  have k432:c 17 ≠ 0 → c 58 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k431 hu a1 a2 a3)
   let p1:=fun hu=>k120 hu p0
   let p2:=fun hu=>k416 hu p1
   let p3:=fun hu=>k190 hu a2
   let p4:=fun hu=>k420 hu a0 p3
   let p5:=fun hu=>k419 hu a1 a2 a3
   let p6:=nn (fun hu=>k93 p4 hu p5)
   let p7:=fun hu=>k338 hu p6
   let p8:=fun hu=>k342 hu a2
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k261 hu p9
   let p11:=fun hu=>k266 hu a3
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k259 p12 hu
   let p14:=fun hu=>k296 hu a2
   let p15:=nn (fun hu=>k48 hu p13 p14)
   let p16:=fun hu=>k291 p15 hu
   let p17:=fun hu=>k171 hu p12
   let p18:=fun hu=>k402 hu p16 p17 p1
   let p19:=fun hu=>k373 hu a1
   let p20:=fun hu=>k281 hu a3
   let p21:=fun hu=>k410 hu p12 a0 p19 a2 p20
   let p22:=fun hu=>k385 hu a3
   let p23:=nn (fun hu=>k91 hu p21 p22)
   let p24:=fun hu=>k380 hu p23
   let p25:=fun hu=>k105 hu p15
   let p26:=fun hu=>k429 hu p24 p25 a0 p19 a2 a3
   k12 p2 p18 p26
  have k433:c 41 ≠ 0 → c 36 = 0 → c 49 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 47 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k423 a1 hu a0 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k347 hu p0
   let p2:=fun hu=>k329 a1 hu
   let p3:=fun hu=>k281 hu a7
   let p4:=fun hu=>k426 hu p1 p2 a0 a3 a4 a5 a6 p3
   let p5:=nn (fun hu=>k44 p4 hu p3)
   let p6:=fun hu=>k274 p5 hu
   let p7:=fun hu=>k277 p5 hu
   let p8:=nn (fun hu=>k72 a0 p7 hu)
   let p9:=fun hu=>k202 hu p8
   let p10:=nn (fun hu=>k22 a3 hu p9)
   let p11:=fun hu=>k139 hu p10
   let p12:=nn (fun hu=>k10 hu p11 a4)
   let p13:=fun hu=>k144 p12 hu
   let p14:=nn (fun hu=>k85 p13 a5 hu)
   let p15:=fun hu=>k290 hu p14
   let p16:=nn (fun hu=>k45 hu p6 p15)
   let p17:=fun hu=>k285 p16 hu
   let p18:=fun hu=>k379 hu p14
   let p19:=nn (fun hu=>k84 a2 hu p18)
   let p20:=fun hu=>k361 hu p19
   let p21:=fun hu=>k365 hu a7
   k76 p17 p20 p21
  have k434:c 50 = 2 → c 25 ≠ 1 → c 49 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a0
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k379 hu a0
   let p4:=nn (fun hu=>k84 a2 hu p3)
   let p5:=fun hu=>k361 hu p4
   k76 p2 p5 a3
  have k435:c 49 ≠ 0 → c 36 ≠ 1 → c 10 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 1 → c 47 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k424 hu a0 a2 a3 a4 a6
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k329 p1 hu
   let p3:=nn (fun hu=>k433 hu p1 a0 a2 a3 a4 a5 a6)
   let p4:=fun hu=>k276 hu p3
   let p5:=fun hu=>k281 hu a6
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k365 hu a6
   let p9:=fun hu=>k434 hu p7 a0 p8
   let p10:=nn (fun hu=>k85 hu a4 p9)
   let p11:=fun hu=>k144 hu p10
   let p12:=nn (fun hu=>k10 p11 hu a3)
   let p13:=fun hu=>k142 p12 hu
   let p14:=fun hu=>k288 hu p10
   let p15:=nn (fun hu=>k45 p14 p7 hu)
   let p16:=fun hu=>k284 p15 hu
   let p17:=nn (fun hu=>k58 hu p13 p16)
   let p18:=fun hu=>k319 p17 hu
   let p19:=fun hu=>k139 p12 hu
   let p20:=nn (fun hu=>k22 a2 p19 hu)
   let p21:=fun hu=>k199 p20 hu
   let p22:=nn (fun hu=>k67 p18 hu p21)
   let p23:=fun hu=>k344 p22 hu
   let p24:=fun hu=>k211 hu p17
   let p25:=fun hu=>k209 hu p6
   let p26:=nn (fun hu=>k27 p24 p25 hu)
   let p27:=fun hu=>k216 p26 hu
   k68 p2 p23 p27
  have k436:c 49 = 0 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k360 hu a0
   let p2:=nn (fun hu=>k76 p1 hu a1)
   let p3:=fun hu=>k241 hu p2
   let p4:=fun hu=>k309 hu a0
   let p5:=fun hu=>k395 hu
   let p6:=nn (fun hu=>k54 p4 p5 hu)
   let p7:=fun hu=>k240 hu p6
   k33 p0 p3 p7
  have k437:c 55 = 1 → c 31 ≠ 1 → c 2 ≠ 1 → c 5 ≠ 2 → c 57 ≠ 0 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k281 hu a8
   let p1:=fun hu=>k410 a0 hu a5 a6 a7 p0
   let p2:=fun hu=>k266 hu a8
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=fun hu=>k342 hu a7
   let p6:=nn (fun hu=>k65 p4 hu p5)
   let p7:=fun hu=>k338 p6 hu
   let p8:=nn (fun hu=>k93 a4 p7 hu)
   let p9:=nn (fun hu=>k417 hu p8 a6 a7 a8)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k7 hu a2 p10)
   let p12:=fun hu=>k390 hu
   let p13:=fun hu=>k375 hu a0
   let p14:=nn (fun hu=>k83 p12 p13 hu)
   let p15:=fun hu=>k122 hu p14
   let p16:=fun hu=>k416 hu p15
   let p17:=nn (fun hu=>k12 p16 hu a3)
   let p18:=fun hu=>k113 hu p17
   let p19:=nn (fun hu=>k5 hu p18 p15)
   let p20:=fun hu=>k118 p19 hu
   let p21:=nn (fun hu=>k55 p20 a1 hu)
   let p22:=fun hu=>k229 hu p8
   let p23:=nn (fun hu=>k418 p21 hu a5 p22 a6 a7 a8)
   k129 p11 p23
  have k438:c 57 = 2 → c 31 = 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k418 a1 hu a3 p0 a4 a5 a6)
   let p2:=fun hu=>k129 hu p1
   let p3:=nn (fun hu=>k417 hu a0 a4 a5 a6)
   let p4:=fun hu=>k128 hu p3
   k7 p2 a2 p4
  have k439:c 10 ≠ 0 → c 4 ≠ 2 → c 47 ≠ 2 → c 50 ≠ 1 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu a5
   let p1:=fun hu=>k436 hu p0
   let p2:=nn (fun hu=>k435 p1 hu a0 a1 a3 a2 a5)
   let p3:=fun hu=>k314 hu p2
   let p4:=fun hu=>k318 hu a4
   let p5:=nn (fun hu=>k57 hu p3 p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k195 hu p2
   let p8:=nn (fun hu=>k22 a0 p7 hu)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k51 p6 hu p9)
   let p11:=fun hu=>k183 hu p10
   let p12:=fun hu=>k190 hu a4
   let p13:=nn (fun hu=>k21 hu p11 p12)
   let p14:=fun hu=>k185 p13 hu
   let p15:=fun hu=>k400 hu
   let p16:=fun hu=>k179 p13 hu
   let p17:=fun hu=>k432 p16 hu a4 a5
   let p18:=nn (fun hu=>k95 hu p15 p17)
   let p19:=fun hu=>k372 hu p18
   let p20:=nn (fun hu=>k81 p19 hu a2)
   let p21:=fun hu=>k355 hu p20
   let p22:=fun hu=>k202 p8 hu
   let p23:=nn (fun hu=>k72 hu p21 p22)
   let p24:=fun hu=>k159 hu p23
   let p25:=fun hu=>k164 hu a5
   let p26:=nn (fun hu=>k14 p24 hu p25)
   let p27:=fun hu=>k157 p26 hu
   let p28:=fun hu=>k124 hu p26
   let p29:=fun hu=>k108 hu p5
   let p30:=fun hu=>k429 hu p1 p29 p16 a2 a4 a5
   let p31:=fun hu=>k437 hu p27 p28 p30 p14 p16 a2 a4 a5
   let p32:=fun hu=>k385 hu a5
   let p33:=nn (fun hu=>k91 hu p31 p32)
   let p34:=fun hu=>k310 hu p33
   let p35:=nn (fun hu=>k55 p34 p27 hu)
   let p36:=fun hu=>k438 hu p35 p28 p16 a2 a4 a5
   let p37:=nn (fun hu=>k93 p14 hu p36)
   let p38:=fun hu=>k338 hu p37
   let p39:=fun hu=>k342 hu a4
   let p40:=nn (fun hu=>k65 hu p38 p39)
   let p41:=fun hu=>k261 hu p40
   let p42:=fun hu=>k266 hu a5
   let p43:=nn (fun hu=>k37 p41 hu p42)
   let p44:=fun hu=>k259 p43 hu
   let p45:=fun hu=>k296 hu a4
   let p46:=nn (fun hu=>k48 hu p44 p45)
   let p47:=fun hu=>k120 hu p35
   let p48:=fun hu=>k416 hu p47
   let p49:=nn (fun hu=>k12 p48 hu p30)
   let p50:=fun hu=>k171 hu p43
   let p51:=nn (fun hu=>k402 p49 hu p50 p47)
   k291 p46 p51
  have k440:c 1 ≠ 2 → c 5 ≠ 2 → c 27 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k416 hu a0
   let p1:=fun hu=>k402 hu a2 a3 a0
   k12 p0 p1 a1
  have k441:c 21 = 1 → c 2 ≠ 1 → c 17 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k281 hu a5
   let p1:=fun hu=>k410 hu a0 a2 a3 a4 p0
   let p2:=fun hu=>k385 hu a5
   let p3:=nn (fun hu=>k91 hu p1 p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k365 hu a5
   let p6:=fun hu=>k436 hu p5
   let p7:=fun hu=>k259 a0 hu
   let p8:=fun hu=>k296 hu a4
   let p9:=nn (fun hu=>k48 hu p7 p8)
   let p10:=fun hu=>k105 hu p9
   let p11:=fun hu=>k429 hu p6 p10 a2 a3 a4 a5
   let p12:=fun hu=>k291 p9 hu
   let p13:=fun hu=>k171 hu a0
   let p14:=nn (fun hu=>k440 hu p11 p12 p13)
   let p15:=fun hu=>k120 p14 hu
   let p16:=nn (fun hu=>k55 p4 hu p15)
   let p17:=fun hu=>k117 p14 hu
   let p18:=nn (fun hu=>k19 hu p13 p17)
   let p19:=fun hu=>k173 p18 hu
   let p20:=fun hu=>k164 hu a5
   k415 p16 a1 p19 p20
  have k442:c 17 ≠ 0 → c 41 ≠ 0 → c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k432 a0 hu a3 a4
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k370 hu p2
   let p4:=fun hu=>k372 hu p2
   let p5:=nn (fun hu=>k81 p4 hu a2)
   let p6:=fun hu=>k355 hu p5
   let p7:=nn (fun hu=>k72 a1 p6 hu)
   let p8:=fun hu=>k353 p7 hu
   let p9:=nn (fun hu=>k79 p3 hu p8)
   let p10:=fun hu=>k133 hu p9
   let p11:=fun hu=>k190 hu a3
   let p12:=fun hu=>k420 hu a0 p11
   let p13:=fun hu=>k441 hu p10 a0 a2 a3 a4
   let p14:=fun hu=>k266 hu a4
   let p15:=nn (fun hu=>k37 hu p13 p14)
   let p16:=fun hu=>k261 p15 hu
   let p17:=fun hu=>k342 hu a3
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k338 p18 hu
   let p20:=nn (fun hu=>k93 p12 p19 hu)
   let p21:=nn (fun hu=>k417 hu p20 a2 a3 a4)
   let p22:=fun hu=>k128 hu p21
   let p23:=nn (fun hu=>k7 hu p10 p22)
   let p24:=fun hu=>k129 p23 hu
   let p25:=fun hu=>k164 hu a4
   let p26:=fun hu=>k415 hu p10 p24 p25
   let p27:=fun hu=>k438 p20 hu p10 a0 a2 a3 a4
   let p28:=nn (fun hu=>k55 hu p26 p27)
   let p29:=fun hu=>k118 hu p28
   let p30:=fun hu=>k170 hu p15
   let p31:=fun hu=>k220 hu p15
   let p32:=fun hu=>k229 hu p20
   let p33:=nn (fun hu=>k30 p31 hu p32)
   let p34:=fun hu=>k224 p33 hu
   let p35:=nn (fun hu=>k42 p24 p34 hu)
   let p36:=fun hu=>k175 hu p35
   let p37:=nn (fun hu=>k19 p30 hu p36)
   let p38:=fun hu=>k116 hu p37
   let p39:=nn (fun hu=>k5 p29 p38 hu)
   let p40:=fun hu=>k310 p28 hu
   let p41:=fun hu=>k385 hu a4
   let p42:=nn (fun hu=>k91 p40 hu p41)
   let p43:=nn (fun hu=>k437 p42 p26 p10 hu p12 a0 a2 a3 a4)
   k114 p39 p43
  have k443:c 4 ≠ 2 → c 47 ≠ 2 → c 50 ≠ 1 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k439 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k200 p0 hu
   let p3:=nn (fun hu=>k442 hu p2 a1 a3 a4)
   let p4:=fun hu=>k179 hu p3
   let p5:=fun hu=>k190 hu a3
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k183 p6 hu
   let p8:=fun hu=>k245 p3 hu
   let p9:=fun hu=>k138 hu p0
   let p10:=nn (fun hu=>k10 p9 hu a0)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k87 p8 p11 hu)
   let p13:=fun hu=>k302 hu p12
   k51 p1 p7 p13
  have k444:c 17 = 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k245 a0 hu
   let p2:=nn (fun hu=>k87 p1 hu a1)
   let p3:=fun hu=>k368 hu p2
   let p4:=fun hu=>k135 hu a0
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k9 p4 p5 hu)
   let p7:=fun hu=>k137 p6 hu
   k77 p0 p3 p7
  have k445:c 47 ≠ 2 → c 50 ≠ 1 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k443 hu a0 a1 a2 a3)
   let p1:=fun hu=>k149 p0 hu
   let p2:=fun hu=>k444 hu p1
   let p3:=nn (fun hu=>k442 p2 hu a0 a2 a3)
   let p4:=fun hu=>k159 hu p3
   let p5:=fun hu=>k164 hu a3
   let p6:=nn (fun hu=>k14 p4 hu p5)
   let p7:=fun hu=>k157 p6 hu
   let p8:=fun hu=>k190 hu a2
   let p9:=fun hu=>k420 hu p2 p8
   let p10:=fun hu=>k124 hu p6
   let p11:=fun hu=>k441 hu p10 p2 a0 a2 a3
   let p12:=fun hu=>k266 hu a3
   let p13:=nn (fun hu=>k37 hu p11 p12)
   let p14:=fun hu=>k261 p13 hu
   let p15:=fun hu=>k342 hu a2
   let p16:=nn (fun hu=>k65 p14 hu p15)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k93 p9 p17 hu)
   let p19:=fun hu=>k438 p18 hu p10 p2 a0 a2 a3
   let p20:=nn (fun hu=>k55 hu p7 p19)
   let p21:=fun hu=>k118 hu p20
   let p22:=fun hu=>k170 hu p13
   let p23:=fun hu=>k270 hu p20
   let p24:=fun hu=>k220 hu p13
   let p25:=fun hu=>k229 hu p18
   let p26:=nn (fun hu=>k30 p24 hu p25)
   let p27:=fun hu=>k224 p26 hu
   let p28:=nn (fun hu=>k42 p23 p27 hu)
   let p29:=fun hu=>k175 hu p28
   let p30:=nn (fun hu=>k19 p22 hu p29)
   let p31:=fun hu=>k116 hu p30
   let p32:=fun hu=>k310 p20 hu
   let p33:=fun hu=>k385 hu a3
   let p34:=nn (fun hu=>k91 p32 hu p33)
   let p35:=nn (fun hu=>k437 p34 p7 p10 hu p9 p2 a0 a2 a3)
   let p36:=fun hu=>k114 hu p35
   k5 p21 p31 p36
  have k446:c 21 = 0 → c 8 ≠ 1 → c 23 ≠ 0 → c 57 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 hu a0
   let p1:=fun hu=>k170 hu a0
   let p2:=nn (fun hu=>k19 p1 a1 hu)
   let p3:=fun hu=>k175 p2 hu
   let p4:=nn (fun hu=>k42 a2 hu p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k261 a0 hu
   let p7:=nn (fun hu=>k65 p6 hu a4)
   let p8:=fun hu=>k338 p7 hu
   let p9:=nn (fun hu=>k93 a3 p8 hu)
   let p10:=fun hu=>k229 hu p9
   k30 p0 p5 p10
  have k447:c 31 = 0 → c 36 ≠ 1 → c 57 ≠ 0 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k390 hu
   let p2:=fun hu=>k310 a0 hu
   let p3:=fun hu=>k385 hu a4
   let p4:=nn (fun hu=>k91 p2 hu p3)
   let p5:=fun hu=>k375 hu p4
   let p6:=nn (fun hu=>k83 p1 p5 hu)
   let p7:=fun hu=>k122 hu p6
   let p8:=fun hu=>k416 hu p7
   let p9:=fun hu=>k118 hu a0
   let p10:=nn (fun hu=>k5 p9 hu p7)
   let p11:=fun hu=>k113 p10 hu
   let p12:=nn (fun hu=>k12 p8 p11 hu)
   let p13:=fun hu=>k116 p10 hu
   let p14:=fun hu=>k270 hu a0
   let p15:=fun hu=>k342 hu a3
   let p16:=fun hu=>k446 hu p13 p14 a2 p15
   let p17:=fun hu=>k266 hu a4
   let p18:=nn (fun hu=>k37 p16 hu p17)
   let p19:=fun hu=>k259 p18 hu
   let p20:=fun hu=>k296 hu a3
   let p21:=nn (fun hu=>k48 hu p19 p20)
   let p22:=fun hu=>k105 hu p21
   let p23:=nn (fun hu=>k414 p12 hu p22)
   let p24:=fun hu=>k268 hu p23
   let p25:=nn (fun hu=>k41 hu p0 p24)
   let p26:=fun hu=>k250 hu p25
   let p27:=fun hu=>k101 hu p12
   let p28:=nn (fun hu=>k2 p22 hu p27)
   let p29:=fun hu=>k103 p28 hu
   let p30:=nn (fun hu=>k35 p26 p29 hu)
   let p31:=fun hu=>k109 p28 hu
   let p32:=fun hu=>k318 hu a3
   let p33:=nn (fun hu=>k57 hu p31 p32)
   let p34:=fun hu=>k313 p33 hu
   let p35:=nn (fun hu=>k61 p34 a1 hu)
   k254 p30 p35
  have k448:c 21 = 1 → c 1 ≠ 2 → c 36 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k259 a0 hu
   let p2:=fun hu=>k296 hu a3
   let p3:=nn (fun hu=>k48 hu p1 p2)
   let p4:=fun hu=>k291 p3 hu
   let p5:=fun hu=>k171 hu a0
   let p6:=nn (fun hu=>k440 a1 hu p4 p5)
   let p7:=fun hu=>k105 hu p3
   let p8:=nn (fun hu=>k414 p6 hu p7)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k41 hu p0 p9)
   let p11:=fun hu=>k250 hu p10
   let p12:=fun hu=>k101 hu p6
   let p13:=nn (fun hu=>k2 p7 hu p12)
   let p14:=fun hu=>k103 p13 hu
   let p15:=nn (fun hu=>k35 p11 p14 hu)
   let p16:=fun hu=>k109 p13 hu
   let p17:=fun hu=>k318 hu a3
   let p18:=nn (fun hu=>k57 hu p16 p17)
   let p19:=fun hu=>k313 p18 hu
   let p20:=nn (fun hu=>k61 p19 a2 hu)
   k254 p15 p20
  have k449:c 41 = 0 → c 10 ≠ 2 → c 57 ≠ 0 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k447 hu p2 a2 a3 a4
   let p4:=fun hu=>k159 hu a0
   let p5:=fun hu=>k164 hu a4
   let p6:=nn (fun hu=>k14 p4 hu p5)
   let p7:=fun hu=>k157 p6 hu
   let p8:=nn (fun hu=>k55 p3 p7 hu)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k448 hu p9 p2 a3
   let p11:=fun hu=>k266 hu a4
   let p12:=nn (fun hu=>k37 hu p10 p11)
   let p13:=fun hu=>k220 hu p12
   let p14:=fun hu=>k261 p12 hu
   let p15:=fun hu=>k342 hu a3
   let p16:=nn (fun hu=>k65 p14 hu p15)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k93 a2 p17 hu)
   let p19:=fun hu=>k229 hu p18
   let p20:=nn (fun hu=>k30 p13 hu p19)
   let p21:=fun hu=>k224 p20 hu
   let p22:=fun hu=>k272 hu p8
   let p23:=nn (fun hu=>k42 hu p21 p22)
   let p24:=fun hu=>k129 hu p23
   let p25:=fun hu=>k124 hu p6
   let p26:=fun hu=>k391 hu
   let p27:=fun hu=>k239 hu p18
   let p28:=nn (fun hu=>k32 hu p26 p27)
   let p29:=fun hu=>k236 p28 hu
   let p30:=nn (fun hu=>k409 p20 hu p29)
   let p31:=fun hu=>k128 hu p30
   k7 p24 p25 p31
  have k450:c 10 ≠ 2 → c 57 ≠ 0 → c 47 = 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k449 hu a0 a1 a3 a4
   let p1:=fun hu=>k356 hu a2
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k201 hu p2
   let p4:=nn (fun hu=>k22 hu p3 a0)
   let p5:=fun hu=>k194 p4 hu
   let p6:=fun hu=>k396 hu
   let p7:=fun hu=>k326 hu a2
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k322 p8 hu
   let p10:=fun hu=>k277 hu p2
   let p11:=fun hu=>k281 hu a4
   let p12:=nn (fun hu=>k44 hu p10 p11)
   let p13:=fun hu=>k208 hu p12
   let p14:=fun hu=>k219 hu a2
   let p15:=nn (fun hu=>k27 p13 hu p14)
   let p16:=fun hu=>k215 p15 hu
   let p17:=nn (fun hu=>k68 p9 p16 hu)
   let p18:=fun hu=>k331 hu p17
   let p19:=nn (fun hu=>k61 p5 hu p18)
   let p20:=fun hu=>k314 hu p19
   let p21:=fun hu=>k318 hu a3
   let p22:=nn (fun hu=>k57 hu p20 p21)
   let p23:=fun hu=>k108 hu p22
   let p24:=fun hu=>k387 hu
   let p25:=fun hu=>k204 hu p17
   let p26:=nn (fun hu=>k26 hu p24 p25)
   let p27:=fun hu=>k206 p26 hu
   let p28:=fun hu=>k333 p19 hu
   let p29:=nn (fun hu=>k89 p27 p28 hu)
   let p30:=nn (fun hu=>k413 p29 hu p5)
   let p31:=fun hu=>k104 hu p30
   let p32:=nn (fun hu=>k2 p23 hu p31)
   let p33:=fun hu=>k106 p32 hu
   let p34:=fun hu=>k296 hu a3
   let p35:=nn (fun hu=>k48 hu p33 p34)
   let p36:=fun hu=>k258 hu p35
   let p37:=fun hu=>k266 hu a4
   let p38:=nn (fun hu=>k37 p36 hu p37)
   let p39:=fun hu=>k171 hu p38
   let p40:=fun hu=>k221 hu p38
   let p41:=fun hu=>k394 hu
   let p42:=fun hu=>k400 hu
   let p43:=fun hu=>k373 a2 hu
   let p44:=nn (fun hu=>k95 hu p42 p43)
   let p45:=fun hu=>k370 hu p44
   let p46:=fun hu=>k352 p2 hu
   let p47:=nn (fun hu=>k79 p45 p46 hu)
   let p48:=fun hu=>k305 hu p47
   let p49:=nn (fun hu=>k53 hu p41 p48)
   let p50:=fun hu=>k168 hu p49
   let p51:=fun hu=>k160 hu p2
   let p52:=fun hu=>k164 hu a4
   let p53:=nn (fun hu=>k14 hu p51 p52)
   let p54:=fun hu=>k123 hu p53
   let p55:=fun hu=>k134 hu p47
   let p56:=nn (fun hu=>k7 p54 hu p55)
   let p57:=fun hu=>k127 p56 hu
   let p58:=nn (fun hu=>k17 p50 p57 hu)
   let p59:=fun hu=>k167 p58 hu
   let p60:=nn (fun hu=>k30 hu p40 p59)
   let p61:=fun hu=>k223 p60 hu
   let p62:=fun hu=>k130 p56 hu
   let p63:=nn (fun hu=>k42 p61 p62 hu)
   let p64:=fun hu=>k175 hu p63
   let p65:=nn (fun hu=>k19 hu p39 p64)
   let p66:=fun hu=>k115 hu p65
   let p67:=fun hu=>k156 p53 hu
   let p68:=fun hu=>k272 p63 hu
   let p69:=nn (fun hu=>k55 p67 hu p68)
   let p70:=fun hu=>k119 hu p69
   let p71:=fun hu=>k398 hu
   let p72:=fun hu=>k393 hu
   let p73:=fun hu=>k251 p30 hu
   let p74:=nn (fun hu=>k41 hu p72 p73)
   let p75:=fun hu=>k267 p74 hu
   let p76:=fun hu=>k111 p32 hu
   let p77:=nn (fun hu=>k60 p75 p76 hu)
   let p78:=fun hu=>k328 p77 hu
   let p79:=nn (fun hu=>k78 hu p71 p78)
   let p80:=fun hu=>k153 hu p79
   let p81:=fun hu=>k100 p32 hu
   let p82:=nn (fun hu=>k12 p80 p81 hu)
   let p83:=fun hu=>k114 hu p82
   k5 p66 p70 p83
  have k451:c 31 = 1 → c 1 ≠ 2 → c 21 = 1 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k373 a3 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k370 hu p3
   let p5:=fun hu=>k157 hu a0
   let p6:=nn (fun hu=>k14 hu p5 a4)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k356 hu a3
   let p9:=nn (fun hu=>k72 p7 hu p8)
   let p10:=fun hu=>k352 p9 hu
   let p11:=nn (fun hu=>k79 p4 p10 hu)
   let p12:=fun hu=>k305 hu p11
   let p13:=nn (fun hu=>k53 hu p0 p12)
   let p14:=fun hu=>k168 hu p13
   let p15:=fun hu=>k123 hu p6
   let p16:=fun hu=>k134 hu p11
   let p17:=nn (fun hu=>k7 p15 hu p16)
   let p18:=fun hu=>k127 p17 hu
   let p19:=fun hu=>k271 hu a0
   let p20:=fun hu=>k119 hu a0
   let p21:=nn (fun hu=>k5 hu p20 a1)
   let p22:=fun hu=>k115 p21 hu
   let p23:=fun hu=>k171 hu a2
   let p24:=nn (fun hu=>k19 p22 p23 hu)
   let p25:=fun hu=>k175 p24 hu
   let p26:=nn (fun hu=>k42 hu p19 p25)
   let p27:=fun hu=>k223 hu p26
   let p28:=fun hu=>k221 hu a2
   let p29:=nn (fun hu=>k30 p27 p28 hu)
   let p30:=fun hu=>k167 hu p29
   k17 p14 p18 p30
  have k452:c 31 = 0 → c 10 = 2 → c 41 ≠ 2 → c 12 ≠ 2 → c 50 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k156 hu a0
   let p1:=fun hu=>k164 hu a5
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=nn (fun hu=>k72 hu p3 a2)
   let p5:=fun hu=>k276 hu p4
   let p6:=fun hu=>k281 hu a5
   let p7:=nn (fun hu=>k44 p5 hu p6)
   let p8:=fun hu=>k209 hu p7
   let p9:=nn (fun hu=>k27 hu p8 a3)
   let p10:=fun hu=>k365 hu a5
   let p11:=fun hu=>k436 hu p10
   let p12:=fun hu=>k310 a0 hu
   let p13:=fun hu=>k385 hu a5
   let p14:=nn (fun hu=>k91 p12 hu p13)
   let p15:=fun hu=>k381 hu p14
   let p16:=nn (fun hu=>k84 p11 p15 hu)
   let p17:=fun hu=>k379 p16 hu
   let p18:=nn (fun hu=>k85 hu a4 p17)
   let p19:=fun hu=>k274 p7 hu
   let p20:=fun hu=>k25 hu a1
   let p21:=fun hu=>k199 a1 hu
   let p22:=nn (fun hu=>k404 p18 p19 hu p20 p21)
   k211 p9 p22
  have k453:c 19 = 2 → c 5 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k2 a2 hu p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=nn (fun hu=>k12 hu p2 a1)
   let p4:=fun hu=>k153 p3 hu
   let p5:=fun hu=>k398 hu
   let p6:=fun hu=>k393 hu
   let p7:=fun hu=>k251 a0 hu
   let p8:=nn (fun hu=>k41 hu p6 p7)
   let p9:=fun hu=>k267 p8 hu
   let p10:=fun hu=>k111 p1 hu
   let p11:=nn (fun hu=>k60 p9 p10 hu)
   let p12:=fun hu=>k328 p11 hu
   k78 p4 p5 p12
  have k454:c 28 ≠ 1 → c 4 ≠ 0 → c 10 = 2 → c 17 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 a2 hu
   let p1:=nn (fun hu=>k51 hu a0 p0)
   let p2:=fun hu=>k182 hu p1
   let p3:=nn (fun hu=>k21 p2 hu a4)
   let p4:=nn (fun hu=>k407 a2 a1 a0 hu)
   let p5:=fun hu=>k247 hu p4
   let p6:=nn (fun hu=>k34 a3 hu p5)
   k180 p3 p6
  have k455:c 36 ≠ 0 → c 19 ≠ 2 → c 53 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k61 a0 hu a3)
   let p1:=fun hu=>k333 p0 hu
   let p2:=fun hu=>k413 hu a1 a0
   k89 a2 p1 p2
  have k456:c 28 ≠ 1 → c 10 = 2 → c 17 ≠ 0 → c 50 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k454 a0 hu a1 a2 a4)
   let p1:=fun hu=>k147 p0 hu
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k144 p0 hu
   let p4:=nn (fun hu=>k85 p3 a3 hu)
   let p5:=fun hu=>k367 hu p4
   let p6:=nn (fun hu=>k77 p2 hu p5)
   let p7:=fun hu=>k368 p6 hu
   let p8:=fun hu=>k193 a1 hu
   let p9:=nn (fun hu=>k51 hu a0 p8)
   let p10:=fun hu=>k182 hu p9
   let p11:=nn (fun hu=>k21 p10 hu a4)
   let p12:=fun hu=>k180 p11 hu
   let p13:=nn (fun hu=>k34 a2 p12 hu)
   let p14:=fun hu=>k247 p13 hu
   k87 p1 p7 p14
  have k457:c 41 = 1 → c 23 ≠ 2 → c 13 ≠ 1 → c 46 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a4)
   let p2:=fun hu=>k123 hu p1
   let p3:=fun hu=>k352 a0 hu
   let p4:=nn (fun hu=>k79 a3 p3 hu)
   let p5:=fun hu=>k134 hu p4
   let p6:=nn (fun hu=>k7 p2 hu p5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k42 hu p7 a1)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k305 hu p4
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k168 hu p12
   let p14:=fun hu=>k127 p6 hu
   let p15:=nn (fun hu=>k17 p13 p14 hu)
   let p16:=fun hu=>k167 p15 hu
   k30 p9 a2 p16
  have k458:c 24 = 1 → c 10 = 2 → c 12 ≠ 2 → c 50 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k27 hu p1 a2)
   let p3:=fun hu=>k211 p2 hu
   let p4:=fun hu=>k25 hu a1
   let p5:=fun hu=>k199 a1 hu
   let p6:=fun hu=>k404 hu p0 p3 p4 p5
   let p7:=fun hu=>k436 hu a4
   let p8:=fun hu=>k434 hu p0 p7 a4
   k85 p6 a3 p8
  have k459:c 17 ≠ 0 → c 50 ≠ 1 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a2
   let p1:=fun hu=>k420 hu a0 p0
   let p2:=nn (fun hu=>k445 hu a1 a2 a3)
   let p3:=nn (fun hu=>k450 hu p1 p2 a2 a3)
   let p4:=fun hu=>k219 hu p2
   let p5:=fun hu=>k365 hu a3
   let p6:=fun hu=>k458 hu p3 p4 a1 p5
   let p7:=fun hu=>k281 hu a3
   let p8:=nn (fun hu=>k44 hu p6 p7)
   let p9:=fun hu=>k276 p8 hu
   let p10:=fun hu=>k202 p3 hu
   let p11:=nn (fun hu=>k72 p9 hu p10)
   let p12:=nn (fun hu=>k456 hu p3 a0 a1 p0)
   let p13:=fun hu=>k298 p12 hu
   let p14:=fun hu=>k318 hu a2
   let p15:=nn (fun hu=>k57 hu p13 p14)
   let p16:=fun hu=>k108 hu p15
   let p17:=fun hu=>k313 p15 hu
   let p18:=fun hu=>k387 hu
   let p19:=fun hu=>k396 hu
   let p20:=fun hu=>k326 hu p2
   let p21:=nn (fun hu=>k59 hu p19 p20)
   let p22:=fun hu=>k322 p21 hu
   let p23:=fun hu=>k208 hu p8
   let p24:=nn (fun hu=>k27 p23 hu p4)
   let p25:=fun hu=>k215 p24 hu
   let p26:=nn (fun hu=>k68 p22 p25 hu)
   let p27:=fun hu=>k204 hu p26
   let p28:=nn (fun hu=>k26 hu p18 p27)
   let p29:=fun hu=>k206 p28 hu
   let p30:=fun hu=>k196 p3 hu
   let p31:=nn (fun hu=>k455 p17 hu p29 p30)
   let p32:=fun hu=>k104 hu p31
   let p33:=nn (fun hu=>k2 p16 hu p32)
   let p34:=fun hu=>k106 p33 hu
   let p35:=fun hu=>k296 hu a2
   let p36:=nn (fun hu=>k48 hu p34 p35)
   let p37:=fun hu=>k258 hu p36
   let p38:=fun hu=>k266 hu a3
   let p39:=nn (fun hu=>k37 p37 hu p38)
   let p40:=fun hu=>k221 hu p39
   let p41:=fun hu=>k400 hu
   let p42:=fun hu=>k432 a0 hu a2 a3
   let p43:=nn (fun hu=>k95 hu p41 p42)
   let p44:=fun hu=>k370 hu p43
   let p45:=fun hu=>k164 hu a3
   let p46:=nn (fun hu=>k457 p11 hu p40 p44 p45)
   let p47:=fun hu=>k452 hu p3 p10 p4 a1 a3
   let p48:=nn (fun hu=>k453 p31 hu p16)
   let p49:=fun hu=>k114 hu p48
   let p50:=fun hu=>k451 hu p49 p39 p2 p45
   let p51:=nn (fun hu=>k55 p47 p50 hu)
   k272 p46 p51
  have k460:c 50 ≠ 1 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=nn (fun hu=>k445 hu a0 a1 a2)
   let p2:=fun hu=>k373 p1 hu
   let p3:=nn (fun hu=>k95 hu p0 p2)
   let p4:=fun hu=>k370 hu p3
   let p5:=nn (fun hu=>k459 hu a0 a1 a2)
   let p6:=fun hu=>k179 hu p5
   let p7:=fun hu=>k190 hu a1
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k186 p8 hu
   let p10:=fun hu=>k233 hu p5
   let p11:=fun hu=>k391 hu
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k239 p12 hu
   let p14:=nn (fun hu=>k93 hu p9 p13)
   let p15:=fun hu=>k337 hu p14
   let p16:=fun hu=>k342 hu a1
   let p17:=nn (fun hu=>k65 p15 hu p16)
   let p18:=fun hu=>k336 p17 hu
   let p19:=fun hu=>k237 p12 hu
   let p20:=nn (fun hu=>k88 hu p18 p19)
   let p21:=fun hu=>k306 hu p20
   let p22:=fun hu=>k394 hu
   let p23:=nn (fun hu=>k53 p21 p22 hu)
   let p24:=fun hu=>k305 p23 hu
   let p25:=nn (fun hu=>k79 p4 hu p24)
   let p26:=fun hu=>k352 hu p25
   let p27:=fun hu=>k356 hu p1
   let p28:=nn (fun hu=>k72 hu p26 p27)
   let p29:=fun hu=>k276 hu p28
   let p30:=fun hu=>k281 hu a2
   let p31:=nn (fun hu=>k44 p29 hu p30)
   let p32:=fun hu=>k274 p31 hu
   let p33:=fun hu=>k365 hu a2
   let p34:=fun hu=>k436 hu p33
   let p35:=fun hu=>k434 hu p32 p34 p33
   let p36:=nn (fun hu=>k85 hu a0 p35)
   let p37:=fun hu=>k144 hu p36
   let p38:=fun hu=>k183 p8 hu
   let p39:=nn (fun hu=>k444 p5 hu)
   let p40:=fun hu=>k302 hu p39
   let p41:=nn (fun hu=>k51 hu p38 p40)
   let p42:=fun hu=>k191 hu p41
   let p43:=fun hu=>k219 hu p1
   let p44:=fun hu=>k458 p31 hu p43 a0 p33
   let p45:=nn (fun hu=>k22 p42 hu p44)
   let p46:=fun hu=>k139 hu p45
   let p47:=fun hu=>k149 hu p39
   k10 p37 p46 p47
  have k461:c 10 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k460 hu a1 a2)
   let p2:=fun hu=>k366 hu p1
   let p3:=nn (fun hu=>k77 p0 p2 hu)
   let p4:=fun hu=>k369 p3 hu
   let p5:=fun hu=>k444 hu p4
   let p6:=fun hu=>k190 hu a1
   let p7:=fun hu=>k420 hu p5 p6
   let p8:=fun hu=>k449 hu a0 p7 a1 a2
   let p9:=fun hu=>k450 a0 p7 hu a1 a2
   k442 p5 p8 p9 a1 a2
  have k462:c 47 ≠ 2 → c 59 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k460 hu a1 a2)
   let p1:=fun hu=>k145 hu p0
   let p2:=nn (fun hu=>k461 hu a1 a2)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k10 hu p1 p3)
   let p5:=fun hu=>k25 hu p2
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k366 hu p0
   let p8:=nn (fun hu=>k77 p6 p7 hu)
   let p9:=fun hu=>k369 p8 hu
   let p10:=nn (fun hu=>k405 p4 hu p5 p9)
   let p11:=fun hu=>k297 p10 hu
   let p12:=fun hu=>k318 hu a1
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k314 p13 hu
   let p15:=fun hu=>k444 hu p9
   let p16:=fun hu=>k190 hu a1
   let p17:=fun hu=>k420 hu p15 p16
   let p18:=fun hu=>k447 hu p14 p17 a1 a2
   let p19:=nn (fun hu=>k442 p15 hu a0 a1 a2)
   let p20:=fun hu=>k159 hu p19
   let p21:=fun hu=>k164 hu a2
   let p22:=nn (fun hu=>k14 p20 hu p21)
   let p23:=fun hu=>k157 p22 hu
   let p24:=fun hu=>k182 hu p10
   let p25:=nn (fun hu=>k21 p24 hu p16)
   let p26:=fun hu=>k186 p25 hu
   let p27:=nn (fun hu=>k93 p17 p26 hu)
   let p28:=fun hu=>k124 hu p22
   let p29:=fun hu=>k438 p27 hu p28 p15 a0 a1 a2
   k55 p18 p23 p29
  have k463:c 6 = 1 → c 52 ≠ 0 → c 13 ≠ 2 → c 31 ≠ 0 → c 36 ≠ 1 → c 59 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k55 a3 p0 hu)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k448 hu p2 a4 a5
   let p4:=nn (fun hu=>k37 hu p3 a6)
   let p5:=fun hu=>k220 hu p4
   let p6:=nn (fun hu=>k30 p5 hu a2)
   let p7:=fun hu=>k224 p6 hu
   let p8:=fun hu=>k272 hu p1
   let p9:=nn (fun hu=>k42 hu p7 p8)
   let p10:=fun hu=>k129 hu p9
   let p11:=fun hu=>k124 hu a0
   let p12:=nn (fun hu=>k409 p6 hu a1)
   let p13:=fun hu=>k128 hu p12
   k7 p10 p11 p13
  have k464:c 59 = 2 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k460 hu a0 a1)
   let p1:=fun hu=>k145 hu p0
   let p2:=nn (fun hu=>k461 hu a0 a1)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k10 hu p1 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k391 hu
   let p7:=fun hu=>k389 hu
   let p8:=fun hu=>k366 hu p0
   let p9:=nn (fun hu=>k77 p7 p8 hu)
   let p10:=fun hu=>k369 p9 hu
   let p11:=fun hu=>k444 hu p10
   let p12:=fun hu=>k147 p4 hu
   let p13:=nn (fun hu=>k87 p12 hu p10)
   let p14:=fun hu=>k246 hu p13
   let p15:=nn (fun hu=>k34 p11 p14 hu)
   let p16:=fun hu=>k234 hu p15
   let p17:=nn (fun hu=>k32 hu p6 p16)
   let p18:=fun hu=>k236 p17 hu
   let p19:=fun hu=>k190 hu a0
   let p20:=fun hu=>k420 hu p11 p19
   let p21:=fun hu=>k25 hu p2
   let p22:=nn (fun hu=>k405 p4 hu p21 p10)
   let p23:=fun hu=>k182 hu p22
   let p24:=nn (fun hu=>k21 p23 hu p19)
   let p25:=fun hu=>k186 p24 hu
   let p26:=nn (fun hu=>k93 p20 p25 hu)
   let p27:=fun hu=>k229 hu p26
   let p28:=fun hu=>k297 p22 hu
   let p29:=fun hu=>k318 hu a0
   let p30:=nn (fun hu=>k57 p28 hu p29)
   let p31:=fun hu=>k314 p30 hu
   let p32:=fun hu=>k447 hu p31 p20 a0 a1
   let p33:=fun hu=>k266 hu a1
   let p34:=fun hu=>k463 hu p18 p27 p32 p31 a0 p33
   let p35:=fun hu=>k164 hu a1
   let p36:=nn (fun hu=>k14 hu p34 p35)
   let p37:=fun hu=>k159 p36 hu
   let p38:=fun hu=>k202 p2 hu
   let p39:=nn (fun hu=>k72 p37 hu p38)
   let p40:=fun hu=>k277 hu p39
   let p41:=fun hu=>k281 hu a1
   let p42:=nn (fun hu=>k44 hu p40 p41)
   let p43:=fun hu=>k208 hu p42
   let p44:=nn (fun hu=>k462 hu a0 a1)
   let p45:=fun hu=>k219 hu p44
   let p46:=nn (fun hu=>k27 p43 hu p45)
   let p47:=fun hu=>k212 p46 hu
   let p48:=fun hu=>k273 p42 hu
   let p49:=fun hu=>k289 hu p0
   let p50:=nn (fun hu=>k45 p48 p49 hu)
   let p51:=fun hu=>k284 p50 hu
   k58 p5 p47 p51
  have k465:c 32 = 1 → c 6 = 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 a1 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k239 hu a2
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k236 p4 hu
   let p6:=fun hu=>k317 a0 hu
   let p7:=fun hu=>k464 hu a3
   let p8:=nn (fun hu=>k96 hu p6 p7)
   let p9:=fun hu=>k340 hu p8
   let p10:=fun hu=>k339 hu a2
   let p11:=nn (fun hu=>k65 p9 hu p10)
   let p12:=fun hu=>k336 p11 hu
   let p13:=nn (fun hu=>k88 p5 p12 hu)
   let p14:=fun hu=>k307 hu p13
   let p15:=nn (fun hu=>k53 hu p1 p14)
   let p16:=fun hu=>k304 p15 hu
   let p17:=fun hu=>k123 hu a1
   let p18:=fun hu=>k262 hu p11
   let p19:=fun hu=>k266 hu a3
   let p20:=nn (fun hu=>k37 hu p18 p19)
   let p21:=fun hu=>k220 hu p20
   let p22:=fun hu=>k229 hu a2
   let p23:=nn (fun hu=>k30 p21 hu p22)
   let p24:=nn (fun hu=>k409 p23 hu p5)
   let p25:=fun hu=>k128 hu p24
   let p26:=nn (fun hu=>k7 p17 hu p25)
   let p27:=fun hu=>k133 p26 hu
   let p28:=nn (fun hu=>k79 p16 p27 hu)
   let p29:=fun hu=>k353 hu p28
   let p30:=nn (fun hu=>k72 p0 hu p29)
   let p31:=fun hu=>k277 hu p30
   let p32:=fun hu=>k281 hu a3
   let p33:=nn (fun hu=>k44 hu p31 p32)
   let p34:=fun hu=>k273 p33 hu
   let p35:=fun hu=>k298 hu a0
   let p36:=fun hu=>k314 a0 hu
   let p37:=fun hu=>k396 hu
   let p38:=fun hu=>k400 hu
   let p39:=fun hu=>k371 p28 hu
   let p40:=nn (fun hu=>k95 hu p38 p39)
   let p41:=fun hu=>k372 hu p40
   let p42:=fun hu=>k355 p30 hu
   let p43:=nn (fun hu=>k81 p41 p42 hu)
   let p44:=fun hu=>k326 hu p43
   let p45:=nn (fun hu=>k59 hu p37 p44)
   let p46:=fun hu=>k322 p45 hu
   let p47:=fun hu=>k208 hu p33
   let p48:=fun hu=>k219 hu p43
   let p49:=nn (fun hu=>k27 p47 hu p48)
   let p50:=fun hu=>k215 p49 hu
   let p51:=nn (fun hu=>k68 p46 p50 hu)
   let p52:=fun hu=>k331 hu p51
   let p53:=nn (fun hu=>k61 hu p36 p52)
   let p54:=fun hu=>k194 hu p53
   let p55:=fun hu=>k201 hu p30
   let p56:=nn (fun hu=>k22 p54 p55 hu)
   let p57:=fun hu=>k233 p4 hu
   let p58:=fun hu=>k187 hu a2
   let p59:=nn (fun hu=>k456 p35 p56 p57 hu p58)
   let p60:=fun hu=>k289 hu p59
   let p61:=nn (fun hu=>k45 p34 p60 hu)
   let p62:=fun hu=>k188 hu p8
   let p63:=nn (fun hu=>k21 p62 hu p58)
   let p64:=fun hu=>k180 p63 hu
   let p65:=nn (fun hu=>k34 p57 p64 hu)
   let p66:=fun hu=>k247 p65 hu
   let p67:=nn (fun hu=>k407 p56 hu p35 p66)
   let p68:=fun hu=>k141 p67 hu
   let p69:=fun hu=>k212 p49 hu
   let p70:=nn (fun hu=>k58 p68 p69 hu)
   k284 p61 p70
  have k466:c 50 = 1 → c 4 ≠ 2 → c 33 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a1)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k289 hu a0
   let p4:=nn (fun hu=>k45 a3 p3 hu)
   let p5:=fun hu=>k284 p4 hu
   k58 p2 a2 p5
  have k467:c 0 ≠ 0 → c 5 ≠ 2 → c 0 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k2 a0 hu a2)
   let p1:=fun hu=>k103 p0 hu
   let p2:=fun hu=>k453 hu a1 a0
   k35 a3 p1 p2
  have k468:c 47 = 2 → c 36 ≠ 1 → c 6 = 0 → c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k326 hu a0
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k322 p2 hu
   let p4:=fun hu=>k159 a2 hu
   let p5:=fun hu=>k356 hu a0
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k277 hu p6
   let p8:=fun hu=>k281 hu a5
   let p9:=nn (fun hu=>k44 hu p7 p8)
   let p10:=fun hu=>k208 hu p9
   let p11:=fun hu=>k219 hu a0
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=nn (fun hu=>k68 p3 p13 hu)
   let p15:=fun hu=>k331 hu p14
   let p16:=nn (fun hu=>k61 hu a1 p15)
   let p17:=fun hu=>k194 hu p16
   let p18:=fun hu=>k201 hu p6
   let p19:=nn (fun hu=>k22 p17 p18 hu)
   let p20:=fun hu=>k391 hu
   let p21:=fun hu=>k239 hu a4
   let p22:=nn (fun hu=>k32 hu p20 p21)
   let p23:=fun hu=>k233 p22 hu
   let p24:=fun hu=>k140 hu p19
   let p25:=fun hu=>k212 p12 hu
   let p26:=fun hu=>k273 p9 hu
   let p27:=fun hu=>k466 hu p24 p25 p26
   let p28:=fun hu=>k187 hu a4
   let p29:=nn (fun hu=>k456 hu p19 p23 p27 p28)
   let p30:=fun hu=>k183 hu p29
   let p31:=nn (fun hu=>k21 hu p30 p28)
   let p32:=fun hu=>k188 p31 hu
   let p33:=fun hu=>k464 hu a5
   let p34:=nn (fun hu=>k96 p32 hu p33)
   let p35:=fun hu=>k341 hu p34
   let p36:=fun hu=>k339 hu a4
   let p37:=nn (fun hu=>k65 hu p35 p36)
   let p38:=fun hu=>k261 hu p37
   let p39:=fun hu=>k266 hu a5
   let p40:=nn (fun hu=>k37 p38 hu p39)
   let p41:=fun hu=>k171 hu p40
   let p42:=fun hu=>k221 hu p40
   let p43:=fun hu=>k400 hu
   let p44:=fun hu=>k373 a0 hu
   let p45:=nn (fun hu=>k95 hu p43 p44)
   let p46:=fun hu=>k370 hu p45
   let p47:=fun hu=>k16 a2 hu
   let p48:=nn (fun hu=>k457 p6 hu p42 p46 p47)
   let p49:=fun hu=>k175 hu p48
   let p50:=nn (fun hu=>k19 hu p41 p49)
   let p51:=fun hu=>k176 p50 hu
   let p52:=fun hu=>k272 p48 hu
   let p53:=nn (fun hu=>k55 a3 hu p52)
   let p54:=nn (fun hu=>k451 p53 hu p40 a0 p47)
   let p55:=fun hu=>k114 p54 hu
   let p56:=fun hu=>k313 hu p16
   let p57:=fun hu=>k465 hu a2 a4 a5
   let p58:=nn (fun hu=>k57 p56 p57 hu)
   let p59:=fun hu=>k110 hu p58
   let p60:=fun hu=>k252 hu p16
   let p61:=nn (fun hu=>k467 hu p55 p59 p60)
   let p62:=fun hu=>k99 p61 hu
   let p63:=nn (fun hu=>k12 p62 hu p55)
   let p64:=fun hu=>k151 p63 hu
   let p65:=fun hu=>k105 p61 hu
   let p66:=fun hu=>k295 hu p34
   let p67:=nn (fun hu=>k48 p65 p66 hu)
   let p68:=fun hu=>k293 p67 hu
   k50 p51 p64 p68
  have k469:c 10 = 2 → c 36 = 0 → c 47 ≠ 2 → c 41 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu a5
   let p1:=fun hu=>k436 hu p0
   let p2:=fun hu=>k24 hu a0
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k433 a3 a1 p1 p2 p3 hu a2 a5)
   let p5:=fun hu=>k145 hu p4
   let p6:=nn (fun hu=>k10 hu p5 p3)
   let p7:=fun hu=>k25 hu a0
   let p8:=fun hu=>k389 hu
   let p9:=fun hu=>k366 hu p4
   let p10:=nn (fun hu=>k77 p8 p9 hu)
   let p11:=fun hu=>k369 p10 hu
   let p12:=nn (fun hu=>k405 p6 hu p7 p11)
   let p13:=fun hu=>k182 hu p12
   let p14:=fun hu=>k187 hu a4
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k189 p15 hu
   let p17:=fun hu=>k464 hu a5
   let p18:=nn (fun hu=>k96 hu p16 p17)
   let p19:=fun hu=>k340 hu p18
   let p20:=fun hu=>k391 hu
   let p21:=fun hu=>k239 hu a4
   let p22:=nn (fun hu=>k32 hu p20 p21)
   let p23:=fun hu=>k236 p22 hu
   let p24:=fun hu=>k202 a0 hu
   let p25:=nn (fun hu=>k72 a3 hu p24)
   let p26:=fun hu=>k352 p25 hu
   let p27:=fun hu=>k355 p25 hu
   let p28:=nn (fun hu=>k81 hu p27 a2)
   let p29:=fun hu=>k372 p28 hu
   let p30:=fun hu=>k400 hu
   let p31:=nn (fun hu=>k95 p29 p30 hu)
   let p32:=fun hu=>k371 hu p31
   let p33:=nn (fun hu=>k79 hu p26 p32)
   let p34:=fun hu=>k304 hu p33
   let p35:=fun hu=>k394 hu
   let p36:=nn (fun hu=>k53 p34 p35 hu)
   let p37:=fun hu=>k307 p36 hu
   let p38:=nn (fun hu=>k88 p23 hu p37)
   let p39:=fun hu=>k336 hu p38
   let p40:=fun hu=>k339 hu a4
   k65 p19 p39 p40
  have k470:c 36 = 0 → c 47 ≠ 2 → c 6 = 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k239 hu a3
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k236 p4 hu
   let p6:=fun hu=>k194 hu a0
   let p7:=fun hu=>k159 a2 hu
   let p8:=fun hu=>k469 hu a0 a1 p7 a3 a4
   let p9:=nn (fun hu=>k22 p6 hu p8)
   let p10:=fun hu=>k192 p9 hu
   let p11:=fun hu=>k313 hu a0
   let p12:=fun hu=>k465 hu a2 a3 a4
   let p13:=nn (fun hu=>k57 p11 p12 hu)
   let p14:=fun hu=>k299 hu p13
   let p15:=nn (fun hu=>k51 hu p10 p14)
   let p16:=fun hu=>k182 hu p15
   let p17:=fun hu=>k187 hu a3
   let p18:=nn (fun hu=>k21 p16 hu p17)
   let p19:=fun hu=>k189 p18 hu
   let p20:=fun hu=>k464 hu a4
   let p21:=nn (fun hu=>k96 hu p19 p20)
   let p22:=fun hu=>k340 hu p21
   let p23:=fun hu=>k339 hu a3
   let p24:=nn (fun hu=>k65 p22 hu p23)
   let p25:=fun hu=>k336 p24 hu
   let p26:=nn (fun hu=>k88 p5 p25 hu)
   let p27:=fun hu=>k307 hu p26
   let p28:=nn (fun hu=>k53 hu p1 p27)
   let p29:=fun hu=>k304 p28 hu
   let p30:=fun hu=>k201 p9 hu
   let p31:=nn (fun hu=>k72 p7 p30 hu)
   let p32:=fun hu=>k353 p31 hu
   let p33:=nn (fun hu=>k79 p29 hu p32)
   let p34:=fun hu=>k133 hu p33
   let p35:=fun hu=>k262 hu p24
   let p36:=fun hu=>k266 hu a4
   let p37:=nn (fun hu=>k37 hu p35 p36)
   let p38:=fun hu=>k220 hu p37
   let p39:=fun hu=>k229 hu a3
   let p40:=nn (fun hu=>k30 p38 hu p39)
   let p41:=nn (fun hu=>k409 p40 hu p5)
   let p42:=fun hu=>k128 hu p41
   k7 p0 p34 p42
  have k471:c 5 ≠ 2 → c 1 ≠ 2 → c 8 ≠ 1 → c 26 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k416 hu a1
   let p1:=nn (fun hu=>k12 p0 hu a0)
   let p2:=fun hu=>k100 hu p1
   let p3:=nn (fun hu=>k2 a4 p2 hu)
   let p4:=nn (fun hu=>k440 a1 a0 hu a2)
   let p5:=fun hu=>k291 hu p4
   let p6:=nn (fun hu=>k48 p5 a3 hu)
   k107 p3 p6
  have k472:c 5 = 2 → c 0 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k2 a1 hu p0)
   let p2:=fun hu=>k103 p1 hu
   let p3:=nn (fun hu=>k35 hu p2 a2)
   let p4:=fun hu=>k393 hu
   let p5:=nn (fun hu=>k414 a0 hu a1)
   let p6:=fun hu=>k268 hu p5
   let p7:=nn (fun hu=>k41 hu p4 p6)
   k250 p3 p7
  have k473:c 36 ≠ 1 → c 6 = 0 → c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k465 hu a1 a3 a4
   let p3:=fun hu=>k468 hu a0 a1 a2 a3 a4
   let p4:=fun hu=>k470 hu p3 a1 a3 a4
   let p5:=nn (fun hu=>k61 p4 a0 hu)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k57 hu p2 p6)
   let p8:=fun hu=>k316 p7 hu
   let p9:=fun hu=>k464 hu a4
   let p10:=nn (fun hu=>k96 p8 hu p9)
   let p11:=fun hu=>k341 hu p10
   let p12:=fun hu=>k339 hu a3
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k261 hu p13
   let p15:=fun hu=>k266 hu a4
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k221 hu p16
   let p18:=fun hu=>k229 hu a3
   let p19:=nn (fun hu=>k30 hu p17 p18)
   let p20:=fun hu=>k165 hu p19
   let p21:=fun hu=>k108 hu p7
   let p22:=fun hu=>k254 hu p5
   let p23:=fun hu=>k472 hu p21 p22
   let p24:=fun hu=>k171 hu p16
   let p25:=fun hu=>k295 hu p10
   let p26:=nn (fun hu=>k471 p23 hu p24 p25 p21)
   let p27:=fun hu=>k120 p26 hu
   let p28:=nn (fun hu=>k55 a2 hu p27)
   let p29:=fun hu=>k223 p19 hu
   let p30:=fun hu=>k16 a1 hu
   let p31:=nn (fun hu=>k415 p28 hu p29 p30)
   let p32:=fun hu=>k127 p31 hu
   let p33:=nn (fun hu=>k17 p20 p32 hu)
   let p34:=fun hu=>k169 p33 hu
   let p35:=nn (fun hu=>k53 hu p1 p34)
   let p36:=fun hu=>k304 p35 hu
   let p37:=fun hu=>k133 p31 hu
   let p38:=nn (fun hu=>k79 p36 p37 hu)
   let p39:=fun hu=>k371 p38 hu
   let p40:=nn (fun hu=>k95 hu p0 p39)
   let p41:=fun hu=>k372 hu p40
   let p42:=fun hu=>k159 a1 hu
   let p43:=fun hu=>k353 hu p38
   let p44:=nn (fun hu=>k72 p42 hu p43)
   let p45:=fun hu=>k355 p44 hu
   k81 p41 p45 p3
  have k474:c 1 = 2 → c 23 ≠ 0 → c 7 ≠ 0 → c 0 ≠ 0 → c 39 ≠ 1 → c 36 ≠ 2 → c 36 ≠ 0 → c 41 ≠ 0 → c 31 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k120 a0 hu
   let p3:=nn (fun hu=>k55 a8 hu p2)
   let p4:=nn (fun hu=>k415 p3 hu a1 a9)
   let p5:=fun hu=>k127 p4 hu
   let p6:=nn (fun hu=>k17 a2 p5 hu)
   let p7:=fun hu=>k169 p6 hu
   let p8:=nn (fun hu=>k53 hu p1 p7)
   let p9:=fun hu=>k304 p8 hu
   let p10:=fun hu=>k133 p4 hu
   let p11:=nn (fun hu=>k79 p9 p10 hu)
   let p12:=fun hu=>k371 p11 hu
   let p13:=nn (fun hu=>k95 hu p0 p12)
   let p14:=fun hu=>k372 hu p13
   let p15:=fun hu=>k353 hu p11
   let p16:=nn (fun hu=>k72 a7 hu p15)
   let p17:=fun hu=>k355 p16 hu
   let p18:=fun hu=>k114 a0 hu
   let p19:=fun hu=>k453 hu p18 a3
   let p20:=nn (fun hu=>k455 a6 p19 hu a5)
   let p21:=fun hu=>k206 hu p20
   let p22:=fun hu=>k387 hu
   let p23:=nn (fun hu=>k26 p21 p22 hu)
   let p24:=fun hu=>k204 p23 hu
   let p25:=nn (fun hu=>k68 hu a4 p24)
   let p26:=fun hu=>k322 hu p25
   let p27:=fun hu=>k396 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k326 p28 hu
   k81 p14 p17 p29
  have k475:c 31 = 1 → c 1 ≠ 2 → c 23 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a1)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k42 a2 p3 hu)
   let p5:=fun hu=>k175 hu p4
   k19 p2 a3 p5
  have k476:c 47 ≠ 2 → c 47 ≠ 0 → c 12 ≠ 2 → c 39 ≠ 0 → c 38 ≠ 2 → c 32 = 0 → c 10 ≠ 1 → c 36 ≠ 2 → c 41 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k81 a1 hu a0)
   let p1:=fun hu=>k355 hu p0
   let p2:=nn (fun hu=>k72 a8 p1 hu)
   let p3:=fun hu=>k202 hu p2
   let p4:=nn (fun hu=>k22 hu a6 p3)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k218 hu p0
   let p7:=nn (fun hu=>k27 hu p6 a2)
   let p8:=fun hu=>k208 p7 hu
   let p9:=fun hu=>k281 hu a9
   let p10:=nn (fun hu=>k44 p8 hu p9)
   let p11:=fun hu=>k274 p10 hu
   let p12:=fun hu=>k211 p7 hu
   let p13:=fun hu=>k404 hu p11 p12 a6 a4
   let p14:=fun hu=>k365 hu a9
   let p15:=fun hu=>k436 hu p14
   let p16:=fun hu=>k434 hu p11 p15 p14
   let p17:=nn (fun hu=>k85 p13 hu p16)
   let p18:=fun hu=>k145 hu p17
   let p19:=fun hu=>k403 hu p5 a6 a4
   let p20:=nn (fun hu=>k58 p12 p19 hu)
   let p21:=fun hu=>k143 hu p20
   k10 p5 p18 p21
  have k477:c 32 = 0 → c 6 = 0 → c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k159 a1 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k387 hu
   let p3:=fun hu=>k392 hu
   let p4:=fun hu=>k316 a0 hu
   let p5:=fun hu=>k464 hu a4
   let p6:=nn (fun hu=>k96 p4 hu p5)
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k339 hu a3
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k261 hu p9
   let p11:=fun hu=>k266 hu a4
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k221 hu p12
   let p14:=fun hu=>k229 hu a3
   let p15:=nn (fun hu=>k30 hu p13 p14)
   let p16:=fun hu=>k223 p15 hu
   let p17:=fun hu=>k165 hu p15
   let p18:=fun hu=>k108 hu a0
   let p19:=nn (fun hu=>k473 hu a1 a2 a3 a4)
   let p20:=fun hu=>k330 p19 hu
   let p21:=fun hu=>k64 p19 hu
   let p22:=fun hu=>k313 a0 hu
   let p23:=fun hu=>k16 a1 hu
   let p24:=fun hu=>k474 hu p16 p17 p18 p20 p21 p22 p0 a2 p23
   let p25:=fun hu=>k171 hu p12
   let p26:=fun hu=>k295 hu p6
   let p27:=nn (fun hu=>k471 hu p24 p25 p26 p18)
   let p28:=nn (fun hu=>k472 p27 p18 hu)
   let p29:=fun hu=>k249 p28 hu
   let p30:=nn (fun hu=>k36 hu p3 p29)
   let p31:=fun hu=>k256 p30 hu
   let p32:=fun hu=>k333 p19 hu
   let p33:=nn (fun hu=>k89 p31 p32 hu)
   let p34:=fun hu=>k207 hu p33
   let p35:=nn (fun hu=>k26 hu p2 p34)
   let p36:=fun hu=>k203 p35 hu
   let p37:=nn (fun hu=>k68 p36 p20 hu)
   let p38:=fun hu=>k323 hu p37
   let p39:=nn (fun hu=>k59 hu p1 p38)
   let p40:=fun hu=>k325 p39 hu
   let p41:=fun hu=>k216 hu p37
   let p42:=fun hu=>k347 hu p33
   let p43:=fun hu=>k195 hu p19
   let p44:=nn (fun hu=>k476 hu p40 p41 p36 p42 a0 p43 p21 p0 a4)
   let p45:=fun hu=>k356 hu p44
   let p46:=nn (fun hu=>k72 p0 hu p45)
   let p47:=fun hu=>k475 hu p24 p16 p25
   let p48:=nn (fun hu=>k55 a2 p47 hu)
   let p49:=fun hu=>k272 hu p48
   let p50:=fun hu=>k400 hu
   let p51:=fun hu=>k373 p44 hu
   let p52:=nn (fun hu=>k95 hu p50 p51)
   let p53:=fun hu=>k370 hu p52
   k457 p46 p49 p13 p53 p23
  have k478:c 28 ≠ 1 → c 33 ≠ 1 → c 25 ≠ 0 → c 28 ≠ 2 → c 10 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k51 hu a0 a3)
   let p1:=fun hu=>k191 hu p0
   let p2:=nn (fun hu=>k22 p1 a4 hu)
   let p3:=fun hu=>k391 hu
   let p4:=fun hu=>k239 hu a5
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k187 hu a5
   let p8:=nn (fun hu=>k456 a0 p2 p6 hu p7)
   let p9:=fun hu=>k140 hu p2
   k466 p8 p9 a1 a2
  have k479:c 47 = 2 → c 6 = 0 → c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k159 a1 hu
   let p1:=fun hu=>k356 hu a0
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k281 hu a4
   let p5:=nn (fun hu=>k44 hu p3 p4)
   let p6:=fun hu=>k208 hu p5
   let p7:=fun hu=>k219 hu a0
   let p8:=nn (fun hu=>k27 p6 hu p7)
   let p9:=fun hu=>k212 p8 hu
   let p10:=fun hu=>k273 p5 hu
   let p11:=fun hu=>k477 hu a1 a2 a3 a4
   let p12:=fun hu=>k465 hu a1 a3 a4
   let p13:=nn (fun hu=>k57 p11 p12 hu)
   let p14:=fun hu=>k299 hu p13
   let p15:=nn (fun hu=>k473 hu a1 a2 a3 a4)
   let p16:=fun hu=>k195 hu p15
   let p17:=nn (fun hu=>k478 hu p9 p10 p14 p16 a3)
   let p18:=fun hu=>k183 hu p17
   let p19:=fun hu=>k187 hu a3
   let p20:=nn (fun hu=>k21 hu p18 p19)
   let p21:=fun hu=>k188 p20 hu
   let p22:=fun hu=>k464 hu a4
   let p23:=nn (fun hu=>k96 p21 hu p22)
   let p24:=fun hu=>k341 hu p23
   let p25:=fun hu=>k339 hu a3
   let p26:=nn (fun hu=>k65 hu p24 p25)
   let p27:=fun hu=>k261 hu p26
   let p28:=fun hu=>k266 hu a4
   let p29:=nn (fun hu=>k37 p27 hu p28)
   let p30:=fun hu=>k171 hu p29
   let p31:=fun hu=>k221 hu p29
   let p32:=fun hu=>k400 hu
   let p33:=fun hu=>k373 a0 hu
   let p34:=nn (fun hu=>k95 hu p32 p33)
   let p35:=fun hu=>k370 hu p34
   let p36:=fun hu=>k16 a1 hu
   let p37:=nn (fun hu=>k457 p2 hu p31 p35 p36)
   let p38:=fun hu=>k175 hu p37
   let p39:=nn (fun hu=>k19 hu p30 p38)
   let p40:=fun hu=>k176 p39 hu
   let p41:=fun hu=>k272 p37 hu
   let p42:=nn (fun hu=>k55 a2 hu p41)
   let p43:=nn (fun hu=>k451 p42 hu p29 a0 p36)
   let p44:=fun hu=>k43 hu p37
   let p45:=fun hu=>k394 hu
   let p46:=fun hu=>k352 p2 hu
   let p47:=nn (fun hu=>k79 p35 p46 hu)
   let p48:=fun hu=>k305 hu p47
   let p49:=nn (fun hu=>k53 hu p45 p48)
   let p50:=fun hu=>k168 hu p49
   let p51:=fun hu=>k330 p15 hu
   let p52:=fun hu=>k64 p15 hu
   let p53:=fun hu=>k62 hu p15
   let p54:=nn (fun hu=>k474 p43 p44 p50 hu p51 p52 p53 p0 a2 p36)
   let p55:=fun hu=>k99 p54 hu
   let p56:=fun hu=>k114 p43 hu
   let p57:=nn (fun hu=>k12 p55 hu p56)
   let p58:=fun hu=>k151 p57 hu
   let p59:=fun hu=>k105 p54 hu
   let p60:=fun hu=>k295 hu p23
   let p61:=nn (fun hu=>k48 p59 p60 hu)
   let p62:=fun hu=>k293 p61 hu
   k50 p40 p58 p62
  have k480:c 21 = 1 → c 1 = 2 → c 0 ≠ 0 → c 39 ≠ 1 → c 36 ≠ 2 → c 36 ≠ 0 → c 41 ≠ 0 → c 31 ≠ 0 → c 13 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k117 a1 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k173 p2 hu
   let p4:=fun hu=>k221 hu a0
   let p5:=nn (fun hu=>k30 hu p4 a8)
   let p6:=fun hu=>k165 hu p5
   k474 a1 p3 p6 a2 a3 a4 a5 a6 a7 a9
  have k481:c 19 ≠ 2 → c 0 ≠ 2 → c 39 ≠ 1 → c 19 ≠ 1 → c 36 ≠ 2 → c 36 ≠ 0 → c 41 ≠ 0 → c 31 ≠ 0 → c 13 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k35 hu a3 a0)
   let p1:=fun hu=>k102 hu p0
   let p2:=nn (fun hu=>k2 p1 hu a1)
   let p3:=fun hu=>k100 p2 hu
   let p4:=fun hu=>k472 hu p1 a0
   let p5:=nn (fun hu=>k12 hu p3 p4)
   let p6:=fun hu=>k150 p5 hu
   let p7:=nn (fun hu=>k416 p5 hu)
   let p8:=fun hu=>k164 hu a9
   let p9:=fun hu=>k480 hu p7 p1 a2 a4 a5 a6 a7 a8 p8
   let p10:=fun hu=>k266 hu a9
   let p11:=nn (fun hu=>k37 hu p9 p10)
   let p12:=fun hu=>k170 hu p11
   let p13:=fun hu=>k117 p7 hu
   let p14:=nn (fun hu=>k19 p12 hu p13)
   let p15:=fun hu=>k177 p14 hu
   let p16:=fun hu=>k258 p11 hu
   let p17:=fun hu=>k106 p2 hu
   let p18:=nn (fun hu=>k48 p16 p17 hu)
   let p19:=fun hu=>k293 p18 hu
   k50 p6 p15 p19
  have k482:c 6 = 0 → c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k473 hu a0 a1 a2 a3)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k159 a0 hu
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k392 hu
   let p6:=fun hu=>k477 hu a0 a1 a2 a3
   let p7:=fun hu=>k465 hu a0 a2 a3
   let p8:=nn (fun hu=>k57 p6 p7 hu)
   let p9:=fun hu=>k110 hu p8
   let p10:=fun hu=>k330 p0 hu
   let p11:=fun hu=>k253 hu p0
   let p12:=fun hu=>k64 p0 hu
   let p13:=fun hu=>k62 hu p0
   let p14:=fun hu=>k229 hu a2
   let p15:=nn (fun hu=>k481 hu p9 p10 p11 p12 p13 p2 a1 p14 a3)
   let p16:=fun hu=>k249 p15 hu
   let p17:=nn (fun hu=>k36 hu p5 p16)
   let p18:=fun hu=>k256 p17 hu
   let p19:=fun hu=>k333 p0 hu
   let p20:=nn (fun hu=>k89 p18 p19 hu)
   let p21:=fun hu=>k207 hu p20
   let p22:=nn (fun hu=>k26 hu p4 p21)
   let p23:=fun hu=>k203 p22 hu
   let p24:=nn (fun hu=>k68 p23 p10 hu)
   let p25:=fun hu=>k323 hu p24
   let p26:=nn (fun hu=>k59 hu p3 p25)
   let p27:=fun hu=>k325 p26 hu
   let p28:=fun hu=>k479 hu a0 a1 a2 a3
   let p29:=nn (fun hu=>k81 p27 hu p28)
   let p30:=fun hu=>k355 hu p29
   let p31:=nn (fun hu=>k72 p2 p30 hu)
   let p32:=fun hu=>k202 hu p31
   let p33:=nn (fun hu=>k22 hu p1 p32)
   let p34:=fun hu=>k138 hu p33
   let p35:=fun hu=>k218 hu p29
   let p36:=fun hu=>k216 hu p24
   let p37:=nn (fun hu=>k27 hu p35 p36)
   let p38:=fun hu=>k208 p37 hu
   let p39:=fun hu=>k281 hu a3
   let p40:=nn (fun hu=>k44 p38 hu p39)
   let p41:=fun hu=>k274 p40 hu
   let p42:=fun hu=>k211 p37 hu
   let p43:=fun hu=>k347 hu p20
   let p44:=fun hu=>k404 hu p41 p42 p1 p43
   let p45:=fun hu=>k365 hu a3
   let p46:=fun hu=>k436 hu p45
   let p47:=fun hu=>k434 hu p41 p46 p45
   let p48:=nn (fun hu=>k85 p44 hu p47)
   let p49:=fun hu=>k145 hu p48
   let p50:=fun hu=>k403 hu p34 p1 p43
   let p51:=nn (fun hu=>k58 p42 p50 hu)
   let p52:=fun hu=>k143 hu p51
   k10 p34 p49 p52
  have k483:c 53 = 2 → c 4 ≠ 0 → c 39 ≠ 1 → c 10 ≠ 1 → c 47 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k207 hu a0
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=nn (fun hu=>k68 p4 a2 hu)
   let p6:=fun hu=>k323 hu p5
   let p7:=nn (fun hu=>k59 hu p0 p6)
   let p8:=fun hu=>k325 p7 hu
   let p9:=nn (fun hu=>k81 p8 hu a4)
   let p10:=fun hu=>k218 hu p9
   let p11:=fun hu=>k216 hu p5
   let p12:=nn (fun hu=>k27 hu p10 p11)
   let p13:=fun hu=>k211 p12 hu
   let p14:=fun hu=>k347 hu a0
   let p15:=fun hu=>k403 hu a1 a3 p14
   let p16:=nn (fun hu=>k58 p13 p15 hu)
   let p17:=fun hu=>k143 hu p16
   let p18:=nn (fun hu=>k10 a1 hu p17)
   let p19:=fun hu=>k208 p12 hu
   let p20:=fun hu=>k281 hu a5
   let p21:=nn (fun hu=>k44 p19 hu p20)
   let p22:=fun hu=>k274 p21 hu
   let p23:=fun hu=>k404 hu p22 p13 a3 p14
   let p24:=fun hu=>k365 hu a5
   let p25:=fun hu=>k436 hu p24
   let p26:=fun hu=>k434 hu p22 p25 p24
   let p27:=nn (fun hu=>k85 p23 hu p26)
   k145 p18 p27
  have k484:c 36 ≠ 0 → c 47 ≠ 2 → c 10 ≠ 2 → c 41 ≠ 0 → c 36 ≠ 2 → c 1 ≠ 2 → c 31 ≠ 0 → c 13 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k61 a0 hu a4)
   let p1:=fun hu=>k314 hu p0
   let p2:=fun hu=>k333 p0 hu
   let p3:=fun hu=>k195 hu p0
   let p4:=nn (fun hu=>k22 hu p3 a2)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k330 p0 hu
   let p7:=fun hu=>k483 hu p5 p6 p3 a1 a8
   let p8:=nn (fun hu=>k89 hu p2 p7)
   let p9:=fun hu=>k256 hu p8
   let p10:=fun hu=>k392 hu
   let p11:=nn (fun hu=>k36 p9 p10 hu)
   let p12:=fun hu=>k249 hu p11
   let p13:=fun hu=>k253 hu p0
   let p14:=nn (fun hu=>k481 p12 hu p6 p13 a4 a0 a3 a6 a7 a8)
   let p15:=fun hu=>k110 p14 hu
   let p16:=nn (fun hu=>k57 hu p1 p15)
   let p17:=fun hu=>k316 p16 hu
   let p18:=fun hu=>k464 hu a8
   let p19:=nn (fun hu=>k96 p17 hu p18)
   let p20:=fun hu=>k295 hu p19
   let p21:=fun hu=>k107 p14 hu
   let p22:=nn (fun hu=>k48 hu p20 p21)
   let p23:=fun hu=>k258 hu p22
   let p24:=fun hu=>k101 p14 hu
   let p25:=fun hu=>k4 hu p14
   let p26:=nn (fun hu=>k471 p24 a5 hu p20 p25)
   let p27:=fun hu=>k171 p26 hu
   let p28:=fun hu=>k266 hu a8
   k37 p23 p27 p28
  have k485:c 13 = 1 → c 23 ≠ 2 → c 2 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=nn (fun hu=>k409 a0 hu a3)
   let p4:=fun hu=>k128 hu p3
   k7 p2 a2 p4
  have k486:c 41 ≠ 0 → c 36 ≠ 2 → c 28 ≠ 0 → c 32 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 1 → c 31 ≠ 0 → c 13 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k72 a0 a5 hu)
   let p1:=fun hu=>k356 p0 hu
   let p2:=fun hu=>k202 hu p0
   let p3:=nn (fun hu=>k484 hu p1 p2 a0 a1 a4 a6 a7 a8)
   let p4:=fun hu=>k194 hu p3
   let p5:=nn (fun hu=>k22 p4 hu p2)
   let p6:=fun hu=>k192 p5 hu
   let p7:=fun hu=>k313 hu p3
   let p8:=nn (fun hu=>k57 p7 a3 hu)
   let p9:=fun hu=>k299 hu p8
   k51 a2 p6 p9
  have k487:c 10 = 1 → c 36 ≠ 2 → c 28 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k313 hu p1
   let p3:=fun hu=>k192 a0 hu
   let p4:=nn (fun hu=>k51 a2 p3 hu)
   let p5:=fun hu=>k299 p4 hu
   k57 p2 a3 p5
  have k488:c 50 = 1 → c 4 ≠ 2 → c 10 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a1)
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k366 hu a0
   let p4:=nn (fun hu=>k77 p2 p3 hu)
   let p5:=fun hu=>k369 p4 hu
   k405 p1 a3 a2 p5
  have k489:c 36 ≠ 2 → c 28 ≠ 0 → c 32 ≠ 1 → c 26 ≠ 1 → c 8 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 1 → c 31 ≠ 0 → c 13 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k365 hu a9
   let p1:=fun hu=>k436 hu p0
   let p2:=nn (fun hu=>k486 hu a0 a1 a2 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k487 hu a0 a1 a2
   let p5:=nn (fun hu=>k22 p3 p4 hu)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k488 hu p6 p4 a1
   let p8:=fun hu=>k276 hu p2
   let p9:=fun hu=>k281 hu a9
   let p10:=nn (fun hu=>k44 p8 hu p9)
   let p11:=nn (fun hu=>k458 p10 p5 hu p7 p0)
   let p12:=fun hu=>k219 p11 hu
   let p13:=nn (fun hu=>k435 p1 hu p3 p6 p7 p12 a9)
   let p14:=fun hu=>k253 hu p13
   let p15:=fun hu=>k333 p13 hu
   let p16:=fun hu=>k274 p10 hu
   let p17:=fun hu=>k434 hu p16 p1 p0
   let p18:=nn (fun hu=>k85 hu p7 p17)
   let p19:=fun hu=>k144 hu p18
   let p20:=fun hu=>k330 p13 hu
   let p21:=fun hu=>k483 hu p19 p20 p4 p12 a9
   let p22:=nn (fun hu=>k89 hu p15 p21)
   let p23:=fun hu=>k256 hu p22
   let p24:=fun hu=>k392 hu
   let p25:=nn (fun hu=>k36 p23 p24 hu)
   let p26:=fun hu=>k249 hu p25
   let p27:=nn (fun hu=>k35 hu p14 p26)
   let p28:=fun hu=>k102 hu p27
   let p29:=nn (fun hu=>k471 hu a5 a4 a3 p28)
   k472 p29 p28 p26
  have k490:c 28 ≠ 0 → c 32 ≠ 1 → c 60 = 2 → c 26 ≠ 1 → c 8 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 1 → c 31 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k489 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k315 hu p0
   let p2:=nn (fun hu=>k57 hu a1 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=nn (fun hu=>k471 hu a5 a4 a3 p3)
   let p5:=fun hu=>k254 hu p0
   k472 p4 p3 p5
  have k491:c 31 ≠ 0 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k482 hu a0 a1 a2
   let p1:=fun hu=>k164 hu a2
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k157 p2 hu
   let p4:=nn (fun hu=>k55 a0 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=fun hu=>k124 hu p2
   let p7:=fun hu=>k391 hu
   let p8:=fun hu=>k239 hu a1
   let p9:=nn (fun hu=>k32 hu p7 p8)
   let p10:=fun hu=>k236 p9 hu
   let p11:=fun hu=>k485 hu p5 p6 p10
   let p12:=fun hu=>k229 hu a1
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k220 p13 hu
   let p15:=fun hu=>k266 hu a2
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k262 p16 hu
   let p18:=fun hu=>k339 hu a1
   let p19:=nn (fun hu=>k65 hu p17 p18)
   let p20:=fun hu=>k340 p19 hu
   let p21:=fun hu=>k464 hu a2
   let p22:=nn (fun hu=>k96 p20 hu p21)
   let p23:=fun hu=>k189 hu p22
   let p24:=fun hu=>k187 hu a1
   let p25:=nn (fun hu=>k21 hu p23 p24)
   let p26:=fun hu=>k317 hu p22
   let p27:=fun hu=>k259 p16 hu
   let p28:=fun hu=>k171 hu p16
   let p29:=fun hu=>k120 hu p4
   let p30:=fun hu=>k160 p2 hu
   let p31:=nn (fun hu=>k490 hu p26 a2 p27 p28 p29 p30 a0 p12)
   k182 p25 p31
  have k492:c 36 = 2 → c 32 ≠ 1 → c 5 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k472 a2 hu p0)
   let p2:=fun hu=>k315 hu a0
   let p3:=nn (fun hu=>k57 hu a1 p2)
   k108 p1 p3
  have k493:c 36 ≠ 1 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k491 hu a1 a2)
   let p1:=fun hu=>k118 hu p0
   let p2:=fun hu=>k390 hu
   let p3:=fun hu=>k310 p0 hu
   let p4:=fun hu=>k385 hu a2
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k375 hu p5
   let p7:=nn (fun hu=>k83 p2 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k5 p1 hu p8)
   let p10:=fun hu=>k116 p9 hu
   let p11:=fun hu=>k270 hu p0
   let p12:=fun hu=>k94 hu a1
   let p13:=fun hu=>k339 hu a1
   let p14:=fun hu=>k446 hu p10 p11 p12 p13
   let p15:=fun hu=>k266 hu a2
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k262 p16 hu
   let p18:=nn (fun hu=>k65 hu p17 p13)
   let p19:=fun hu=>k340 p18 hu
   let p20:=fun hu=>k464 hu a2
   let p21:=nn (fun hu=>k96 p19 hu p20)
   let p22:=fun hu=>k317 hu p21
   let p23:=fun hu=>k416 hu p8
   let p24:=fun hu=>k113 p9 hu
   let p25:=nn (fun hu=>k12 p23 p24 hu)
   let p26:=fun hu=>k492 hu p22 p25
   let p27:=nn (fun hu=>k61 hu a0 p26)
   let p28:=fun hu=>k194 hu p27
   let p29:=fun hu=>k189 hu p21
   let p30:=fun hu=>k187 hu a1
   let p31:=nn (fun hu=>k21 hu p29 p30)
   let p32:=fun hu=>k182 p31 hu
   let p33:=fun hu=>k487 hu p26 p32 p22
   let p34:=nn (fun hu=>k22 p28 p33 hu)
   let p35:=fun hu=>k202 p34 hu
   let p36:=fun hu=>k140 hu p34
   let p37:=fun hu=>k488 hu p36 p33 p32
   let p38:=nn (fun hu=>k452 p0 p34 p35 hu p37 a2)
   let p39:=fun hu=>k365 hu a2
   let p40:=fun hu=>k436 hu p39
   let p41:=nn (fun hu=>k435 p40 a0 p28 p36 p37 hu a2)
   k219 p38 p41
  have k494:c 47 = 2 → c 57 = 2 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k491 hu a1 a2)
   let p1:=fun hu=>k118 hu p0
   let p2:=fun hu=>k390 hu
   let p3:=fun hu=>k310 p0 hu
   let p4:=fun hu=>k385 hu a2
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k375 hu p5
   let p7:=nn (fun hu=>k83 p2 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k5 p1 hu p8)
   let p10:=fun hu=>k116 p9 hu
   let p11:=fun hu=>k270 hu p0
   let p12:=fun hu=>k94 hu a1
   let p13:=fun hu=>k339 hu a1
   let p14:=fun hu=>k446 hu p10 p11 p12 p13
   let p15:=fun hu=>k266 hu a2
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k262 p16 hu
   let p18:=nn (fun hu=>k65 hu p17 p13)
   let p19:=fun hu=>k340 p18 hu
   let p20:=fun hu=>k156 hu p0
   let p21:=fun hu=>k164 hu a2
   let p22:=nn (fun hu=>k14 p20 hu p21)
   let p23:=fun hu=>k160 p22 hu
   let p24:=fun hu=>k356 hu a0
   let p25:=nn (fun hu=>k72 hu p23 p24)
   let p26:=fun hu=>k200 hu p25
   let p27:=nn (fun hu=>k493 hu a1 a2)
   let p28:=fun hu=>k195 hu p27
   let p29:=nn (fun hu=>k22 p26 p28 hu)
   let p30:=fun hu=>k219 hu a0
   let p31:=nn (fun hu=>k452 p0 p29 p24 p30 hu a2)
   let p32:=fun hu=>k140 hu p29
   let p33:=nn (fun hu=>k488 p31 p32 p28 hu)
   let p34:=fun hu=>k182 hu p33
   let p35:=fun hu=>k187 hu a1
   let p36:=nn (fun hu=>k21 p34 hu p35)
   let p37:=fun hu=>k189 p36 hu
   let p38:=fun hu=>k464 hu a2
   k96 p19 p37 p38
  have k495:c 19 ≠ 2 → c 19 ≠ 1 → c 5 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k35 hu a1 a0)
   let p1:=fun hu=>k102 hu p0
   k472 a2 p1 a0
  have k496:c 57 = 2 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k392 hu
   let p1:=nn (fun hu=>k493 hu a0 a1)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k390 hu
   let p4:=nn (fun hu=>k491 hu a0 a1)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k385 hu a1
   let p7:=nn (fun hu=>k91 p5 hu p6)
   let p8:=fun hu=>k375 hu p7
   let p9:=nn (fun hu=>k83 p3 p8 hu)
   let p10:=fun hu=>k122 hu p9
   let p11:=fun hu=>k416 hu p10
   let p12:=fun hu=>k118 hu p4
   let p13:=nn (fun hu=>k5 p12 hu p10)
   let p14:=fun hu=>k113 p13 hu
   let p15:=nn (fun hu=>k12 p11 p14 hu)
   let p16:=nn (fun hu=>k495 hu p2 p15)
   let p17:=fun hu=>k249 p16 hu
   let p18:=nn (fun hu=>k36 hu p0 p17)
   let p19:=fun hu=>k256 p18 hu
   let p20:=fun hu=>k333 p1 hu
   let p21:=nn (fun hu=>k89 p19 p20 hu)
   let p22:=fun hu=>k330 p1 hu
   let p23:=fun hu=>k195 hu p1
   let p24:=fun hu=>k494 hu a0 a1
   let p25:=nn (fun hu=>k483 p21 hu p22 p23 p24 a1)
   let p26:=fun hu=>k144 p25 hu
   let p27:=fun hu=>k11 p25 hu
   let p28:=fun hu=>k116 p13 hu
   let p29:=fun hu=>k270 hu p4
   let p30:=fun hu=>k94 hu a0
   let p31:=fun hu=>k339 hu a0
   let p32:=fun hu=>k446 hu p28 p29 p30 p31
   let p33:=fun hu=>k266 hu a1
   let p34:=nn (fun hu=>k37 p32 hu p33)
   let p35:=fun hu=>k262 p34 hu
   let p36:=nn (fun hu=>k65 hu p35 p31)
   let p37:=fun hu=>k340 p36 hu
   let p38:=fun hu=>k464 hu a1
   let p39:=nn (fun hu=>k96 p37 hu p38)
   let p40:=fun hu=>k189 hu p39
   let p41:=fun hu=>k187 hu a0
   let p42:=nn (fun hu=>k21 hu p40 p41)
   let p43:=fun hu=>k182 p42 hu
   let p44:=fun hu=>k488 hu p27 p23 p43
   let p45:=fun hu=>k365 hu a1
   let p46:=fun hu=>k436 hu p45
   let p47:=fun hu=>k381 hu p7
   let p48:=nn (fun hu=>k84 p46 p47 hu)
   let p49:=fun hu=>k379 p48 hu
   k85 p26 p44 p49
  have k497:c 4 = 0 → c 50 ≠ 2 → c 28 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=fun hu=>k11 a0 hu
   let p2:=fun hu=>k488 hu p1 a3 a2
   k85 p0 p2 a1
  have k498:c 31 = 0 → c 28 ≠ 0 → c 53 = 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k156 hu a0
   let p1:=fun hu=>k164 hu a4
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=fun hu=>k365 hu a4
   let p5:=fun hu=>k436 hu p4
   let p6:=fun hu=>k310 a0 hu
   let p7:=fun hu=>k385 hu a4
   let p8:=nn (fun hu=>k91 p6 hu p7)
   let p9:=fun hu=>k381 hu p8
   let p10:=nn (fun hu=>k84 p5 p9 hu)
   let p11:=fun hu=>k379 p10 hu
   let p12:=fun hu=>k195 hu a3
   let p13:=fun hu=>k497 hu p11 a1 p12
   let p14:=fun hu=>k330 a3 hu
   let p15:=nn (fun hu=>k483 a2 p13 p14 p12 hu a4)
   let p16:=fun hu=>k356 hu p15
   let p17:=nn (fun hu=>k72 hu p3 p16)
   let p18:=fun hu=>k200 hu p17
   let p19:=nn (fun hu=>k22 p18 p12 hu)
   let p20:=fun hu=>k387 hu
   let p21:=fun hu=>k207 hu a2
   let p22:=nn (fun hu=>k26 hu p20 p21)
   let p23:=fun hu=>k203 p22 hu
   let p24:=nn (fun hu=>k68 p23 p14 hu)
   let p25:=fun hu=>k216 hu p24
   let p26:=nn (fun hu=>k452 a0 p19 p16 p25 hu a4)
   let p27:=fun hu=>k140 hu p19
   k488 p26 p27 p12 a1
  have k499:c 13 = 1 → c 52 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k93 hu p0 a2)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k391 hu
   let p4:=fun hu=>k226 a0 hu
   let p5:=nn (fun hu=>k88 a1 p4 hu)
   let p6:=fun hu=>k237 hu p5
   k32 p2 p3 p6
  have k500:c 41 = 1 → c 47 = 2 → c 31 ≠ 0 → c 1 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k373 a1 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k370 hu p3
   let p5:=fun hu=>k352 a0 hu
   let p6:=nn (fun hu=>k79 p4 p5 hu)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k53 hu p0 p7)
   let p9:=fun hu=>k306 p8 hu
   let p10:=fun hu=>k496 hu a4
   let p11:=fun hu=>k499 hu p9 p10
   let p12:=fun hu=>k164 hu a4
   let p13:=nn (fun hu=>k457 a0 hu p11 p4 p12)
   let p14:=fun hu=>k272 p13 hu
   let p15:=nn (fun hu=>k55 a2 hu p14)
   let p16:=fun hu=>k168 hu p8
   let p17:=fun hu=>k160 hu a0
   let p18:=nn (fun hu=>k14 hu p17 p12)
   let p19:=fun hu=>k123 hu p18
   let p20:=fun hu=>k134 hu p6
   let p21:=nn (fun hu=>k7 p19 hu p20)
   let p22:=fun hu=>k127 p21 hu
   let p23:=nn (fun hu=>k17 p16 p22 hu)
   let p24:=fun hu=>k167 p23 hu
   let p25:=nn (fun hu=>k30 hu p11 p24)
   let p26:=fun hu=>k220 p25 hu
   let p27:=fun hu=>k266 hu a4
   let p28:=nn (fun hu=>k37 p26 hu p27)
   k451 p15 a3 p28 a1 p12
  have k501:c 41 = 0 → c 28 ≠ 0 → c 12 ≠ 2 → c 10 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k276 hu a0
   let p1:=fun hu=>k281 hu a4
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k22 p3 a3 hu)
   let p5:=fun hu=>k365 hu a4
   let p6:=nn (fun hu=>k458 p2 p4 a2 hu p5)
   let p7:=fun hu=>k140 hu p4
   k488 p6 p7 a3 a1
  have k502:c 41 = 2 → c 53 = 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 a2 hu
   let p1:=fun hu=>k195 hu a2
   let p2:=fun hu=>k356 a0 hu
   let p3:=nn (fun hu=>k483 a1 hu p0 p1 p2 a3)
   let p4:=fun hu=>k202 hu a0
   let p5:=nn (fun hu=>k22 hu p1 p4)
   k138 p3 p5
  have k503:c 28 ≠ 0 → c 1 ≠ 2 → c 53 = 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k207 hu a2
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k330 a3 hu
   let p6:=nn (fun hu=>k68 p4 p5 hu)
   let p7:=fun hu=>k323 hu p6
   let p8:=nn (fun hu=>k59 hu p0 p7)
   let p9:=fun hu=>k325 p8 hu
   let p10:=fun hu=>k216 hu p6
   let p11:=fun hu=>k195 hu a3
   let p12:=fun hu=>k501 hu a0 p10 p11 a4
   let p13:=fun hu=>k502 hu a2 a3 a4
   let p14:=nn (fun hu=>k72 p12 hu p13)
   let p15:=fun hu=>k355 p14 hu
   let p16:=fun hu=>k498 hu a0 a2 a3 a4
   let p17:=fun hu=>k500 p14 hu p16 a1 a4
   k81 p9 p15 p17
  have k504:c 41 = 1 → c 1 ≠ 2 → c 47 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 a0 hu
   let p1:=nn (fun hu=>k81 a2 p0 hu)
   let p2:=fun hu=>k160 hu a0
   let p3:=fun hu=>k164 hu a3
   let p4:=nn (fun hu=>k14 hu p2 p3)
   let p5:=fun hu=>k156 p4 hu
   k500 a0 p1 p5 a1 a3
  have k505:c 1 ≠ 2 → c 53 = 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k503 hu a0 a1 a2 a3)
   let p1:=fun hu=>k182 hu p0
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k207 hu a1
   let p6:=nn (fun hu=>k26 hu p4 p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k330 a2 hu
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k323 hu p9
   let p11:=nn (fun hu=>k59 hu p3 p10)
   let p12:=fun hu=>k325 p11 hu
   let p13:=fun hu=>k504 hu a0 p12 a3
   let p14:=fun hu=>k502 hu a1 a2 a3
   let p15:=nn (fun hu=>k72 hu p13 p14)
   let p16:=fun hu=>k276 hu p15
   let p17:=fun hu=>k281 hu a3
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k191 hu p0
   let p20:=fun hu=>k195 hu a2
   let p21:=nn (fun hu=>k22 p19 p20 hu)
   let p22:=fun hu=>k216 hu p9
   let p23:=fun hu=>k365 hu a3
   let p24:=nn (fun hu=>k458 p18 p21 p22 hu p23)
   let p25:=fun hu=>k366 hu p24
   let p26:=nn (fun hu=>k77 p2 p25 hu)
   let p27:=fun hu=>k369 p26 hu
   let p28:=fun hu=>k444 hu p27
   let p29:=fun hu=>k300 p0 hu
   let p30:=nn (fun hu=>k87 p29 hu p27)
   let p31:=fun hu=>k246 hu p30
   let p32:=nn (fun hu=>k34 p28 p31 hu)
   let p33:=fun hu=>k181 hu p32
   let p34:=nn (fun hu=>k21 p1 hu p33)
   let p35:=fun hu=>k420 hu p28 p33
   let p36:=fun hu=>k496 hu a3
   let p37:=nn (fun hu=>k93 p35 hu p36)
   k186 p34 p37
  have k506:c 19 = 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k387 hu
   let p4:=fun hu=>k392 hu
   let p5:=fun hu=>k249 a0 hu
   let p6:=nn (fun hu=>k36 hu p4 p5)
   let p7:=fun hu=>k256 p6 hu
   let p8:=fun hu=>k333 a1 hu
   let p9:=nn (fun hu=>k89 p7 p8 hu)
   let p10:=fun hu=>k207 hu p9
   let p11:=nn (fun hu=>k26 hu p3 p10)
   let p12:=fun hu=>k203 p11 hu
   let p13:=fun hu=>k330 a1 hu
   let p14:=nn (fun hu=>k68 p12 p13 hu)
   let p15:=fun hu=>k323 hu p14
   let p16:=nn (fun hu=>k59 hu p2 p15)
   let p17:=fun hu=>k325 p16 hu
   let p18:=fun hu=>k390 hu
   let p19:=nn (fun hu=>k505 hu p9 a1 a2)
   let p20:=fun hu=>k122 p19 hu
   let p21:=nn (fun hu=>k83 p18 hu p20)
   let p22:=fun hu=>k375 p21 hu
   let p23:=fun hu=>k385 hu a2
   let p24:=nn (fun hu=>k91 hu p22 p23)
   let p25:=fun hu=>k310 hu p24
   let p26:=fun hu=>k120 p19 hu
   let p27:=nn (fun hu=>k55 p25 hu p26)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k164 hu a2
   let p30:=nn (fun hu=>k14 hu p28 p29)
   let p31:=fun hu=>k159 p30 hu
   let p32:=fun hu=>k502 hu p9 a1 a2
   let p33:=nn (fun hu=>k72 p31 hu p32)
   let p34:=fun hu=>k355 p33 hu
   let p35:=nn (fun hu=>k81 p17 p34 hu)
   let p36:=fun hu=>k373 p35 hu
   let p37:=nn (fun hu=>k95 hu p1 p36)
   let p38:=fun hu=>k370 hu p37
   let p39:=fun hu=>k352 p33 hu
   let p40:=nn (fun hu=>k79 p38 p39 hu)
   let p41:=fun hu=>k305 hu p40
   let p42:=nn (fun hu=>k53 hu p0 p41)
   let p43:=fun hu=>k306 p42 hu
   let p44:=fun hu=>k496 hu a2
   let p45:=fun hu=>k499 hu p43 p44
   let p46:=fun hu=>k168 hu p42
   let p47:=fun hu=>k123 hu p30
   let p48:=fun hu=>k134 hu p40
   let p49:=nn (fun hu=>k7 p47 hu p48)
   let p50:=fun hu=>k127 p49 hu
   let p51:=nn (fun hu=>k17 p46 p50 hu)
   let p52:=fun hu=>k167 p51 hu
   let p53:=nn (fun hu=>k30 hu p45 p52)
   let p54:=fun hu=>k220 p53 hu
   let p55:=fun hu=>k266 hu a2
   let p56:=nn (fun hu=>k37 p54 hu p55)
   let p57:=fun hu=>k171 hu p56
   let p58:=fun hu=>k117 p19 hu
   let p59:=nn (fun hu=>k19 hu p57 p58)
   let p60:=fun hu=>k176 p59 hu
   let p61:=fun hu=>k114 p19 hu
   let p62:=nn (fun hu=>k453 a0 p61 hu)
   let p63:=fun hu=>k99 p62 hu
   let p64:=nn (fun hu=>k12 p63 hu p61)
   let p65:=fun hu=>k151 p64 hu
   let p66:=fun hu=>k105 p62 hu
   let p67:=fun hu=>k259 p56 hu
   let p68:=nn (fun hu=>k48 p66 p67 hu)
   let p69:=fun hu=>k293 p68 hu
   k50 p60 p65 p69
  have k507:c 0 = 2 → c 26 ≠ 0 → c 32 ≠ 1 → c 59 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k48 a1 hu p3)
   let p5:=fun hu=>k295 p4 hu
   k96 p2 p5 a3
  have k508:c 1 ≠ 2 → c 36 = 1 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k416 hu a0
   let p1:=fun hu=>k253 hu a1
   let p2:=fun hu=>k506 hu a1 a2
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k472 hu p4 p2
   let p6:=nn (fun hu=>k12 p0 hu p5)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k2 p4 p7 hu)
   let p9:=fun hu=>k314 hu a1
   let p10:=fun hu=>k464 hu a2
   let p11:=nn (fun hu=>k507 p8 hu p9 p10)
   let p12:=fun hu=>k291 p11 hu
   let p13:=nn (fun hu=>k402 p6 p12 hu a0)
   let p14:=fun hu=>k258 hu p11
   let p15:=fun hu=>k266 hu a2
   let p16:=nn (fun hu=>k37 p14 hu p15)
   k171 p13 p16
  have k509:c 21 = 1 → c 31 ≠ 0 → c 1 = 2 → c 0 ≠ 0 → c 39 ≠ 1 → c 36 ≠ 2 → c 36 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k120 a2 hu
   let p1:=nn (fun hu=>k55 a1 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k14 hu p2 a7)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k171 hu a0
   let p6:=fun hu=>k117 a2 hu
   let p7:=nn (fun hu=>k19 hu p5 p6)
   let p8:=fun hu=>k173 p7 hu
   let p9:=fun hu=>k271 hu p1
   let p10:=nn (fun hu=>k42 p8 p9 hu)
   let p11:=fun hu=>k225 hu p10
   k480 a0 a2 a3 a4 a5 a6 p4 a1 p11 a7
  have k510:c 36 = 1 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k506 hu a0 a1
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k102 hu p2
   let p4:=fun hu=>k390 hu
   let p5:=nn (fun hu=>k508 hu a0 a1)
   let p6:=fun hu=>k122 p5 hu
   let p7:=nn (fun hu=>k83 p4 hu p6)
   let p8:=fun hu=>k375 p7 hu
   let p9:=fun hu=>k385 hu a1
   let p10:=nn (fun hu=>k91 hu p8 p9)
   let p11:=fun hu=>k310 hu p10
   let p12:=fun hu=>k330 a0 hu
   let p13:=fun hu=>k64 a0 hu
   let p14:=fun hu=>k62 hu a0
   let p15:=fun hu=>k164 hu a1
   let p16:=fun hu=>k509 hu p11 p5 p3 p12 p13 p14 p15
   let p17:=fun hu=>k266 hu a1
   let p18:=nn (fun hu=>k37 hu p16 p17)
   let p19:=fun hu=>k258 p18 hu
   let p20:=fun hu=>k314 hu a0
   let p21:=fun hu=>k464 hu a1
   let p22:=fun hu=>k507 hu p19 p20 p21
   let p23:=nn (fun hu=>k2 p3 hu p22)
   let p24:=fun hu=>k100 p23 hu
   let p25:=fun hu=>k114 p5 hu
   let p26:=nn (fun hu=>k12 hu p24 p25)
   let p27:=fun hu=>k150 p26 hu
   let p28:=fun hu=>k170 hu p18
   let p29:=fun hu=>k117 p5 hu
   let p30:=nn (fun hu=>k19 p28 hu p29)
   let p31:=fun hu=>k177 p30 hu
   let p32:=fun hu=>k106 p23 hu
   let p33:=nn (fun hu=>k48 p19 p32 hu)
   let p34:=fun hu=>k293 p33 hu
   k50 p27 p31 p34
  have k511:c 28 = 2 → c 9 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k444 hu p0
   let p2:=fun hu=>k184 hu a0
   let p3:=fun hu=>k420 hu p1 p2
   let p4:=nn (fun hu=>k21 a1 hu p2)
   let p5:=fun hu=>k186 p4 hu
   k93 p3 p5 a2
  have k512:c 51 ≠ 2 → c 17 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k444 hu a0
   let p1:=nn (fun hu=>k87 a2 hu a0)
   let p2:=fun hu=>k246 hu p1
   k34 p0 p2 a1
  have k513:c 51 ≠ 2 → c 51 ≠ 0 → c 9 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k512 a0 hu a1)
   let p1:=fun hu=>k181 hu p0
   let p2:=nn (fun hu=>k21 a2 hu p1)
   let p3:=fun hu=>k444 hu a0
   let p4:=fun hu=>k420 hu p3 p1
   let p5:=nn (fun hu=>k93 p4 hu a3)
   k186 p2 p5
  have k514:c 46 = 2 → c 2 ≠ 0 → c 13 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k305 hu a0
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k168 hu p2
   let p4:=fun hu=>k134 hu a0
   let p5:=nn (fun hu=>k7 a1 hu p4)
   let p6:=fun hu=>k127 p5 hu
   let p7:=nn (fun hu=>k17 p3 p6 hu)
   let p8:=fun hu=>k306 p2 hu
   let p9:=fun hu=>k499 hu p8 a3
   let p10:=nn (fun hu=>k30 a2 p9 hu)
   k167 p7 p10
  have k515:c 0 = 1 → c 27 ≠ 1 → c 5 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k12 hu p0 a2)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k106 a0 hu
   let p4:=nn (fun hu=>k48 a3 p3 hu)
   let p5:=fun hu=>k293 p4 hu
   k50 p2 a1 p5
  have k516:c 47 = 2 → c 46 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k373 a0 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k370 hu p2
   let p4:=fun hu=>k356 hu a0
   let p5:=nn (fun hu=>k72 a2 hu p4)
   let p6:=fun hu=>k352 p5 hu
   k79 p3 p6 a1
  have k517:c 1 = 2 → c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k170 hu a1
   let p2:=fun hu=>k117 a0 hu
   let p3:=nn (fun hu=>k19 p1 hu p2)
   let p4:=fun hu=>k177 p3 hu
   let p5:=fun hu=>k114 a0 hu
   let p6:=fun hu=>k258 a1 hu
   let p7:=fun hu=>k515 hu p4 p5 p6
   let p8:=nn (fun hu=>k2 a2 p7 hu)
   let p9:=fun hu=>k464 hu a3
   let p10:=nn (fun hu=>k507 p8 p6 hu p9)
   let p11:=fun hu=>k298 hu p10
   let p12:=fun hu=>k107 p8 hu
   let p13:=nn (fun hu=>k48 p6 hu p12)
   let p14:=fun hu=>k295 p13 hu
   let p15:=nn (fun hu=>k96 hu p14 p9)
   let p16:=fun hu=>k188 hu p15
   let p17:=fun hu=>k496 hu a3
   let p18:=fun hu=>k511 hu p16 p17
   let p19:=nn (fun hu=>k51 hu p11 p18)
   let p20:=fun hu=>k300 p19 hu
   let p21:=nn (fun hu=>k513 hu p20 p16 p17)
   let p22:=fun hu=>k369 hu p21
   let p23:=nn (fun hu=>k77 p0 hu p22)
   let p24:=fun hu=>k390 hu
   let p25:=fun hu=>k122 a0 hu
   let p26:=nn (fun hu=>k83 p24 hu p25)
   let p27:=fun hu=>k375 p26 hu
   let p28:=fun hu=>k385 hu a3
   let p29:=nn (fun hu=>k91 hu p27 p28)
   let p30:=fun hu=>k510 hu a3
   let p31:=fun hu=>k191 hu p19
   let p32:=fun hu=>k149 hu p21
   let p33:=fun hu=>k120 a0 hu
   let p34:=fun hu=>k310 hu p29
   let p35:=nn (fun hu=>k55 p34 hu p33)
   let p36:=fun hu=>k157 hu p35
   let p37:=fun hu=>k164 hu a3
   let p38:=nn (fun hu=>k14 hu p36 p37)
   let p39:=fun hu=>k123 hu p38
   let p40:=fun hu=>k220 hu a1
   let p41:=fun hu=>k514 hu p39 p40 p17
   let p42:=fun hu=>k159 p38 hu
   let p43:=fun hu=>k516 hu p41 p42
   let p44:=nn (fun hu=>k427 p29 p30 p31 p32 hu p33 p43 a3)
   k366 p23 p44
  have k518:c 4 = 0 → c 50 = 1 → c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 a2 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k366 hu a1
   let p3:=nn (fun hu=>k77 p1 p2 hu)
   let p4:=fun hu=>k369 p3 hu
   let p5:=fun hu=>k147 a0 hu
   let p6:=fun hu=>k496 hu a4
   let p7:=nn (fun hu=>k513 p4 p5 hu p6)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k464 hu a4
   let p10:=nn (fun hu=>k96 p8 hu p9)
   let p11:=fun hu=>k317 hu p10
   let p12:=fun hu=>k507 hu p0 p11 p9
   let p13:=nn (fun hu=>k2 a3 hu p12)
   let p14:=fun hu=>k517 hu a2 a3 a4
   let p15:=fun hu=>k416 hu p14
   let p16:=fun hu=>k182 p7 hu
   let p17:=nn (fun hu=>k405 a0 p16 hu p4)
   let p18:=nn (fun hu=>k487 p17 hu p16 p11)
   let p19:=fun hu=>k492 p18 p11 hu
   let p20:=nn (fun hu=>k12 p15 hu p19)
   k100 p13 p20
  have k519:c 28 = 0 → c 51 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k182 hu a0
   k513 a1 p0 p1 a2
  have k520:c 50 = 1 → c 10 ≠ 0 → c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 a2 hu
   let p1:=fun hu=>k518 hu a0 a2 a3 a4
   let p2:=fun hu=>k145 hu a0
   let p3:=nn (fun hu=>k10 p1 p2 hu)
   let p4:=fun hu=>k149 p3 hu
   let p5:=fun hu=>k496 hu a4
   let p6:=fun hu=>k519 hu p4 p5
   let p7:=fun hu=>k140 p3 hu
   let p8:=nn (fun hu=>k22 a1 hu p7)
   let p9:=fun hu=>k192 p8 hu
   let p10:=nn (fun hu=>k51 p6 p9 hu)
   let p11:=nn (fun hu=>k511 p10 hu p5)
   let p12:=fun hu=>k188 p11 hu
   let p13:=fun hu=>k464 hu a4
   let p14:=nn (fun hu=>k96 p12 hu p13)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k507 hu p0 p15 p13
   let p17:=nn (fun hu=>k2 a3 hu p16)
   let p18:=fun hu=>k517 hu a2 a3 a4
   let p19:=fun hu=>k416 hu p18
   let p20:=nn (fun hu=>k487 p8 hu p6 p15)
   let p21:=fun hu=>k492 p20 p15 hu
   let p22:=nn (fun hu=>k12 p19 hu p21)
   k100 p17 p22
  have k521:c 10 ≠ 0 → c 47 ≠ 2 → c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 a2 hu
   let p1:=fun hu=>k365 hu a4
   let p2:=fun hu=>k436 hu p1
   let p3:=fun hu=>k510 hu a4
   let p4:=fun hu=>k520 hu a0 a2 a3 a4
   let p5:=nn (fun hu=>k435 p2 p3 a0 hu p4 a1 a4)
   let p6:=fun hu=>k149 p5 hu
   let p7:=fun hu=>k496 hu a4
   let p8:=fun hu=>k519 hu p6 p7
   let p9:=fun hu=>k140 p5 hu
   let p10:=nn (fun hu=>k22 a0 hu p9)
   let p11:=fun hu=>k192 p10 hu
   let p12:=nn (fun hu=>k51 p8 p11 hu)
   let p13:=nn (fun hu=>k511 p12 hu p7)
   let p14:=fun hu=>k188 p13 hu
   let p15:=fun hu=>k464 hu a4
   let p16:=nn (fun hu=>k96 p14 hu p15)
   let p17:=fun hu=>k317 hu p16
   let p18:=fun hu=>k507 hu p0 p17 p15
   let p19:=nn (fun hu=>k2 a3 hu p18)
   let p20:=fun hu=>k517 hu a2 a3 a4
   let p21:=fun hu=>k416 hu p20
   let p22:=nn (fun hu=>k487 p10 hu p8 p17)
   let p23:=fun hu=>k492 p22 p17 hu
   let p24:=nn (fun hu=>k12 p21 hu p23)
   k100 p19 p24
  have k522:c 10 = 0 → c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k517 hu a1 a2 a3
   let p2:=fun hu=>k416 hu p1
   let p3:=fun hu=>k194 a0 hu
   let p4:=fun hu=>k510 hu a3
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k472 hu a2 p6
   let p8:=nn (fun hu=>k12 p2 hu p7)
   let p9:=fun hu=>k100 hu p8
   let p10:=nn (fun hu=>k2 a2 p9 hu)
   let p11:=fun hu=>k258 a1 hu
   let p12:=fun hu=>k464 hu a3
   let p13:=nn (fun hu=>k507 p10 p11 hu p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=nn (fun hu=>k51 p0 p14 hu)
   let p16:=fun hu=>k107 p10 hu
   let p17:=nn (fun hu=>k48 p11 hu p16)
   let p18:=fun hu=>k295 p17 hu
   let p19:=nn (fun hu=>k96 hu p18 p12)
   let p20:=fun hu=>k188 hu p19
   let p21:=fun hu=>k496 hu a3
   k511 p15 p20 p21
  have k523:c 21 = 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k522 hu a0 a1 a2
   let p2:=fun hu=>k520 hu p1 a0 a1 a2
   let p3:=fun hu=>k517 hu a0 a1 a2
   let p4:=nn (fun hu=>k521 p1 hu a0 a1 a2)
   let p5:=fun hu=>k82 hu p4
   let p6:=fun hu=>k504 hu p3 p5 a2
   let p7:=fun hu=>k356 hu p4
   let p8:=nn (fun hu=>k72 hu p6 p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k281 hu a2
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k274 p11 hu
   let p13:=fun hu=>k365 hu a2
   let p14:=fun hu=>k436 hu p13
   let p15:=fun hu=>k434 hu p12 p14 p13
   let p16:=nn (fun hu=>k85 hu p2 p15)
   let p17:=fun hu=>k144 hu p16
   let p18:=fun hu=>k219 hu p4
   let p19:=fun hu=>k458 p11 hu p18 p2 p13
   let p20:=nn (fun hu=>k22 p1 hu p19)
   let p21:=fun hu=>k139 hu p20
   let p22:=nn (fun hu=>k10 p17 p21 hu)
   let p23:=fun hu=>k149 p22 hu
   let p24:=fun hu=>k496 hu a2
   let p25:=fun hu=>k519 hu p23 p24
   let p26:=fun hu=>k192 p20 hu
   let p27:=nn (fun hu=>k51 p25 p26 hu)
   let p28:=nn (fun hu=>k511 p27 hu p24)
   let p29:=fun hu=>k188 p28 hu
   let p30:=fun hu=>k464 hu a2
   let p31:=nn (fun hu=>k96 p29 hu p30)
   let p32:=fun hu=>k317 hu p31
   let p33:=fun hu=>k507 hu p0 p32 p30
   let p34:=nn (fun hu=>k2 a1 hu p33)
   let p35:=fun hu=>k416 hu p3
   let p36:=nn (fun hu=>k487 p20 hu p25 p32)
   let p37:=fun hu=>k492 p36 p32 hu
   let p38:=nn (fun hu=>k12 p35 hu p37)
   k100 p34 p38
  have k524:c 36 = 2 → c 32 ≠ 1 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k394 hu
   let p3:=fun hu=>k523 hu a2 a3
   let p4:=fun hu=>k266 hu a3
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k221 hu p5
   let p7:=fun hu=>k171 hu p5
   let p8:=fun hu=>k254 hu a0
   let p9:=fun hu=>k472 hu a2 p8
   let p10:=fun hu=>k259 p5 hu
   let p11:=nn (fun hu=>k471 p9 hu p7 p10 a2)
   let p12:=fun hu=>k117 p11 hu
   let p13:=nn (fun hu=>k19 hu p7 p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=fun hu=>k390 hu
   let p16:=fun hu=>k122 p11 hu
   let p17:=nn (fun hu=>k83 p15 hu p16)
   let p18:=fun hu=>k375 p17 hu
   let p19:=fun hu=>k385 hu a3
   let p20:=nn (fun hu=>k91 hu p18 p19)
   let p21:=fun hu=>k310 hu p20
   let p22:=fun hu=>k120 p11 hu
   let p23:=nn (fun hu=>k55 p21 hu p22)
   let p24:=fun hu=>k271 hu p23
   let p25:=nn (fun hu=>k42 p14 p24 hu)
   let p26:=fun hu=>k225 hu p25
   let p27:=nn (fun hu=>k30 hu p6 p26)
   let p28:=fun hu=>k165 hu p27
   let p29:=fun hu=>k164 hu a3
   let p30:=nn (fun hu=>k415 p23 hu p14 p29)
   let p31:=fun hu=>k127 p30 hu
   let p32:=nn (fun hu=>k17 p28 p31 hu)
   let p33:=fun hu=>k169 p32 hu
   let p34:=nn (fun hu=>k53 hu p2 p33)
   let p35:=fun hu=>k304 p34 hu
   let p36:=fun hu=>k133 p30 hu
   let p37:=nn (fun hu=>k79 p35 p36 hu)
   let p38:=fun hu=>k371 p37 hu
   let p39:=nn (fun hu=>k95 hu p1 p38)
   let p40:=fun hu=>k372 hu p39
   let p41:=fun hu=>k157 hu p23
   let p42:=nn (fun hu=>k14 hu p41 p29)
   let p43:=fun hu=>k159 p42 hu
   let p44:=fun hu=>k353 hu p37
   let p45:=nn (fun hu=>k72 p43 hu p44)
   let p46:=fun hu=>k355 p45 hu
   let p47:=nn (fun hu=>k81 p40 p46 hu)
   let p48:=fun hu=>k326 hu p47
   let p49:=nn (fun hu=>k59 hu p0 p48)
   let p50:=fun hu=>k322 p49 hu
   let p51:=fun hu=>k277 hu p45
   let p52:=fun hu=>k281 hu a3
   let p53:=nn (fun hu=>k44 hu p51 p52)
   let p54:=fun hu=>k208 hu p53
   let p55:=fun hu=>k219 hu p47
   let p56:=nn (fun hu=>k27 p54 hu p55)
   let p57:=fun hu=>k215 p56 hu
   let p58:=fun hu=>k331 a0 hu
   k68 p50 p57 p58
  have k525:c 32 ≠ 1 → c 28 ≠ 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k365 hu a3
   let p1:=fun hu=>k436 hu p0
   let p2:=fun hu=>k510 hu a3
   let p3:=fun hu=>k524 hu a0 a2 a3
   let p4:=nn (fun hu=>k61 hu p2 p3)
   let p5:=fun hu=>k194 hu p4
   let p6:=fun hu=>k487 hu p3 a1 a0
   let p7:=nn (fun hu=>k22 p5 p6 hu)
   let p8:=fun hu=>k140 hu p7
   let p9:=fun hu=>k488 hu p8 p6 a1
   let p10:=nn (fun hu=>k435 p1 p2 p5 p8 p9 hu a3)
   let p11:=fun hu=>k219 hu p10
   let p12:=fun hu=>k501 hu a1 p11 p6 a3
   let p13:=fun hu=>k202 p7 hu
   let p14:=fun hu=>k452 hu p7 p13 p11 p9 a3
   let p15:=fun hu=>k313 hu p4
   let p16:=nn (fun hu=>k57 p15 a0 hu)
   let p17:=fun hu=>k110 hu p16
   let p18:=fun hu=>k252 hu p4
   let p19:=nn (fun hu=>k467 a2 hu p17 p18)
   let p20:=fun hu=>k114 hu p19
   let p21:=fun hu=>k500 hu p10 p14 p20 a3
   k72 p12 p21 p13
  have k526:c 28 ≠ 0 → c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k525 hu a0 a1 a2)
   let p1:=fun hu=>k298 hu p0
   let p2:=nn (fun hu=>k51 a0 p1 hu)
   let p3:=fun hu=>k317 p0 hu
   let p4:=fun hu=>k464 hu a2
   let p5:=nn (fun hu=>k96 hu p3 p4)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k496 hu a2
   k511 p2 p6 p7
  have k527:c 32 = 1 → c 26 ≠ 1 → c 0 ≠ 0 → c 59 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k96 hu p0 a3)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k2 a2 p3 hu)
   let p5:=fun hu=>k107 p4 hu
   k48 p2 a1 p5
  have k528:c 0 ≠ 0 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k526 hu a0 a1)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k182 hu p1
   let p4:=fun hu=>k496 hu a1
   let p5:=nn (fun hu=>k513 hu p2 p3 p4)
   let p6:=fun hu=>k369 hu p5
   let p7:=nn (fun hu=>k77 p0 hu p6)
   let p8:=fun hu=>k366 p7 hu
   let p9:=fun hu=>k297 p1 hu
   let p10:=fun hu=>k523 hu a0 a1
   let p11:=fun hu=>k266 hu a1
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k259 p12 hu
   let p14:=fun hu=>k464 hu a1
   let p15:=fun hu=>k527 hu p13 a0 p14
   let p16:=nn (fun hu=>k57 p9 p15 hu)
   let p17:=fun hu=>k110 hu p16
   let p18:=fun hu=>k510 hu a1
   let p19:=fun hu=>k315 p16 hu
   let p20:=nn (fun hu=>k61 hu p18 p19)
   let p21:=fun hu=>k252 hu p20
   let p22:=nn (fun hu=>k467 a0 hu p17 p21)
   let p23:=fun hu=>k114 hu p22
   let p24:=fun hu=>k365 hu a1
   let p25:=fun hu=>k436 hu p24
   let p26:=fun hu=>k191 hu p1
   let p27:=fun hu=>k149 hu p5
   let p28:=nn (fun hu=>k435 p25 p18 p26 p27 p8 hu a1)
   let p29:=fun hu=>k82 hu p28
   let p30:=fun hu=>k504 hu p23 p29 a1
   let p31:=fun hu=>k356 hu p28
   let p32:=nn (fun hu=>k72 hu p30 p31)
   let p33:=fun hu=>k276 hu p32
   let p34:=fun hu=>k281 hu a1
   let p35:=nn (fun hu=>k44 p33 hu p34)
   let p36:=fun hu=>k274 p35 hu
   let p37:=fun hu=>k434 hu p36 p25 p24
   let p38:=nn (fun hu=>k85 hu p8 p37)
   let p39:=fun hu=>k144 hu p38
   let p40:=fun hu=>k219 hu p28
   let p41:=fun hu=>k458 p35 hu p40 p8 p24
   let p42:=nn (fun hu=>k22 p26 hu p41)
   let p43:=fun hu=>k139 hu p42
   k10 p39 p43 p27
  have k529:c 24 = 1 → c 12 ≠ 2 → c 50 ≠ 1 → c 4 ≠ 2 → c 10 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k458 a0 hu a1 a2 a5
   let p1:=nn (fun hu=>k22 a4 hu p0)
   let p2:=fun hu=>k139 hu p1
   let p3:=nn (fun hu=>k10 hu p2 a3)
   let p4:=fun hu=>k274 a0 hu
   let p5:=fun hu=>k436 hu a5
   let p6:=fun hu=>k434 hu p4 p5 a5
   let p7:=nn (fun hu=>k85 hu a2 p6)
   k144 p3 p7
  have k530:c 1 = 2 → c 8 ≠ 1 → c 27 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=nn (fun hu=>k19 hu a1 p0)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k114 a0 hu
   let p4:=nn (fun hu=>k12 a3 hu p3)
   let p5:=fun hu=>k151 p4 hu
   k50 p2 p5 a2
  have k531:c 10 ≠ 1 → c 47 ≠ 2 → c 10 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k365 hu a3
   let p2:=fun hu=>k436 hu p1
   let p3:=fun hu=>k510 hu a3
   let p4:=nn (fun hu=>k22 a2 a0 hu)
   let p5:=fun hu=>k140 hu p4
   let p6:=nn (fun hu=>k435 p2 p3 a2 p5 hu a1 a3)
   let p7:=fun hu=>k366 hu p6
   let p8:=nn (fun hu=>k488 p6 p5 a0 hu)
   let p9:=fun hu=>k496 hu a3
   let p10:=nn (fun hu=>k519 p8 hu p9)
   let p11:=fun hu=>k369 hu p10
   k77 p0 p7 p11
  have k532:c 47 ≠ 2 → c 32 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k510 hu a2
   let p2:=nn (fun hu=>k528 hu a2)
   let p3:=fun hu=>k108 p2 hu
   let p4:=nn (fun hu=>k57 p3 a1 hu)
   let p5:=fun hu=>k315 p4 hu
   let p6:=nn (fun hu=>k61 hu p1 p5)
   let p7:=fun hu=>k194 hu p6
   let p8:=nn (fun hu=>k531 hu a0 p7 a2)
   let p9:=nn (fun hu=>k487 p8 p5 hu a1)
   let p10:=fun hu=>k496 hu a2
   let p11:=nn (fun hu=>k519 p9 hu p10)
   let p12:=fun hu=>k369 hu p11
   let p13:=nn (fun hu=>k77 p0 hu p12)
   let p14:=fun hu=>k365 hu a2
   let p15:=fun hu=>k436 hu p14
   let p16:=fun hu=>k149 hu p11
   let p17:=nn (fun hu=>k435 p15 p1 p7 p16 hu a0 a2)
   k366 p13 p17
  have k533:c 51 = 2 → c 24 = 1 → c 12 ≠ 2 → c 10 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k369 hu a0
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k149 hu a0
   let p4:=nn (fun hu=>k529 a1 a2 hu p3 a3 a4)
   k366 p2 p4
  have k534:c 41 = 0 → c 32 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 hu a0
   let p1:=fun hu=>k281 hu a2
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=nn (fun hu=>k532 hu a1 a2)
   let p4:=fun hu=>k219 hu p3
   let p5:=fun hu=>k200 hu a0
   let p6:=fun hu=>k365 hu a2
   let p7:=fun hu=>k533 hu p2 p4 p5 p6
   let p8:=fun hu=>k496 hu a2
   let p9:=fun hu=>k519 hu p7 p8
   let p10:=nn (fun hu=>k528 hu a2)
   let p11:=fun hu=>k108 p10 hu
   let p12:=nn (fun hu=>k57 p11 a1 hu)
   let p13:=fun hu=>k299 hu p12
   let p14:=nn (fun hu=>k51 p9 hu p13)
   let p15:=fun hu=>k192 hu p14
   k501 a0 p9 p4 p15 a2
  have k535:c 32 ≠ 1 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k528 hu a1)
   let p1:=fun hu=>k105 p0 hu
   let p2:=nn (fun hu=>k532 hu a0 a1)
   let p3:=fun hu=>k534 hu a0 a1
   let p4:=nn (fun hu=>k516 p2 hu p3)
   let p5:=fun hu=>k356 hu p2
   let p6:=nn (fun hu=>k72 p3 hu p5)
   let p7:=fun hu=>k160 hu p6
   let p8:=fun hu=>k164 hu a1
   let p9:=nn (fun hu=>k14 hu p7 p8)
   let p10:=fun hu=>k123 hu p9
   let p11:=fun hu=>k496 hu a1
   let p12:=nn (fun hu=>k514 p4 p10 hu p11)
   let p13:=fun hu=>k220 p12 hu
   let p14:=fun hu=>k266 hu a1
   let p15:=nn (fun hu=>k37 p13 hu p14)
   let p16:=fun hu=>k259 p15 hu
   let p17:=nn (fun hu=>k48 p1 p16 hu)
   let p18:=fun hu=>k82 hu p2
   let p19:=nn (fun hu=>k504 p6 hu p18 a1)
   let p20:=fun hu=>k171 hu p15
   let p21:=fun hu=>k99 p0 hu
   let p22:=nn (fun hu=>k530 p19 p20 hu p21)
   k293 p17 p22
  have k536:c 60 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k528 hu a0)
   let p1:=fun hu=>k105 p0 hu
   let p2:=fun hu=>k365 hu a0
   let p3:=fun hu=>k436 hu p2
   let p4:=fun hu=>k510 hu a0
   let p5:=nn (fun hu=>k535 hu a0)
   let p6:=fun hu=>k298 hu p5
   let p7:=fun hu=>k317 p5 hu
   let p8:=fun hu=>k464 hu a0
   let p9:=nn (fun hu=>k96 hu p7 p8)
   let p10:=fun hu=>k188 hu p9
   let p11:=fun hu=>k496 hu a0
   let p12:=fun hu=>k511 hu p10 p11
   let p13:=nn (fun hu=>k51 hu p6 p12)
   let p14:=fun hu=>k191 hu p13
   let p15:=fun hu=>k300 p13 hu
   let p16:=nn (fun hu=>k513 hu p15 p10 p11)
   let p17:=fun hu=>k149 hu p16
   let p18:=fun hu=>k389 hu
   let p19:=fun hu=>k369 hu p16
   let p20:=nn (fun hu=>k77 p18 hu p19)
   let p21:=fun hu=>k366 p20 hu
   let p22:=nn (fun hu=>k435 p3 p4 p14 p17 p21 hu a0)
   let p23:=fun hu=>k219 hu p22
   let p24:=fun hu=>k529 hu p23 p21 p17 p14 p2
   let p25:=fun hu=>k281 hu a0
   let p26:=nn (fun hu=>k44 hu p24 p25)
   let p27:=fun hu=>k276 p26 hu
   let p28:=nn (fun hu=>k516 p22 hu p27)
   let p29:=fun hu=>k356 hu p22
   let p30:=nn (fun hu=>k72 p27 hu p29)
   let p31:=fun hu=>k160 hu p30
   let p32:=fun hu=>k164 hu a0
   let p33:=nn (fun hu=>k14 hu p31 p32)
   let p34:=fun hu=>k123 hu p33
   let p35:=nn (fun hu=>k514 p28 p34 hu p11)
   let p36:=fun hu=>k220 p35 hu
   let p37:=fun hu=>k266 hu a0
   let p38:=nn (fun hu=>k37 p36 hu p37)
   let p39:=fun hu=>k259 p38 hu
   let p40:=nn (fun hu=>k48 p1 p39 hu)
   let p41:=fun hu=>k82 hu p22
   let p42:=nn (fun hu=>k504 p30 hu p41 a0)
   let p43:=fun hu=>k171 hu p38
   let p44:=fun hu=>k99 p0 hu
   let p45:=nn (fun hu=>k530 p42 p43 hu p44)
   k293 p40 p45
  have k537:c 21 = 1 → c 26 ≠ 2 → c 55 ≠ 1 → c 47 = 2 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k326 hu a3
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k322 p2 hu
   let p4:=fun hu=>k201 hu a4
   let p5:=fun hu=>k262 a0 hu
   let p6:=fun hu=>k259 a0 hu
   let p7:=nn (fun hu=>k48 hu p6 a1)
   let p8:=fun hu=>k105 hu p7
   let p9:=nn (fun hu=>k527 a5 p6 p8 hu)
   let p10:=fun hu=>k342 hu p9
   let p11:=nn (fun hu=>k65 hu p5 p10)
   let p12:=fun hu=>k337 p11 hu
   let p13:=nn (fun hu=>k93 p12 hu a6)
   let p14:=fun hu=>k186 hu p13
   let p15:=fun hu=>k190 hu p9
   let p16:=nn (fun hu=>k21 hu p14 p15)
   let p17:=fun hu=>k182 p16 hu
   let p18:=fun hu=>k298 hu a5
   let p19:=nn (fun hu=>k51 p17 p18 hu)
   let p20:=fun hu=>k193 hu p19
   let p21:=nn (fun hu=>k22 hu p4 p20)
   let p22:=fun hu=>k194 p21 hu
   let p23:=fun hu=>k314 a5 hu
   let p24:=nn (fun hu=>k61 p22 p23 hu)
   let p25:=fun hu=>k331 p24 hu
   let p26:=nn (fun hu=>k68 p3 hu p25)
   let p27:=fun hu=>k215 hu p26
   let p28:=fun hu=>k219 hu a3
   let p29:=nn (fun hu=>k27 hu p27 p28)
   let p30:=fun hu=>k211 p29 hu
   let p31:=fun hu=>k197 p21 hu
   let p32:=fun hu=>k344 hu p26
   let p33:=nn (fun hu=>k67 p31 p32 hu)
   let p34:=fun hu=>k321 hu p33
   let p35:=nn (fun hu=>k58 p30 hu p34)
   let p36:=fun hu=>k283 hu p35
   let p37:=fun hu=>k265 a0 hu
   let p38:=fun hu=>k536 hu
   let p39:=nn (fun hu=>k98 hu p37 p38)
   let p40:=fun hu=>k279 hu p39
   let p41:=fun hu=>k277 hu a4
   let p42:=nn (fun hu=>k44 p40 p41 hu)
   let p43:=fun hu=>k275 p42 hu
   let p44:=nn (fun hu=>k45 hu p36 p43)
   let p45:=fun hu=>k288 p44 hu
   let p46:=fun hu=>k302 p19 hu
   let p47:=fun hu=>k405 hu p17 p4 p46
   let p48:=fun hu=>k142 hu p35
   let p49:=nn (fun hu=>k10 p47 p48 hu)
   let p50:=fun hu=>k146 p49 hu
   let p51:=nn (fun hu=>k85 p45 hu p50)
   let p52:=fun hu=>k378 hu p51
   let p53:=fun hu=>k383 hu p39
   let p54:=nn (fun hu=>k91 p53 a2 hu)
   let p55:=fun hu=>k382 hu p54
   let p56:=nn (fun hu=>k84 hu p52 p55)
   let p57:=fun hu=>k350 hu p56
   let p58:=fun hu=>k397 hu
   let p59:=fun hu=>k389 hu
   let p60:=fun hu=>k366 hu p51
   let p61:=nn (fun hu=>k77 p59 p60 hu)
   let p62:=fun hu=>k349 hu p61
   k71 p57 p58 p62
  have k538:c 28 ≠ 0 → c 55 ≠ 1 → c 47 = 2 → c 41 = 1 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k326 hu a2
   let p4:=nn (fun hu=>k59 hu p2 p3)
   let p5:=fun hu=>k322 p4 hu
   let p6:=fun hu=>k201 hu a3
   let p7:=fun hu=>k298 hu a4
   let p8:=nn (fun hu=>k51 a0 p7 hu)
   let p9:=fun hu=>k193 hu p8
   let p10:=nn (fun hu=>k22 hu p6 p9)
   let p11:=fun hu=>k194 p10 hu
   let p12:=fun hu=>k314 a4 hu
   let p13:=nn (fun hu=>k61 p11 p12 hu)
   let p14:=fun hu=>k331 p13 hu
   let p15:=nn (fun hu=>k68 p5 hu p14)
   let p16:=fun hu=>k215 hu p15
   let p17:=fun hu=>k219 hu a2
   let p18:=nn (fun hu=>k27 hu p16 p17)
   let p19:=fun hu=>k211 p18 hu
   let p20:=fun hu=>k197 p10 hu
   let p21:=fun hu=>k344 hu p15
   let p22:=nn (fun hu=>k67 p20 p21 hu)
   let p23:=fun hu=>k321 hu p22
   let p24:=nn (fun hu=>k58 p19 hu p23)
   let p25:=fun hu=>k283 hu p24
   let p26:=fun hu=>k208 p18 hu
   let p27:=fun hu=>k277 hu a3
   let p28:=nn (fun hu=>k44 p26 p27 hu)
   let p29:=fun hu=>k275 p28 hu
   let p30:=nn (fun hu=>k45 hu p25 p29)
   let p31:=fun hu=>k288 p30 hu
   let p32:=fun hu=>k302 p8 hu
   let p33:=fun hu=>k405 hu a0 p6 p32
   let p34:=fun hu=>k142 hu p24
   let p35:=nn (fun hu=>k10 p33 p34 hu)
   let p36:=fun hu=>k146 p35 hu
   let p37:=nn (fun hu=>k85 p31 hu p36)
   let p38:=fun hu=>k366 hu p37
   let p39:=nn (fun hu=>k77 p1 p38 hu)
   let p40:=fun hu=>k349 hu p39
   let p41:=nn (fun hu=>k71 hu p0 p40)
   let p42:=fun hu=>k350 p41 hu
   let p43:=fun hu=>k378 hu p37
   let p44:=nn (fun hu=>k84 p42 p43 hu)
   let p45:=fun hu=>k382 p44 hu
   let p46:=nn (fun hu=>k91 hu a1 p45)
   let p47:=fun hu=>k383 p46 hu
   let p48:=fun hu=>k285 p30 hu
   let p49:=fun hu=>k362 hu p44
   let p50:=nn (fun hu=>k76 p48 hu p49)
   let p51:=fun hu=>k364 p50 hu
   let p52:=fun hu=>k536 hu
   k98 p47 p51 p52
  have k539:c 21 = 2 → c 9 ≠ 0 → c 13 ≠ 1 → c 59 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k30 hu a2 p0)
   let p2:=fun hu=>k227 p1 hu
   let p3:=nn (fun hu=>k93 p2 hu a4)
   let p4:=fun hu=>k338 hu p3
   let p5:=fun hu=>k263 a0 hu
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k340 p6 hu
   let p8:=fun hu=>k186 hu p3
   let p9:=nn (fun hu=>k21 a1 p8 hu)
   let p10:=fun hu=>k190 p9 hu
   k96 p7 a3 p10
  have k540:c 8 ≠ 1 → c 1 = 2 → c 47 = 2 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k114 a1 hu
   let p1:=fun hu=>k117 a1 hu
   let p2:=nn (fun hu=>k19 hu a0 p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k122 a1 hu
   let p6:=nn (fun hu=>k83 p4 hu p5)
   let p7:=fun hu=>k375 p6 hu
   let p8:=nn (fun hu=>k538 hu p7 a2 a3 a4)
   let p9:=fun hu=>k182 hu p8
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k73 hu a3
   let p12:=nn (fun hu=>k516 a2 hu p11)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k53 hu p10 p13)
   let p15:=fun hu=>k306 p14 hu
   let p16:=fun hu=>k499 hu p15 a5
   let p17:=fun hu=>k317 a4 hu
   let p18:=fun hu=>k539 hu p9 p16 p17 a5
   let p19:=nn (fun hu=>k37 p3 hu p18)
   let p20:=nn (fun hu=>k537 p19 hu p7 a2 a3 a4 a5)
   let p21:=fun hu=>k107 hu p20
   let p22:=fun hu=>k314 a4 hu
   let p23:=fun hu=>k191 hu p8
   let p24:=fun hu=>k201 hu a3
   let p25:=nn (fun hu=>k22 p23 p24 hu)
   let p26:=fun hu=>k196 p25 hu
   let p27:=nn (fun hu=>k61 hu p22 p26)
   let p28:=fun hu=>k252 hu p27
   let p29:=nn (fun hu=>k467 hu p0 p21 p28)
   let p30:=fun hu=>k293 p20 hu
   let p31:=nn (fun hu=>k530 a1 a0 p30 hu)
   k99 p29 p31
  have k541:c 1 = 2 → c 47 = 2 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k73 hu a2
   let p1:=nn (fun hu=>k516 a1 hu p0)
   let p2:=nn (fun hu=>k540 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k122 a0 hu
   let p6:=nn (fun hu=>k83 p4 hu p5)
   let p7:=fun hu=>k375 p6 hu
   let p8:=nn (fun hu=>k538 hu p7 a1 a2 a3)
   let p9:=fun hu=>k182 hu p8
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k305 hu p1
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k306 p12 hu
   let p14:=fun hu=>k499 hu p13 a4
   let p15:=fun hu=>k317 a3 hu
   let p16:=fun hu=>k539 hu p9 p14 p15 a4
   let p17:=nn (fun hu=>k37 hu p3 p16)
   let p18:=fun hu=>k220 hu p17
   let p19:=nn (fun hu=>k514 p1 hu p18 a4)
   let p20:=fun hu=>k129 p19 hu
   let p21:=fun hu=>k174 p2 hu
   let p22:=nn (fun hu=>k30 p18 p14 hu)
   let p23:=fun hu=>k225 p22 hu
   k42 p20 p21 p23
  have k542:c 21 = 0 → c 1 ≠ 2 → c 46 = 2 → c 41 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k514 a2 hu p1 a4)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k394 hu
   let p5:=fun hu=>k305 hu a2
   let p6:=nn (fun hu=>k53 hu p4 p5)
   let p7:=fun hu=>k306 p6 hu
   let p8:=fun hu=>k499 hu p7 a4
   let p9:=nn (fun hu=>k30 p1 p8 hu)
   let p10:=fun hu=>k225 p9 hu
   let p11:=nn (fun hu=>k42 p3 hu p10)
   let p12:=fun hu=>k271 p11 hu
   let p13:=fun hu=>k123 p2 hu
   let p14:=fun hu=>k160 hu a3
   let p15:=nn (fun hu=>k14 p13 p14 hu)
   let p16:=fun hu=>k158 p15 hu
   let p17:=nn (fun hu=>k55 hu p12 p16)
   let p18:=fun hu=>k118 hu p17
   let p19:=nn (fun hu=>k5 p18 hu a1)
   let p20:=fun hu=>k121 p19 hu
   let p21:=fun hu=>k310 p17 hu
   let p22:=fun hu=>k264 a0 hu
   let p23:=fun hu=>k536 hu
   let p24:=nn (fun hu=>k98 p22 hu p23)
   let p25:=fun hu=>k384 hu p24
   let p26:=nn (fun hu=>k91 p21 p25 hu)
   let p27:=fun hu=>k376 hu p26
   k83 p0 p20 p27
  have k543:c 21 = 2 → c 47 = 2 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k73 hu a2
   let p2:=nn (fun hu=>k516 a1 hu p1)
   let p3:=fun hu=>k305 hu p2
   let p4:=nn (fun hu=>k53 hu p0 p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k499 hu p5 a4
   let p7:=fun hu=>k317 a3 hu
   let p8:=nn (fun hu=>k539 a0 hu p6 p7 a4)
   let p9:=fun hu=>k182 p8 hu
   let p10:=nn (fun hu=>k538 p9 hu a1 a2 a3)
   let p11:=fun hu=>k311 hu p10
   let p12:=fun hu=>k384 p10 hu
   let p13:=fun hu=>k266 a0 hu
   let p14:=nn (fun hu=>k98 hu p12 p13)
   let p15:=fun hu=>k162 hu p14
   let p16:=fun hu=>k160 hu a2
   let p17:=nn (fun hu=>k14 p15 p16 hu)
   let p18:=fun hu=>k158 p17 hu
   let p19:=nn (fun hu=>k55 hu p11 p18)
   let p20:=fun hu=>k118 hu p19
   let p21:=fun hu=>k541 hu a1 a2 a3 a4
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k116 p22 hu
   let p24:=fun hu=>k172 hu a0
   let p25:=nn (fun hu=>k19 hu p23 p24)
   let p26:=fun hu=>k176 p25 hu
   let p27:=fun hu=>k109 hu a3
   let p28:=fun hu=>k416 hu p21
   let p29:=fun hu=>k260 a0 hu
   let p30:=fun hu=>k408 hu p27 p28 p29
   let p31:=fun hu=>k113 p22 hu
   let p32:=nn (fun hu=>k12 p28 p31 hu)
   let p33:=fun hu=>k152 p32 hu
   k50 p26 p30 p33
  have k544:c 55 = 1 → c 50 ≠ 1 → c 25 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k243 hu a0
   let p2:=nn (fun hu=>k33 p0 p1 hu)
   let p3:=fun hu=>k242 p2 hu
   let p4:=nn (fun hu=>k76 a3 hu p3)
   let p5:=fun hu=>k286 hu p4
   let p6:=nn (fun hu=>k45 hu p5 a2)
   let p7:=fun hu=>k436 hu p3
   let p8:=fun hu=>k381 hu a0
   let p9:=nn (fun hu=>k84 p7 p8 hu)
   let p10:=fun hu=>k379 p9 hu
   let p11:=nn (fun hu=>k85 hu a1 p10)
   k288 p6 p11
  have k545:c 47 = 2 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k73 hu a1
   let p1:=nn (fun hu=>k516 a0 hu p0)
   let p2:=fun hu=>k390 hu
   let p3:=fun hu=>k541 hu a0 a1 a2 a3
   let p4:=fun hu=>k542 hu p3 p1 a1 a3
   let p5:=fun hu=>k543 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k37 p4 hu p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=fun hu=>k536 hu
   let p9:=nn (fun hu=>k98 hu p7 p8)
   let p10:=fun hu=>k383 hu p9
   let p11:=fun hu=>k389 hu
   let p12:=fun hu=>k298 hu a2
   let p13:=fun hu=>k317 a2 hu
   let p14:=fun hu=>k314 a2 hu
   let p15:=fun hu=>k448 p6 p3 p14 hu
   let p16:=nn (fun hu=>k96 hu p13 p15)
   let p17:=fun hu=>k188 hu p16
   let p18:=fun hu=>k511 hu p17 a3
   let p19:=nn (fun hu=>k51 hu p12 p18)
   let p20:=fun hu=>k300 p19 hu
   let p21:=nn (fun hu=>k513 hu p20 p17 a3)
   let p22:=fun hu=>k369 hu p21
   let p23:=nn (fun hu=>k77 p11 hu p22)
   let p24:=fun hu=>k366 p23 hu
   let p25:=fun hu=>k279 hu p9
   let p26:=fun hu=>k277 hu a1
   let p27:=nn (fun hu=>k44 p25 p26 hu)
   let p28:=fun hu=>k275 p27 hu
   let p29:=fun hu=>k363 hu p9
   let p30:=fun hu=>k544 hu p24 p28 p29
   let p31:=nn (fun hu=>k91 p10 p30 hu)
   let p32:=fun hu=>k376 hu p31
   let p33:=nn (fun hu=>k83 p2 hu p32)
   let p34:=fun hu=>k121 hu p33
   let p35:=nn (fun hu=>k5 hu p34 p3)
   let p36:=fun hu=>k118 p35 hu
   let p37:=fun hu=>k162 hu p9
   let p38:=fun hu=>k160 hu a1
   let p39:=nn (fun hu=>k14 p37 p38 hu)
   let p40:=fun hu=>k158 p39 hu
   let p41:=nn (fun hu=>k55 p36 hu p40)
   let p42:=fun hu=>k171 hu p6
   let p43:=nn (fun hu=>k475 p41 p3 hu p42)
   let p44:=fun hu=>k129 hu p43
   let p45:=fun hu=>k223 hu p43
   k514 p1 p44 p45 a3
  have k546:c 60 = 0 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k264 hu a0
   let p1:=fun hu=>k352 a1 hu
   let p2:=fun hu=>k355 a1 hu
   let p3:=fun hu=>k545 hu a1 a2 a3
   let p4:=nn (fun hu=>k81 hu p2 p3)
   let p5:=fun hu=>k372 p4 hu
   let p6:=fun hu=>k400 hu
   let p7:=nn (fun hu=>k95 p5 p6 hu)
   let p8:=fun hu=>k371 hu p7
   let p9:=nn (fun hu=>k79 hu p1 p8)
   let p10:=fun hu=>k132 hu p9
   let p11:=fun hu=>k162 hu a0
   let p12:=fun hu=>k160 hu a1
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k125 hu p13
   let p15:=nn (fun hu=>k7 p10 hu p14)
   let p16:=fun hu=>k127 p15 hu
   let p17:=fun hu=>k304 hu p9
   let p18:=fun hu=>k394 hu
   let p19:=nn (fun hu=>k53 p17 p18 hu)
   let p20:=fun hu=>k169 hu p19
   let p21:=nn (fun hu=>k17 hu p16 p20)
   let p22:=fun hu=>k165 p21 hu
   let p23:=fun hu=>k201 hu a1
   let p24:=fun hu=>k217 hu p4
   let p25:=fun hu=>k279 hu a0
   let p26:=fun hu=>k277 hu a1
   let p27:=nn (fun hu=>k44 p25 p26 hu)
   let p28:=fun hu=>k210 hu p27
   let p29:=nn (fun hu=>k27 p24 hu p28)
   let p30:=fun hu=>k215 p29 hu
   let p31:=fun hu=>k325 hu p4
   let p32:=fun hu=>k396 hu
   let p33:=nn (fun hu=>k59 p31 p32 hu)
   let p34:=fun hu=>k323 p33 hu
   let p35:=nn (fun hu=>k68 hu p30 p34)
   let p36:=fun hu=>k329 hu p35
   let p37:=fun hu=>k314 a2 hu
   let p38:=nn (fun hu=>k61 p36 p37 hu)
   let p39:=fun hu=>k196 hu p38
   let p40:=nn (fun hu=>k22 hu p23 p39)
   let p41:=fun hu=>k191 p40 hu
   let p42:=fun hu=>k298 hu a2
   let p43:=nn (fun hu=>k51 p41 p42 hu)
   let p44:=nn (fun hu=>k511 p43 hu a3)
   let p45:=fun hu=>k185 p44 hu
   let p46:=nn (fun hu=>k93 p45 hu a3)
   let p47:=fun hu=>k228 hu p46
   let p48:=nn (fun hu=>k30 p22 p47 hu)
   let p49:=fun hu=>k222 p48 hu
   let p50:=nn (fun hu=>k37 p0 hu p49)
   let p51:=fun hu=>k188 p44 hu
   let p52:=fun hu=>k317 a2 hu
   let p53:=nn (fun hu=>k96 p51 p52 hu)
   let p54:=nn (fun hu=>k448 p50 hu p37 p53)
   let p55:=fun hu=>k130 p15 hu
   let p56:=fun hu=>k225 p48 hu
   let p57:=nn (fun hu=>k42 hu p55 p56)
   let p58:=fun hu=>k173 hu p57
   let p59:=fun hu=>k171 hu p50
   let p60:=nn (fun hu=>k19 p58 p59 hu)
   k117 p54 p60
  have k547:c 9 = 0 → c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k93 p0 hu a3)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k338 hu p1
   let p4:=fun hu=>k188 a0 hu
   let p5:=fun hu=>k317 a2 hu
   let p6:=nn (fun hu=>k96 p4 p5 hu)
   let p7:=fun hu=>k342 hu p6
   let p8:=nn (fun hu=>k65 hu p3 p7)
   let p9:=fun hu=>k261 hu p8
   let p10:=fun hu=>k546 hu a1 a2 a3
   let p11:=fun hu=>k536 hu
   let p12:=nn (fun hu=>k98 p10 hu p11)
   let p13:=fun hu=>k265 hu p12
   let p14:=nn (fun hu=>k37 p9 p13 hu)
   let p15:=fun hu=>k222 hu p14
   let p16:=nn (fun hu=>k30 hu p2 p15)
   let p17:=fun hu=>k223 p16 hu
   let p18:=fun hu=>k352 a1 hu
   let p19:=fun hu=>k355 a1 hu
   let p20:=fun hu=>k545 hu a1 a2 a3
   let p21:=nn (fun hu=>k81 hu p19 p20)
   let p22:=fun hu=>k372 p21 hu
   let p23:=fun hu=>k400 hu
   let p24:=nn (fun hu=>k95 p22 p23 hu)
   let p25:=fun hu=>k371 hu p24
   let p26:=nn (fun hu=>k79 hu p18 p25)
   let p27:=fun hu=>k132 hu p26
   let p28:=fun hu=>k165 hu p16
   let p29:=fun hu=>k304 hu p26
   let p30:=fun hu=>k394 hu
   let p31:=nn (fun hu=>k53 p29 p30 hu)
   let p32:=fun hu=>k169 hu p31
   let p33:=nn (fun hu=>k17 p28 hu p32)
   let p34:=fun hu=>k127 hu p33
   let p35:=nn (fun hu=>k7 p27 p34 hu)
   let p36:=fun hu=>k131 p35 hu
   let p37:=nn (fun hu=>k42 p17 hu p36)
   let p38:=fun hu=>k174 hu p37
   let p39:=fun hu=>k172 hu p14
   let p40:=nn (fun hu=>k19 hu p38 p39)
   let p41:=fun hu=>k176 p40 hu
   let p42:=fun hu=>k109 hu a2
   let p43:=fun hu=>k160 hu a1
   let p44:=fun hu=>k125 p35 hu
   let p45:=nn (fun hu=>k14 hu p43 p44)
   let p46:=fun hu=>k156 p45 hu
   let p47:=fun hu=>k415 hu p34 p17 p44
   let p48:=nn (fun hu=>k55 p46 p47 hu)
   let p49:=fun hu=>k120 hu p48
   let p50:=fun hu=>k416 hu p49
   let p51:=fun hu=>k296 hu p6
   let p52:=fun hu=>k408 hu p42 p50 p51
   let p53:=nn (fun hu=>k440 p49 hu p41 p38)
   let p54:=fun hu=>k152 p53 hu
   k50 p41 p52 p54
  have k548:c 41 = 1 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k298 hu a1
   let p1:=fun hu=>k547 hu a0 a1 a2
   let p2:=fun hu=>k511 hu p1 a2
   let p3:=nn (fun hu=>k51 hu p0 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k201 hu a0
   let p6:=nn (fun hu=>k22 p4 p5 hu)
   let p7:=fun hu=>k199 p6 hu
   let p8:=fun hu=>k314 a1 hu
   let p9:=fun hu=>k196 p6 hu
   let p10:=nn (fun hu=>k61 hu p8 p9)
   let p11:=fun hu=>k329 p10 hu
   let p12:=fun hu=>k73 hu a0
   let p13:=fun hu=>k140 hu p6
   let p14:=fun hu=>k389 hu
   let p15:=fun hu=>k300 p3 hu
   let p16:=nn (fun hu=>k513 hu p15 p1 a2)
   let p17:=fun hu=>k369 hu p16
   let p18:=nn (fun hu=>k77 p14 hu p17)
   let p19:=fun hu=>k366 p18 hu
   let p20:=fun hu=>k545 hu a0 a1 a2
   let p21:=fun hu=>k355 a0 hu
   let p22:=nn (fun hu=>k81 hu p21 p20)
   let p23:=fun hu=>k217 hu p22
   let p24:=fun hu=>k325 hu p22
   let p25:=fun hu=>k396 hu
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   let p27:=fun hu=>k323 p26 hu
   let p28:=nn (fun hu=>k68 p11 hu p27)
   let p29:=fun hu=>k215 hu p28
   let p30:=nn (fun hu=>k27 p23 p29 hu)
   let p31:=fun hu=>k210 p30 hu
   let p32:=fun hu=>k426 hu p7 p11 p12 p4 p13 p19 p20 p31
   let p33:=fun hu=>k277 hu a0
   k44 p32 p33 p31
  have k549:c 24 = 0 → c 24 ≠ 2 → c 50 ≠ 1 → c 4 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k72 p0 a5 hu)
   let p2:=fun hu=>k202 hu p1
   let p3:=nn (fun hu=>k22 a4 hu p2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k139 hu p3
   let p6:=nn (fun hu=>k10 hu p5 a3)
   let p7:=fun hu=>k141 p6 hu
   let p8:=fun hu=>k273 a0 hu
   let p9:=fun hu=>k144 p6 hu
   let p10:=nn (fun hu=>k85 p9 a2 hu)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k45 p8 hu p11)
   let p13:=fun hu=>k283 p12 hu
   let p14:=nn (fun hu=>k58 p7 p13 hu)
   let p15:=fun hu=>k321 p14 hu
   let p16:=nn (fun hu=>k67 hu p4 p15)
   let p17:=fun hu=>k356 p1 hu
   let p18:=nn (fun hu=>k426 a0 p15 hu p0 a4 a3 a2 p17 a1)
   k343 p16 p18
  have k550:c 13 = 1 → c 23 ≠ 0 → c 2 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k42 a1 p0 hu)
   let p2:=fun hu=>k131 hu p1
   let p3:=nn (fun hu=>k7 hu a2 p2)
   let p4:=fun hu=>k126 p3 hu
   let p5:=fun hu=>k166 hu a0
   let p6:=nn (fun hu=>k499 a0 hu a3)
   let p7:=fun hu=>k306 hu p6
   let p8:=fun hu=>k394 hu
   let p9:=nn (fun hu=>k53 p7 p8 hu)
   let p10:=fun hu=>k169 hu p9
   k17 p4 p5 p10
  have k551:c 59 ≠ 2 → c 26 ≠ 1 → c 8 ≠ 1 → c 1 = 2 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k527 a4 a1 hu a0)
   let p1:=fun hu=>k105 p0 hu
   let p2:=nn (fun hu=>k48 p1 a1 hu)
   let p3:=fun hu=>k99 p0 hu
   let p4:=nn (fun hu=>k530 a3 a2 hu p3)
   k293 p2 p4
  have k552:c 6 = 1 → c 55 = 2 → c 21 ≠ 0 → c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=fun hu=>k312 hu a1
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k124 hu a0
   let p5:=fun hu=>k550 hu p3 p4 a5
   let p6:=fun hu=>k317 a4 hu
   let p7:=fun hu=>k539 hu a3 p5 p6 a5
   let p8:=nn (fun hu=>k37 a2 hu p7)
   let p9:=fun hu=>k262 p8 hu
   let p10:=fun hu=>k259 p8 hu
   let p11:=fun hu=>k171 hu p8
   let p12:=fun hu=>k118 hu p2
   let p13:=fun hu=>k390 hu
   let p14:=fun hu=>k376 hu a1
   let p15:=nn (fun hu=>k83 p13 hu p14)
   let p16:=fun hu=>k121 hu p15
   let p17:=nn (fun hu=>k5 p12 p16 hu)
   let p18:=nn (fun hu=>k551 hu p10 p11 p17 a4)
   let p19:=fun hu=>k342 hu p18
   let p20:=nn (fun hu=>k65 hu p9 p19)
   let p21:=fun hu=>k337 p20 hu
   let p22:=fun hu=>k190 hu p18
   let p23:=nn (fun hu=>k21 a3 hu p22)
   let p24:=fun hu=>k186 p23 hu
   k93 p21 p24 a5
  have k553:c 21 = 1 → c 1 = 2 → c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=fun hu=>k259 a0 hu
   let p2:=fun hu=>k171 hu a0
   let p3:=nn (fun hu=>k551 hu p1 p2 a1 a3)
   let p4:=fun hu=>k342 hu p3
   let p5:=nn (fun hu=>k65 hu p0 p4)
   let p6:=fun hu=>k337 p5 hu
   let p7:=fun hu=>k190 hu p3
   let p8:=nn (fun hu=>k21 a2 hu p7)
   let p9:=fun hu=>k186 p8 hu
   k93 p6 p9 a4
  have k554:c 13 = 1 → c 46 ≠ 0 → c 2 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k499 a0 hu a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k394 hu
   let p4:=nn (fun hu=>k53 p2 p3 hu)
   let p5:=fun hu=>k169 hu p4
   let p6:=nn (fun hu=>k17 hu p0 p5)
   let p7:=fun hu=>k126 hu p6
   let p8:=fun hu=>k305 p4 hu
   let p9:=nn (fun hu=>k79 a1 hu p8)
   let p10:=fun hu=>k133 hu p9
   k7 p7 p10 a2
  have k555:c 55 = 2 → c 60 = 0 → c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k376 hu a0
   let p2:=nn (fun hu=>k83 p0 hu p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k264 hu a1
   let p5:=fun hu=>k548 hu a3 a4
   let p6:=fun hu=>k162 hu a1
   let p7:=fun hu=>k552 hu a0 p4 a2 a3 a4
   let p8:=nn (fun hu=>k14 p6 p7 hu)
   let p9:=fun hu=>k161 p8 hu
   let p10:=nn (fun hu=>k72 hu p5 p9)
   let p11:=fun hu=>k351 p10 hu
   let p12:=fun hu=>k125 hu p8
   let p13:=fun hu=>k554 hu p11 p12 a4
   let p14:=fun hu=>k317 a3 hu
   let p15:=fun hu=>k539 hu a2 p13 p14 a4
   let p16:=nn (fun hu=>k37 p4 hu p15)
   let p17:=fun hu=>k553 p16 hu a2 a3 a4
   let p18:=nn (fun hu=>k5 hu p3 p17)
   let p19:=fun hu=>k118 p18 hu
   let p20:=fun hu=>k312 hu a0
   let p21:=nn (fun hu=>k55 p19 hu p20)
   let p22:=fun hu=>k171 hu p16
   let p23:=nn (fun hu=>k475 p21 p17 hu p22)
   let p24:=fun hu=>k129 hu p23
   let p25:=nn (fun hu=>k7 p24 hu p12)
   let p26:=fun hu=>k223 hu p23
   let p27:=fun hu=>k514 hu p24 p26 a4
   let p28:=nn (fun hu=>k79 p11 hu p27)
   k133 p25 p28
  have k556:c 24 = 1 → c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 a2 hu
   let p1:=fun hu=>k298 hu a2
   let p2:=fun hu=>k511 hu a1 a3
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k300 p3 hu
   let p7:=nn (fun hu=>k513 hu p6 a1 a3)
   let p8:=fun hu=>k369 hu p7
   let p9:=nn (fun hu=>k77 p5 hu p8)
   let p10:=fun hu=>k366 p9 hu
   let p11:=fun hu=>k280 a0 hu
   let p12:=fun hu=>k536 hu
   let p13:=nn (fun hu=>k98 hu p11 p12)
   let p14:=fun hu=>k383 hu p13
   let p15:=fun hu=>k555 hu p13 a1 a2 a3
   let p16:=nn (fun hu=>k91 p14 hu p15)
   let p17:=fun hu=>k363 hu p13
   let p18:=nn (fun hu=>k544 p16 p10 hu p17)
   let p19:=fun hu=>k290 p18 hu
   let p20:=nn (fun hu=>k85 hu p10 p19)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k149 hu p7
   let p23:=nn (fun hu=>k10 p21 hu p22)
   let p24:=fun hu=>k139 p23 hu
   let p25:=nn (fun hu=>k22 p4 p24 hu)
   let p26:=fun hu=>k196 p25 hu
   let p27:=nn (fun hu=>k61 hu p0 p26)
   let p28:=fun hu=>k329 p27 hu
   let p29:=fun hu=>k142 p23 hu
   let p30:=fun hu=>k388 hu
   let p31:=fun hu=>k243 hu p16
   let p32:=nn (fun hu=>k33 p30 p31 hu)
   let p33:=fun hu=>k242 p32 hu
   let p34:=nn (fun hu=>k529 a0 hu p10 p22 p4 p33)
   let p35:=fun hu=>k213 p34 hu
   let p36:=nn (fun hu=>k58 hu p29 p35)
   let p37:=fun hu=>k319 p36 hu
   let p38:=fun hu=>k199 p25 hu
   let p39:=nn (fun hu=>k67 p37 hu p38)
   let p40:=fun hu=>k344 p39 hu
   let p41:=fun hu=>k216 p34 hu
   k68 p28 p40 p41
  have k557:c 60 = 0 → c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k383 hu a0
   let p2:=fun hu=>k555 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k91 p1 hu p2)
   let p4:=fun hu=>k279 hu a0
   let p5:=fun hu=>k556 hu a1 a2 a3
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k275 p6 hu
   let p8:=fun hu=>k363 hu a0
   let p9:=nn (fun hu=>k544 p3 hu p7 p8)
   let p10:=fun hu=>k366 hu p9
   let p11:=fun hu=>k298 hu a2
   let p12:=fun hu=>k511 hu a1 a3
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k300 p13 hu
   let p15:=nn (fun hu=>k513 hu p14 a1 a3)
   let p16:=fun hu=>k369 hu p15
   k77 p0 p10 p16
  have k558:c 2 = 1 → c 13 ≠ 0 → c 46 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k8 hu a0
   let p2:=fun hu=>k514 hu p1 a1 a3
   k79 a2 p0 p2
  have k559:c 41 = 0 → c 55 = 2 → c 21 ≠ 1 → c 6 ≠ 1 → c 9 ≠ 0 → c 59 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=nn (fun hu=>k14 p1 a3 hu)
   let p3:=fun hu=>k125 hu p2
   let p4:=fun hu=>k554 hu p0 p3 a6
   let p5:=fun hu=>k539 hu a4 p4 a5 a6
   let p6:=nn (fun hu=>k37 hu a2 p5)
   let p7:=fun hu=>k220 hu p6
   let p8:=fun hu=>k558 hu p7 p0 a6
   let p9:=nn (fun hu=>k7 hu p8 p3)
   let p10:=fun hu=>k129 p9 hu
   let p11:=nn (fun hu=>k30 p7 p4 hu)
   let p12:=fun hu=>k225 p11 hu
   let p13:=nn (fun hu=>k42 p10 hu p12)
   let p14:=fun hu=>k271 p13 hu
   let p15:=fun hu=>k312 hu a1
   let p16:=nn (fun hu=>k55 hu p14 p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=fun hu=>k390 hu
   let p19:=fun hu=>k376 hu a1
   let p20:=nn (fun hu=>k83 p18 hu p19)
   let p21:=fun hu=>k121 hu p20
   let p22:=fun hu=>k170 hu p6
   let p23:=fun hu=>k174 hu p13
   let p24:=nn (fun hu=>k19 p22 p23 hu)
   let p25:=fun hu=>k117 hu p24
   k5 p17 p21 p25
  have k560:c 24 ≠ 2 → c 24 ≠ 1 → c 50 ≠ 1 → c 4 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k44 hu a1 a0)
   k549 p0 a0 a2 a3 a4 a5
  have k561:c 9 ≠ 0 → c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k557 hu a0 a1 a2
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k98 p0 hu p1)
   let p3:=fun hu=>k265 hu p2
   let p4:=fun hu=>k548 hu a1 a2
   let p5:=fun hu=>k556 hu a0 a1 a2
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k298 hu a1
   let p8:=fun hu=>k511 hu a0 a2
   let p9:=nn (fun hu=>k51 hu p7 p8)
   let p10:=fun hu=>k300 p9 hu
   let p11:=nn (fun hu=>k513 hu p10 a0 a2)
   let p12:=fun hu=>k369 hu p11
   let p13:=nn (fun hu=>k77 p6 hu p12)
   let p14:=fun hu=>k366 p13 hu
   let p15:=fun hu=>k149 hu p11
   let p16:=fun hu=>k191 hu p9
   let p17:=nn (fun hu=>k560 hu p5 p14 p15 p16 p4)
   let p18:=fun hu=>k278 p17 hu
   let p19:=nn (fun hu=>k72 hu p4 p18)
   let p20:=fun hu=>k351 p19 hu
   let p21:=fun hu=>k159 hu p19
   let p22:=fun hu=>k163 hu p2
   let p23:=nn (fun hu=>k14 p21 p22 hu)
   let p24:=fun hu=>k125 hu p23
   let p25:=fun hu=>k554 hu p20 p24 a2
   let p26:=fun hu=>k317 a1 hu
   let p27:=fun hu=>k539 hu a0 p25 p26 a2
   let p28:=nn (fun hu=>k37 hu p3 p27)
   let p29:=fun hu=>k220 hu p28
   let p30:=fun hu=>k558 hu p29 p20 a2
   let p31:=nn (fun hu=>k7 hu p30 p24)
   let p32:=fun hu=>k129 p31 hu
   let p33:=fun hu=>k384 hu p2
   let p34:=fun hu=>k559 p19 hu p3 p22 a0 p26 a2
   let p35:=nn (fun hu=>k91 hu p33 p34)
   let p36:=fun hu=>k310 hu p35
   let p37:=fun hu=>k158 p23 hu
   let p38:=nn (fun hu=>k55 p36 hu p37)
   let p39:=fun hu=>k271 hu p38
   let p40:=nn (fun hu=>k30 p29 p25 hu)
   let p41:=fun hu=>k225 p40 hu
   k42 p32 p39 p41
  have k562:c 4 = 0 → c 50 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k147 a0 hu
   let p2:=nn (fun hu=>k87 p1 hu a2)
   let p3:=fun hu=>k368 hu p2
   let p4:=fun hu=>k144 a0 hu
   let p5:=nn (fun hu=>k85 p4 a1 hu)
   let p6:=fun hu=>k367 hu p5
   k77 p0 p3 p6
  have k563:c 33 = 0 → c 12 ≠ 2 → c 38 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k319 a0 hu
   let p4:=nn (fun hu=>k67 p3 a2 hu)
   let p5:=fun hu=>k345 p4 hu
   let p6:=nn (fun hu=>k68 hu p2 p5)
   let p7:=fun hu=>k322 hu p6
   let p8:=fun hu=>k396 hu
   let p9:=fun hu=>k218 p1 hu
   let p10:=nn (fun hu=>k81 a3 p9 hu)
   let p11:=fun hu=>k326 hu p10
   k59 p7 p8 p11
  have k564:c 39 = 0 → c 33 ≠ 0 → c 12 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k343 hu a0
   let p4:=nn (fun hu=>k67 p3 a3 hu)
   let p5:=fun hu=>k321 hu p4
   k58 a1 p2 p5
  have k565:c 50 ≠ 1 → c 50 ≠ 0 → c 4 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k562 hu a0 a3
   let p1:=nn (fun hu=>k85 a1 a0 hu)
   let p2:=fun hu=>k146 hu p1
   k10 p0 a2 p2
  have k566:c 1 = 1 → c 8 ≠ 2 → c 27 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k19 hu p0 a1)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k113 a0 hu
   let p4:=nn (fun hu=>k12 a3 p3 hu)
   let p5:=fun hu=>k152 p4 hu
   k50 p2 a2 p5
  have k567:c 55 = 1 → c 21 ≠ 0 → c 13 ≠ 1 → c 59 = 2 → c 36 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k375 hu a0
   let p2:=nn (fun hu=>k83 p0 p1 hu)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k448 hu p3 a4 a3
   let p5:=nn (fun hu=>k37 a1 p4 hu)
   let p6:=fun hu=>k222 hu p5
   let p7:=nn (fun hu=>k30 hu a2 p6)
   let p8:=fun hu=>k223 p7 hu
   let p9:=fun hu=>k172 hu p5
   let p10:=fun hu=>k416 hu p3
   let p11:=fun hu=>k296 hu a3
   let p12:=fun hu=>k408 hu a5 p10 p11
   let p13:=fun hu=>k566 hu p9 p12 p10
   let p14:=nn (fun hu=>k5 hu p13 p3)
   let p15:=fun hu=>k115 p14 hu
   let p16:=nn (fun hu=>k19 p15 hu p9)
   let p17:=fun hu=>k174 p16 hu
   let p18:=fun hu=>k118 p14 hu
   let p19:=fun hu=>k311 hu a0
   let p20:=nn (fun hu=>k55 p18 p19 hu)
   let p21:=fun hu=>k272 hu p20
   k42 p8 p17 p21
  have k568:c 50 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k378 hu a0
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k350 hu p1
   let p3:=fun hu=>k397 hu
   let p4:=fun hu=>k389 hu
   let p5:=fun hu=>k366 hu a0
   let p6:=nn (fun hu=>k77 p4 p5 hu)
   let p7:=fun hu=>k349 hu p6
   k71 p2 p3 p7
  have k569:c 50 ≠ 1 → c 33 ≠ 0 → c 25 ≠ 2 → c 4 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k565 a0 hu a3 a4)
   let p1:=fun hu=>k288 hu p0
   let p2:=nn (fun hu=>k45 p1 hu a2)
   let p3:=fun hu=>k562 hu a0 a4
   let p4:=nn (fun hu=>k10 p3 a3 hu)
   let p5:=fun hu=>k143 p4 hu
   let p6:=nn (fun hu=>k58 a1 hu p5)
   k283 p2 p6
  have k570:c 24 = 2 → c 38 ≠ 1 → c 4 ≠ 1 → c 47 ≠ 0 → c 55 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k563 hu p0 a1 a3
   let p2:=fun hu=>k275 a0 hu
   let p3:=nn (fun hu=>k569 hu p1 p2 a2 a5)
   let p4:=nn (fun hu=>k568 p3 hu)
   let p5:=fun hu=>k382 p4 hu
   let p6:=nn (fun hu=>k91 hu a4 p5)
   let p7:=fun hu=>k383 p6 hu
   let p8:=fun hu=>k289 hu p3
   let p9:=nn (fun hu=>k45 hu p8 p2)
   let p10:=fun hu=>k285 p9 hu
   let p11:=fun hu=>k362 hu p4
   let p12:=nn (fun hu=>k76 p10 hu p11)
   let p13:=fun hu=>k364 p12 hu
   let p14:=fun hu=>k281 a0 hu
   k98 p7 p13 p14
  have k571:c 41 = 0 → c 55 ≠ 1 → c 51 ≠ 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu a0
   let p1:=fun hu=>k200 hu a0
   let p2:=nn (fun hu=>k22 p1 hu a3)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k139 hu p2
   let p5:=fun hu=>k354 a0 hu
   let p6:=fun hu=>k570 hu p3 p4 p5 a1 a2
   let p7:=nn (fun hu=>k44 p0 hu p6)
   let p8:=fun hu=>k280 p7 hu
   let p9:=fun hu=>k536 hu
   let p10:=nn (fun hu=>k98 hu p8 p9)
   let p11:=fun hu=>k383 hu p10
   let p12:=nn (fun hu=>k91 p11 a1 hu)
   let p13:=fun hu=>k382 hu p12
   let p14:=fun hu=>k568 hu p13
   let p15:=nn (fun hu=>k565 p14 hu p4 a2)
   let p16:=fun hu=>k288 hu p15
   let p17:=fun hu=>k274 p7 hu
   let p18:=fun hu=>k363 hu p10
   let p19:=fun hu=>k388 hu
   let p20:=fun hu=>k244 hu p12
   let p21:=nn (fun hu=>k33 p19 hu p20)
   let p22:=fun hu=>k241 p21 hu
   let p23:=nn (fun hu=>k76 p18 p22 hu)
   let p24:=fun hu=>k287 hu p23
   k45 p16 p17 p24
  have k572:c 2 = 1 → c 7 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a2)
   let p2:=fun hu=>k304 hu p1
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k127 a0 hu
   let p5:=nn (fun hu=>k17 a1 p4 hu)
   let p6:=fun hu=>k169 p5 hu
   k53 p2 p3 p6
  have k573:c 60 = 1 → c 46 ≠ 2 → c 6 ≠ 2 → c 21 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k222 hu p1
   let p3:=nn (fun hu=>k30 hu a5 p2)
   let p4:=fun hu=>k223 p3 hu
   let p5:=fun hu=>k163 hu a0
   let p6:=nn (fun hu=>k14 hu p5 a2)
   let p7:=fun hu=>k123 hu p6
   let p8:=fun hu=>k165 hu p3
   let p9:=fun hu=>k572 hu p8 a1
   let p10:=nn (fun hu=>k7 p7 p9 hu)
   let p11:=fun hu=>k131 p10 hu
   let p12:=nn (fun hu=>k42 p4 hu p11)
   let p13:=fun hu=>k174 hu p12
   let p14:=fun hu=>k172 hu p1
   let p15:=nn (fun hu=>k19 hu p13 p14)
   let p16:=fun hu=>k115 hu p15
   let p17:=fun hu=>k156 p6 hu
   let p18:=fun hu=>k415 hu p9 p4 a2
   let p19:=nn (fun hu=>k55 p17 p18 hu)
   let p20:=fun hu=>k120 hu p19
   let p21:=fun hu=>k416 hu p20
   let p22:=fun hu=>k408 hu a6 p21 a4
   let p23:=fun hu=>k566 hu p14 p22 p21
   k5 p16 p23 p20
  have k574:c 50 = 0 → c 49 ≠ 2 → c 25 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k377 hu a0
   let p1:=nn (fun hu=>k84 p0 hu a1)
   let p2:=fun hu=>k361 hu p1
   let p3:=fun hu=>k288 hu a0
   let p4:=nn (fun hu=>k45 p3 a2 hu)
   let p5:=fun hu=>k287 p4 hu
   k76 a3 p2 p5
  have k575:c 50 ≠ 0 → c 50 ≠ 1 → c 12 ≠ 1 → c 25 ≠ 1 → c 51 ≠ 2 → c 10 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k85 a0 a1 hu)
   let p1:=fun hu=>k290 hu p0
   let p2:=nn (fun hu=>k45 hu a3 p1)
   let p3:=fun hu=>k282 p2 hu
   let p4:=nn (fun hu=>k565 a1 a0 hu a4)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k58 p3 p5 hu)
   let p7:=fun hu=>k213 hu p6
   let p8:=nn (fun hu=>k27 hu a2 p7)
   let p9:=fun hu=>k214 p8 hu
   let p10:=fun hu=>k139 p4 hu
   let p11:=nn (fun hu=>k22 hu p10 a5)
   let p12:=fun hu=>k197 p11 hu
   let p13:=fun hu=>k321 p6 hu
   let p14:=nn (fun hu=>k67 p12 hu p13)
   let p15:=fun hu=>k344 p14 hu
   let p16:=fun hu=>k194 p11 hu
   let p17:=nn (fun hu=>k61 p16 a6 hu)
   let p18:=fun hu=>k331 p17 hu
   k68 p9 p15 p18
  have k576:c 32 = 1 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k561 hu a0 a1)
   let p1:=fun hu=>k185 p0 hu
   let p2:=nn (fun hu=>k93 p1 hu a1)
   let p3:=fun hu=>k338 hu p2
   let p4:=fun hu=>k188 p0 hu
   let p5:=fun hu=>k317 a0 hu
   let p6:=nn (fun hu=>k96 p4 p5 hu)
   let p7:=fun hu=>k342 hu p6
   let p8:=nn (fun hu=>k65 hu p3 p7)
   let p9:=fun hu=>k261 hu p8
   let p10:=fun hu=>k228 hu p2
   let p11:=fun hu=>k314 a0 hu
   let p12:=fun hu=>k109 hu a0
   let p13:=fun hu=>k567 hu p9 p10 p6 p11 p12
   let p14:=fun hu=>k182 p0 hu
   let p15:=fun hu=>k298 hu a0
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=fun hu=>k302 p16 hu
   let p18:=fun hu=>k193 hu p16
   let p19:=fun hu=>k571 hu p13 p17 p18
   let p20:=fun hu=>k548 hu a0 a1
   let p21:=nn (fun hu=>k72 p19 p20 hu)
   let p22:=fun hu=>k353 p21 hu
   let p23:=fun hu=>k161 hu p21
   let p24:=fun hu=>k296 hu p6
   let p25:=fun hu=>k573 hu p22 p23 p9 p24 p10 p12
   let p26:=fun hu=>k536 hu
   let p27:=nn (fun hu=>k98 hu p25 p26)
   let p28:=fun hu=>k383 hu p27
   let p29:=nn (fun hu=>k91 p28 p13 hu)
   let p30:=fun hu=>k382 hu p29
   let p31:=fun hu=>k279 hu p27
   let p32:=fun hu=>k278 hu p21
   let p33:=nn (fun hu=>k44 p31 hu p32)
   let p34:=fun hu=>k274 p33 hu
   let p35:=fun hu=>k363 hu p27
   let p36:=fun hu=>k574 hu p30 p34 p35
   let p37:=fun hu=>k568 hu p30
   let p38:=fun hu=>k209 hu p33
   k575 p36 p37 p38 p34 p17 p18 p11
  have k577:c 26 = 1 → c 59 ≠ 2 → c 13 ≠ 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k295 a0 hu
   let p3:=nn (fun hu=>k96 hu p2 a1)
   let p4:=fun hu=>k188 hu p3
   k539 p1 p4 a2 p2 a4
  have k578:c 6 = 1 → c 19 = 2 → c 1 ≠ 1 → c 31 ≠ 2 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k118 hu p1
   let p3:=nn (fun hu=>k5 p2 a2 hu)
   let p4:=fun hu=>k114 p3 hu
   let p5:=nn (fun hu=>k453 a1 p4 hu)
   let p6:=fun hu=>k105 p5 hu
   let p7:=fun hu=>k108 p5 hu
   let p8:=fun hu=>k576 hu a5
   let p9:=nn (fun hu=>k57 p7 p8 hu)
   let p10:=fun hu=>k318 p9 hu
   let p11:=fun hu=>k270 hu p1
   let p12:=fun hu=>k124 hu a0
   let p13:=fun hu=>k550 hu p11 p12 a5
   let p14:=fun hu=>k577 hu p10 p13 a4 a5
   let p15:=nn (fun hu=>k48 p6 p14 hu)
   let p16:=fun hu=>k293 p15 hu
   let p17:=fun hu=>k99 p5 hu
   let p18:=nn (fun hu=>k530 p3 hu p16 p17)
   let p19:=fun hu=>k260 hu p15
   let p20:=nn (fun hu=>k37 a4 hu p19)
   k171 p18 p20
  have k579:c 1 = 2 → c 8 ≠ 1 → c 27 ≠ 2 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k453 a3 p0 hu)
   let p2:=nn (fun hu=>k530 a0 a1 a2 hu)
   k99 p1 p2
  have k580:c 23 = 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k223 hu a0
   let p2:=fun hu=>k558 hu p1 a1 a3
   k7 p0 p2 a2
  have k581:c 8 = 1 → c 26 ≠ 1 → c 19 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k260 p1 hu
   let p3:=nn (fun hu=>k48 hu a1 p2)
   let p4:=fun hu=>k105 hu p3
   let p5:=nn (fun hu=>k453 a2 hu p4)
   let p6:=fun hu=>k291 p3 hu
   let p7:=fun hu=>k177 a0 hu
   let p8:=nn (fun hu=>k50 p6 p7 hu)
   k152 p5 p8
  have k582:c 1 ≠ 2 → c 8 ≠ 1 → c 23 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k475 hu a0 a2 a1
   let p1:=fun hu=>k312 hu a3
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k376 hu a3
   let p6:=nn (fun hu=>k83 p4 hu p5)
   let p7:=fun hu=>k121 hu p6
   k5 p3 p7 a0
  have k583:c 26 ≠ 1 → c 23 ≠ 0 → c 19 = 2 → c 55 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k581 hu a0 a2 a4
   let p1:=nn (fun hu=>k582 hu p0 a1 a3)
   let p2:=fun hu=>k114 p1 hu
   let p3:=nn (fun hu=>k453 a2 p2 hu)
   let p4:=fun hu=>k105 p3 hu
   let p5:=nn (fun hu=>k579 p1 p0 hu a2)
   let p6:=fun hu=>k293 hu p5
   k48 p4 a0 p6
  have k584:c 19 = 2 → c 55 = 2 → c 21 ≠ 0 → c 6 ≠ 0 → c 41 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k376 hu a1
   let p2:=nn (fun hu=>k83 p0 hu p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k312 hu a1
   let p5:=fun hu=>k578 hu a0 p3 p4 a2 a5
   let p6:=nn (fun hu=>k14 a3 p5 hu)
   let p7:=fun hu=>k161 p6 hu
   let p8:=nn (fun hu=>k72 hu a4 p7)
   let p9:=fun hu=>k351 p8 hu
   let p10:=fun hu=>k125 hu p6
   let p11:=fun hu=>k580 hu p9 p10 a5
   let p12:=nn (fun hu=>k583 hu p11 a0 a1 a2)
   let p13:=fun hu=>k106 hu p12
   let p14:=fun hu=>k104 hu a0
   let p15:=nn (fun hu=>k2 hu p13 p14)
   let p16:=fun hu=>k108 p15 hu
   let p17:=fun hu=>k576 hu a5
   let p18:=fun hu=>k554 hu p9 p10 a5
   let p19:=nn (fun hu=>k577 p12 hu p18 a2 a5)
   let p20:=fun hu=>k318 hu p19
   k57 p16 p17 p20
  have k585:c 36 ≠ 2 → c 36 ≠ 0 → c 19 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k455 a1 a2 hu a0)
   let p1:=fun hu=>k206 hu p0
   let p2:=fun hu=>k387 hu
   let p3:=nn (fun hu=>k61 a1 hu a0)
   let p4:=fun hu=>k330 p3 hu
   let p5:=nn (fun hu=>k68 a3 p4 hu)
   let p6:=fun hu=>k204 hu p5
   k26 p1 p2 p6
  have k586:c 36 = 2 → c 12 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k64 hu a0
   k575 a2 a5 a1 a3 a4 p0 p1
  have k587:c 13 = 1 → c 23 ≠ 0 → c 46 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k550 a0 a1 hu a3)
   let p1:=fun hu=>k31 hu a0
   k558 p0 p1 a2 a3
  have k588:c 23 ≠ 0 → c 26 ≠ 0 → c 5 ≠ 0 → c 46 ≠ 0 → c 59 ≠ 2 → c 55 = 2 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k587 hu a0 a3 a7
   let p1:=fun hu=>k577 hu a4 p0 a6 a7
   let p2:=nn (fun hu=>k48 a1 p1 hu)
   let p3:=fun hu=>k260 hu p2
   let p4:=nn (fun hu=>k37 a6 hu p3)
   let p5:=fun hu=>k171 hu p4
   let p6:=fun hu=>k293 p2 hu
   let p7:=fun hu=>k530 hu p5 p6 a2
   k582 p7 p5 a0 a5
  have k589:c 24 = 1 → c 55 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k209 hu a0
   let p5:=fun hu=>k586 hu p4 a2 a3 a4 a5
   let p6:=fun hu=>k383 hu p2
   let p7:=nn (fun hu=>k91 p6 a1 hu)
   let p8:=fun hu=>k264 hu p2
   let p9:=fun hu=>k277 a0 hu
   let p10:=fun hu=>k584 hu p7 p8 p3 p9 a6
   let p11:=nn (fun hu=>k85 a2 a5 hu)
   let p12:=fun hu=>k290 hu p11
   let p13:=nn (fun hu=>k45 hu a3 p12)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k565 a5 a2 hu a4)
   let p16:=fun hu=>k142 p15 hu
   let p17:=nn (fun hu=>k58 p14 p16 hu)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k27 hu p4 p18)
   let p20:=fun hu=>k214 p19 hu
   let p21:=nn (fun hu=>k585 p5 hu p10 p20)
   let p22:=fun hu=>k252 hu p21
   let p23:=nn (fun hu=>k35 p22 hu p10)
   let p24:=fun hu=>k103 hu p23
   let p25:=fun hu=>k313 hu p21
   let p26:=fun hu=>k576 hu a6
   let p27:=nn (fun hu=>k57 p25 p26 hu)
   let p28:=fun hu=>k110 hu p27
   let p29:=nn (fun hu=>k2 hu p24 p28)
   let p30:=fun hu=>k105 p29 hu
   let p31:=fun hu=>k99 p29 hu
   let p32:=fun hu=>k62 p21 hu
   let p33:=nn (fun hu=>k575 a2 a5 p4 a3 a4 hu p32)
   let p34:=fun hu=>k202 p33 hu
   let p35:=nn (fun hu=>k72 hu p9 p34)
   let p36:=fun hu=>k351 p35 hu
   let p37:=fun hu=>k318 p27 hu
   let p38:=nn (fun hu=>k588 hu p30 p31 p36 p37 p7 p8 a6)
   let p39:=fun hu=>k270 p38 hu
   let p40:=fun hu=>k312 hu p7
   let p41:=nn (fun hu=>k55 p39 hu p40)
   let p42:=fun hu=>k157 hu p41
   let p43:=nn (fun hu=>k580 p38 p36 hu a6)
   let p44:=fun hu=>k125 p43 hu
   k14 p3 p42 p44
  have k590:c 6 = 1 → c 31 ≠ 0 → c 55 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k383 hu p2
   let p4:=fun hu=>k157 a0 hu
   let p5:=nn (fun hu=>k55 a1 p4 hu)
   let p6:=fun hu=>k312 p5 hu
   k91 p3 a2 p6
  have k591:c 39 = 0 → c 19 ≠ 0 → c 36 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k61 p0 hu a2)
   let p2:=fun hu=>k333 p1 hu
   let p3:=fun hu=>k203 hu a0
   let p4:=fun hu=>k387 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k207 p5 hu
   let p7:=nn (fun hu=>k89 hu p2 p6)
   let p8:=fun hu=>k256 hu p7
   let p9:=fun hu=>k392 hu
   let p10:=fun hu=>k253 hu p1
   let p11:=nn (fun hu=>k35 a1 p10 hu)
   let p12:=fun hu=>k249 p11 hu
   k36 p8 p9 p12
  have k592:c 41 ≠ 0 → c 47 ≠ 0 → c 46 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k72 a0 hu a3)
   let p1:=fun hu=>k355 p0 hu
   let p2:=fun hu=>k516 hu a2 a0
   k81 a1 p1 p2
  have k593:c 41 = 0 → c 6 ≠ 1 → c 23 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k580 a2 p0 hu a3)
   let p2:=fun hu=>k159 hu a0
   let p3:=nn (fun hu=>k14 p2 a1 hu)
   k125 p1 p3
  have k594:c 0 = 0 → c 39 = 0 → c 12 ≠ 2 → c 33 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k57 p0 a4 hu)
   let p2:=fun hu=>k102 a0 hu
   let p3:=nn (fun hu=>k591 a1 p2 hu a2 a3)
   k315 p1 p3
  have k595:c 32 = 2 → c 5 ≠ 2 → c 0 ≠ 0 → c 13 ≠ 0 → c 8 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k2 a2 hu p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=nn (fun hu=>k12 hu p2 a1)
   let p4:=nn (fun hu=>k416 p3 hu)
   let p5:=fun hu=>k117 p4 hu
   let p6:=nn (fun hu=>k19 a4 hu p5)
   let p7:=fun hu=>k177 p6 hu
   let p8:=nn (fun hu=>k515 p1 p7 a1 hu)
   let p9:=fun hu=>k294 p8 hu
   let p10:=fun hu=>k318 a0 hu
   let p11:=nn (fun hu=>k96 p9 hu p10)
   let p12:=fun hu=>k341 hu p11
   let p13:=fun hu=>k171 p6 hu
   let p14:=nn (fun hu=>k37 a5 p13 hu)
   let p15:=fun hu=>k263 p14 hu
   let p16:=nn (fun hu=>k65 hu p12 p15)
   let p17:=fun hu=>k222 hu p14
   let p18:=nn (fun hu=>k30 a3 hu p17)
   let p19:=nn (fun hu=>k499 p18 hu a6)
   k335 p16 p19
  have k596:c 21 = 2 → c 37 ≠ 1 → c 13 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k30 a2 hu p0)
   let p2:=fun hu=>k263 a0 hu
   let p3:=nn (fun hu=>k65 hu a1 p2)
   let p4:=fun hu=>k335 p3 hu
   k499 p1 p4 a3
  have k597:c 59 = 1 → c 5 ≠ 2 → c 0 ≠ 0 → c 13 ≠ 0 → c 8 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k341 hu a0
   let p1:=fun hu=>k596 hu p0 a3 a6
   let p2:=nn (fun hu=>k37 a5 hu p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k295 hu a0
   let p5:=nn (fun hu=>k471 a1 hu p3 p4 a2)
   let p6:=nn (fun hu=>k19 a4 p3 hu)
   k117 p5 p6
  have k598:c 23 = 0 → c 21 ≠ 0 → c 41 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 0 → c 55 ≠ 1 → c 17 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=fun hu=>k590 hu p0 a5
   let p2:=fun hu=>k593 hu p1 a0 a7
   let p3:=fun hu=>k129 hu a0
   let p4:=fun hu=>k223 hu a0
   let p5:=fun hu=>k514 hu p3 p4 a7
   let p6:=nn (fun hu=>k592 p2 hu p5 a2)
   let p7:=fun hu=>k217 hu p6
   let p8:=nn (fun hu=>k27 p7 hu a3)
   let p9:=fun hu=>k215 p8 hu
   let p10:=fun hu=>k325 hu p6
   let p11:=fun hu=>k396 hu
   let p12:=nn (fun hu=>k59 p10 p11 hu)
   let p13:=fun hu=>k323 p12 hu
   let p14:=nn (fun hu=>k68 hu p9 p13)
   let p15:=fun hu=>k576 hu a7
   let p16:=fun hu=>k594 hu p14 a3 a4 p15
   let p17:=nn (fun hu=>k564 p14 a4 a3 hu)
   let p18:=fun hu=>k346 p17 hu
   let p19:=fun hu=>k203 hu p14
   let p20:=fun hu=>k387 hu
   let p21:=nn (fun hu=>k26 p19 p20 hu)
   let p22:=fun hu=>k207 p21 hu
   let p23:=nn (fun hu=>k89 hu p18 p22)
   let p24:=fun hu=>k256 hu p23
   let p25:=fun hu=>k392 hu
   let p26:=nn (fun hu=>k36 p24 p25 hu)
   let p27:=fun hu=>k249 hu p26
   let p28:=fun hu=>k472 hu p16 p27
   let p29:=fun hu=>k173 hu a0
   let p30:=fun hu=>k595 hu p28 p16 p4 p29 a1 a7
   let p31:=nn (fun hu=>k57 hu p15 p30)
   let p32:=fun hu=>k316 p31 hu
   let p33:=fun hu=>k597 hu p28 p16 p4 p29 a1 a7
   let p34:=nn (fun hu=>k96 p32 p33 hu)
   let p35:=fun hu=>k190 hu p34
   let p36:=fun hu=>k420 hu a6 p35
   let p37:=nn (fun hu=>k93 p36 hu a7)
   let p38:=fun hu=>k338 hu p37
   let p39:=fun hu=>k596 hu p38 p4 a7
   let p40:=nn (fun hu=>k37 a1 hu p39)
   let p41:=fun hu=>k171 hu p40
   let p42:=fun hu=>k259 p40 hu
   let p43:=nn (fun hu=>k471 p28 hu p41 p42 p16)
   let p44:=nn (fun hu=>k19 p29 p41 hu)
   k117 p43 p44
  have k599:c 47 = 0 → c 2 ≠ 1 → c 6 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu a0
   let p1:=nn (fun hu=>k72 p0 hu a3)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k372 a0 hu
   let p4:=fun hu=>k400 hu
   let p5:=nn (fun hu=>k95 p3 p4 hu)
   let p6:=fun hu=>k371 hu p5
   let p7:=nn (fun hu=>k79 hu p2 p6)
   let p8:=fun hu=>k132 hu p7
   let p9:=fun hu=>k160 hu p1
   let p10:=nn (fun hu=>k14 a2 p9 hu)
   let p11:=fun hu=>k125 hu p10
   k7 p8 a1 p11
  have k600:c 36 = 2 → c 39 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k64 hu a0
   let p2:=nn (fun hu=>k575 a2 a5 hu a3 a4 p0 p1)
   let p3:=fun hu=>k331 a0 hu
   let p4:=nn (fun hu=>k68 a1 hu p3)
   k215 p2 p4
  have k601:c 36 = 0 → c 0 ≠ 0 → c 5 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k467 a1 a2 hu p0)
   let p2:=fun hu=>k313 hu a0
   let p3:=nn (fun hu=>k57 p2 a3 hu)
   k110 p1 p3
  have k602:c 39 ≠ 0 → c 36 ≠ 0 → c 19 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k585 hu a1 a2 a0)
   k600 p0 a0 a3 a4 a5 a6
  have k603:c 39 = 0 → c 47 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k322 hu a0
   let p4:=fun hu=>k396 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k326 p5 hu
   k81 a1 p2 p6
  have k604:c 21 = 1 → c 13 ≠ 0 → c 23 ≠ 0 → c 21 ≠ 0 → c 41 ≠ 2 → c 55 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k30 a1 p0 hu)
   let p2:=fun hu=>k225 p1 hu
   let p3:=nn (fun hu=>k42 a2 hu p2)
   let p4:=fun hu=>k130 hu p3
   let p5:=fun hu=>k265 a0 hu
   let p6:=fun hu=>k535 a10 hu
   let p7:=nn (fun hu=>k98 hu p5 p6)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k599 hu p4 p8 a4
   let p10:=nn (fun hu=>k85 a6 a9 hu)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k45 hu a7 p11)
   let p13:=fun hu=>k273 hu p12
   let p14:=fun hu=>k229 p1 hu
   let p15:=fun hu=>k589 hu a5 a6 a7 a8 a9 p14
   let p16:=nn (fun hu=>k44 p13 p15 hu)
   let p17:=fun hu=>k210 hu p16
   let p18:=fun hu=>k603 hu p9 p17
   let p19:=fun hu=>k259 a0 hu
   let p20:=fun hu=>k383 hu p7
   let p21:=nn (fun hu=>k91 p20 a5 hu)
   let p22:=fun hu=>k583 p19 a2 hu p21 a3
   let p23:=nn (fun hu=>k602 p18 hu p22 a6 a7 a8 a9)
   let p24:=fun hu=>k171 hu a0
   let p25:=nn (fun hu=>k582 hu p24 a2 p21)
   let p26:=fun hu=>k114 p25 hu
   let p27:=nn (fun hu=>k601 p23 hu p26 a10)
   let p28:=fun hu=>k105 p27 hu
   let p29:=nn (fun hu=>k48 p28 p19 hu)
   let p30:=fun hu=>k99 p27 hu
   let p31:=nn (fun hu=>k530 p25 p24 hu p30)
   k293 p29 p31
  have k605:c 13 ≠ 0 → c 21 ≠ 0 → c 55 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k85 a3 a6 hu)
   let p1:=fun hu=>k290 hu p0
   let p2:=nn (fun hu=>k45 hu a4 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k589 hu a2 a3 a4 a5 a6 a7
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k210 hu p5
   let p8:=fun hu=>k282 p2 hu
   let p9:=fun hu=>k444 hu a5
   let p10:=fun hu=>k598 hu a1 p6 p7 p8 a2 p9 a7
   let p11:=fun hu=>k576 hu a7
   let p12:=fun hu=>k604 hu a0 p10 a1 p6 a2 a3 a4 a5 a6 p11
   let p13:=nn (fun hu=>k37 a1 p12 hu)
   let p14:=fun hu=>k222 hu p13
   let p15:=nn (fun hu=>k30 a0 hu p14)
   let p16:=nn (fun hu=>k550 p15 p10 hu a7)
   let p17:=nn (fun hu=>k558 p16 a0 hu a7)
   let p18:=fun hu=>k351 hu p17
   let p19:=fun hu=>k80 p17 hu
   let p20:=nn (fun hu=>k592 p18 hu p19 p6)
   let p21:=fun hu=>k217 hu p20
   let p22:=nn (fun hu=>k27 p21 hu p7)
   let p23:=fun hu=>k215 p22 hu
   let p24:=fun hu=>k325 hu p20
   let p25:=fun hu=>k396 hu
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   let p27:=fun hu=>k323 p26 hu
   let p28:=nn (fun hu=>k68 hu p23 p27)
   let p29:=fun hu=>k594 hu p28 p7 p8 p11
   let p30:=nn (fun hu=>k596 p13 hu a0 a7)
   let p31:=fun hu=>k341 p30 hu
   let p32:=fun hu=>k228 p15 hu
   let p33:=nn (fun hu=>k93 hu p32 a7)
   let p34:=nn (fun hu=>k420 p33 p9 hu)
   let p35:=fun hu=>k190 p34 hu
   let p36:=nn (fun hu=>k96 hu p31 p35)
   let p37:=fun hu=>k294 hu p36
   let p38:=fun hu=>k260 p13 hu
   let p39:=nn (fun hu=>k48 p37 hu p38)
   let p40:=fun hu=>k106 hu p39
   let p41:=fun hu=>k507 hu p37 p11 p35
   k2 p29 p40 p41
  have k606:c 39 = 0 → c 7 ≠ 0 → c 23 ≠ 0 → c 21 ≠ 0 → c 41 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k603 a0 hu a5)
   let p1:=fun hu=>k372 p0 hu
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k95 p1 p2 hu)
   let p4:=fun hu=>k371 hu p3
   let p5:=fun hu=>k572 hu a1 p4
   let p6:=nn (fun hu=>k599 p0 p5 hu a4)
   let p7:=fun hu=>k162 p6 hu
   let p8:=fun hu=>k535 a7 hu
   let p9:=nn (fun hu=>k98 p7 hu p8)
   let p10:=fun hu=>k16 p6 hu
   let p11:=fun hu=>k265 hu p9
   let p12:=nn (fun hu=>k37 a3 p11 hu)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k123 hu p6
   let p15:=nn (fun hu=>k7 p14 p5 hu)
   let p16:=fun hu=>k128 p15 hu
   let p17:=nn (fun hu=>k17 a1 hu p16)
   let p18:=fun hu=>k166 p17 hu
   let p19:=fun hu=>k156 p6 hu
   let p20:=fun hu=>k415 hu p5 a2 p10
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k120 hu p21
   let p23:=fun hu=>k416 hu p22
   let p24:=fun hu=>k594 hu a0 a5 a6 a7
   let p25:=nn (fun hu=>k564 a0 a6 a5 hu)
   let p26:=fun hu=>k346 p25 hu
   let p27:=fun hu=>k203 hu a0
   let p28:=fun hu=>k387 hu
   let p29:=nn (fun hu=>k26 p27 p28 hu)
   let p30:=fun hu=>k207 p29 hu
   let p31:=nn (fun hu=>k89 hu p26 p30)
   let p32:=fun hu=>k256 hu p31
   let p33:=fun hu=>k392 hu
   let p34:=nn (fun hu=>k36 p32 p33 hu)
   let p35:=fun hu=>k249 hu p34
   let p36:=fun hu=>k472 hu p24 p35
   let p37:=nn (fun hu=>k12 p23 hu p36)
   let p38:=fun hu=>k100 hu p37
   k573 p9 p4 p10 a3 p13 p18 p38
  have k607:c 47 = 0 → c 39 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a2)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k325 hu a0
   let p4:=fun hu=>k396 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k323 p5 hu
   k68 a1 p2 p6
  have k608:c 0 ≠ 0 → c 26 ≠ 1 → c 6 ≠ 0 → c 36 = 0 → c 41 ≠ 1 → c 23 ≠ 0 → c 21 ≠ 0 → c 55 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k576 hu a8
   let p1:=nn (fun hu=>k601 a3 a0 hu p0)
   let p2:=fun hu=>k114 hu p1
   let p3:=nn (fun hu=>k472 p1 a0 hu)
   let p4:=fun hu=>k581 hu a1 p3 a6
   let p5:=fun hu=>k582 p2 p4 a5 hu
   let p6:=nn (fun hu=>k91 hu a7 p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k590 hu p7 a7
   let p9:=nn (fun hu=>k14 a2 p8 hu)
   let p10:=fun hu=>k475 hu p2 a5 p4
   let p11:=nn (fun hu=>k55 p7 p10 hu)
   k158 p9 p11
  have k609:c 0 = 0 → c 13 ≠ 1 → c 23 ≠ 0 → c 21 ≠ 0 → c 55 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=fun hu=>k108 a0 hu
   let p2:=fun hu=>k576 hu a5
   let p3:=nn (fun hu=>k57 p1 p2 hu)
   let p4:=fun hu=>k318 p3 hu
   let p5:=fun hu=>k577 hu p4 a1 a3 a5
   let p6:=nn (fun hu=>k48 p0 p5 hu)
   let p7:=fun hu=>k260 hu p6
   let p8:=nn (fun hu=>k37 a3 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k293 p6 hu
   let p11:=fun hu=>k99 a0 hu
   let p12:=fun hu=>k530 hu p9 p10 p11
   let p13:=fun hu=>k582 p12 p9 a2 hu
   let p14:=nn (fun hu=>k91 hu a4 p13)
   let p15:=fun hu=>k265 p8 hu
   let p16:=fun hu=>k536 hu
   let p17:=nn (fun hu=>k98 hu p15 p16)
   k383 p14 p17
  have k610:c 31 = 2 → c 6 ≠ 1 → c 47 ≠ 0 → c 23 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k123 hu p1
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k42 a3 hu p3)
   let p5:=fun hu=>k130 hu p4
   let p6:=nn (fun hu=>k7 p2 p5 hu)
   let p7:=fun hu=>k159 p1 hu
   let p8:=nn (fun hu=>k592 p7 a2 hu a4)
   k134 p6 p8
  have k611:c 0 = 1 → c 5 ≠ 0 → c 31 = 1 → c 26 ≠ 1 → c 23 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k12 a1 p0 hu)
   let p2:=fun hu=>k114 hu p1
   let p3:=nn (fun hu=>k475 a2 p2 a4 hu)
   let p4:=fun hu=>k3 hu a0
   let p5:=nn (fun hu=>k472 p1 p4 hu)
   k581 p3 a3 p5 a5
  have k612:c 0 = 2 → c 0 ≠ 0 → c 39 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=fun hu=>k601 hu a1 p0 a7
   let p2:=fun hu=>k104 a0 hu
   k602 a2 p1 p2 a3 a4 a5 a6
  have k613:c 5 ≠ 2 → c 0 ≠ 0 → c 39 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k601 hu a1 a0 a7
   let p1:=fun hu=>k453 hu a0 a1
   k602 a2 p0 p1 a3 a4 a5 a6
  have k614:c 26 ≠ 1 → c 19 = 2 → c 5 ≠ 0 → c 0 = 1 → c 47 ≠ 0 → c 23 ≠ 0 → c 21 ≠ 0 → c 41 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k583 a0 a5 a1 hu a6
   let p1:=nn (fun hu=>k91 hu a8 p0)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k611 a3 a2 hu a0 a5 a6
   let p4:=fun hu=>k590 hu p2 a8
   let p5:=fun hu=>k610 hu p4 a4 a5 a7
   k55 p2 p3 p5
  have k615:c 19 = 2 → c 5 ≠ 0 → c 55 ≠ 1 → c 0 = 1 → c 47 ≠ 0 → c 23 ≠ 0 → c 21 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k106 a3 hu
   k614 p0 a0 a1 a3 a4 a5 a6 a7 a2
  have k616:c 21 ≠ 0 → c 55 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k605 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k31 p0 hu
   let p2:=fun hu=>k223 p0 hu
   let p3:=fun hu=>k609 hu p1 p2 a0 a1 a6
   let p4:=fun hu=>k165 hu p0
   let p5:=nn (fun hu=>k85 a2 a5 hu)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k45 hu a3 p6)
   let p8:=fun hu=>k273 hu p7
   let p9:=fun hu=>k589 hu a1 a2 a3 a4 a5 a6
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k278 p10 hu
   let p12:=fun hu=>k210 hu p10
   let p13:=fun hu=>k282 p7 hu
   let p14:=fun hu=>k576 hu a6
   let p15:=fun hu=>k606 hu p4 p2 a0 p11 p12 p13 p14
   let p16:=nn (fun hu=>k613 hu p3 p15 a2 a3 a4 a5 p14)
   let p17:=nn (fun hu=>k472 p16 p3 hu)
   let p18:=fun hu=>k13 hu p16
   let p19:=fun hu=>k612 hu p3 p15 a2 a3 a4 a5 p14
   let p20:=nn (fun hu=>k2 p3 hu p19)
   let p21:=fun hu=>k607 hu p15 p12
   k615 p17 p18 a1 p20 p21 p2 a0 p11
  have k617:c 23 = 1 → c 1 ≠ 2 → c 31 ≠ 2 → c 23 ≠ 0 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a2)
   let p2:=fun hu=>k174 hu a0
   let p3:=fun hu=>k582 a1 p2 a3 hu
   let p4:=nn (fun hu=>k91 hu a4 p3)
   k310 p1 p4
  have k618:c 46 = 0 → c 47 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k351 hu a0
   let p1:=fun hu=>k80 a0 hu
   k592 p0 a1 p1 a2
  have k619:c 47 ≠ 0 → c 23 ≠ 0 → c 6 ≠ 1 → c 13 ≠ 0 → c 8 ≠ 0 → c 41 ≠ 2 → c 55 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k618 hu a0 a5
   let p1:=fun hu=>k587 hu a1 p0 a7
   let p2:=nn (fun hu=>k30 a3 p1 hu)
   let p3:=fun hu=>k225 p2 hu
   let p4:=nn (fun hu=>k42 a1 hu p3)
   let p5:=fun hu=>k610 hu a2 a0 a1 a5
   let p6:=nn (fun hu=>k617 p4 hu p5 a1 a6)
   let p7:=fun hu=>k174 hu p4
   let p8:=nn (fun hu=>k19 a4 p7 hu)
   k117 p6 p8
  have k620:c 8 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → c 23 ≠ 0 → c 21 = 0 → c 17 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k170 hu a4
   let p1:=nn (fun hu=>k19 p0 a0 hu)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k416 hu p2
   let p4:=nn (fun hu=>k12 p3 hu a1)
   let p5:=fun hu=>k100 hu p4
   let p6:=nn (fun hu=>k2 a2 p5 hu)
   let p7:=fun hu=>k258 a4 hu
   let p8:=nn (fun hu=>k507 p6 p7 a6 hu)
   let p9:=fun hu=>k190 hu p8
   let p10:=fun hu=>k420 hu a5 p9
   let p11:=fun hu=>k342 hu p8
   k446 a4 a0 a3 p10 p11
  have k621:c 23 ≠ 0 → c 21 = 0 → c 41 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 0 → c 55 ≠ 1 → c 17 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k264 a1 hu
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k98 p0 hu p1)
   let p3:=fun hu=>k163 hu p2
   let p4:=fun hu=>k220 hu a1
   let p5:=fun hu=>k170 hu a1
   let p6:=nn (fun hu=>k619 hu a0 p3 p4 p5 a2 a5 a7)
   let p7:=nn (fun hu=>k607 p6 hu a3)
   let p8:=fun hu=>k576 hu a7
   let p9:=fun hu=>k594 hu p7 a3 a4 p8
   let p10:=nn (fun hu=>k564 p7 a4 a3 hu)
   let p11:=fun hu=>k346 p10 hu
   let p12:=fun hu=>k203 hu p7
   let p13:=fun hu=>k387 hu
   let p14:=nn (fun hu=>k26 p12 p13 hu)
   let p15:=fun hu=>k207 p14 hu
   let p16:=nn (fun hu=>k89 hu p11 p15)
   let p17:=fun hu=>k256 hu p16
   let p18:=fun hu=>k392 hu
   let p19:=nn (fun hu=>k36 p17 p18 hu)
   let p20:=fun hu=>k249 hu p19
   let p21:=fun hu=>k472 hu p9 p20
   let p22:=nn (fun hu=>k620 hu p21 p9 a0 a1 a6 p8)
   let p23:=fun hu=>k177 p22 hu
   let p24:=fun hu=>k258 a1 hu
   let p25:=fun hu=>k515 hu p23 p21 p24
   let p26:=nn (fun hu=>k2 p9 p25 hu)
   let p27:=nn (fun hu=>k507 p26 p24 p8 hu)
   let p28:=fun hu=>k190 hu p27
   let p29:=fun hu=>k420 hu a6 p28
   let p30:=fun hu=>k174 p22 hu
   let p31:=nn (fun hu=>k42 a0 p30 hu)
   let p32:=fun hu=>k225 hu p31
   let p33:=nn (fun hu=>k30 p4 hu p32)
   let p34:=fun hu=>k228 p33 hu
   k93 p29 p34 a7
  have k622:c 59 = 2 → c 37 ≠ 0 → c 17 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k65 a1 hu p0)
   let p2:=fun hu=>k190 hu a0
   let p3:=fun hu=>k420 hu a2 p2
   let p4:=nn (fun hu=>k93 p3 hu a3)
   k338 p1 p4
  have k623:c 43 ≠ 0 → c 25 ≠ 1 → c 51 ≠ 2 → c 49 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k574 hu a3 a1 a0
   let p1:=nn (fun hu=>k85 p0 a4 hu)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k544 hu a4 p2 a0
   let p4:=nn (fun hu=>k616 hu p3 p0 a1 a2 a4 a5)
   let p5:=fun hu=>k264 p4 hu
   let p6:=fun hu=>k536 hu
   let p7:=nn (fun hu=>k98 p5 hu p6)
   let p8:=fun hu=>k163 hu p7
   let p9:=nn (fun hu=>k45 hu a1 p2)
   let p10:=fun hu=>k273 hu p9
   let p11:=fun hu=>k589 hu p3 p0 a1 a2 a4 a5
   let p12:=nn (fun hu=>k44 p10 p11 hu)
   let p13:=fun hu=>k278 p12 hu
   let p14:=fun hu=>k210 hu p12
   let p15:=fun hu=>k282 p9 hu
   let p16:=fun hu=>k444 hu a2
   let p17:=nn (fun hu=>k621 hu p4 p13 p14 p15 p3 p16 a5)
   let p18:=fun hu=>k593 hu p8 p17 a5
   let p19:=fun hu=>k129 hu p17
   let p20:=fun hu=>k220 hu p4
   let p21:=fun hu=>k514 hu p19 p20 a5
   let p22:=nn (fun hu=>k592 p18 hu p21 p13)
   let p23:=nn (fun hu=>k607 p22 hu p14)
   let p24:=fun hu=>k576 hu a5
   let p25:=fun hu=>k594 hu p23 p14 p15 p24
   let p26:=fun hu=>k258 p4 hu
   let p27:=fun hu=>k261 p4 hu
   let p28:=fun hu=>k622 hu p27 p16 a5
   let p29:=fun hu=>k507 hu p26 p24 p28
   let p30:=nn (fun hu=>k2 p25 hu p29)
   let p31:=fun hu=>k100 p30 hu
   let p32:=nn (fun hu=>k564 p23 p15 p14 hu)
   let p33:=fun hu=>k346 p32 hu
   let p34:=fun hu=>k203 hu p23
   let p35:=fun hu=>k387 hu
   let p36:=nn (fun hu=>k26 p34 p35 hu)
   let p37:=fun hu=>k207 p36 hu
   let p38:=nn (fun hu=>k89 hu p33 p37)
   let p39:=fun hu=>k256 hu p38
   let p40:=fun hu=>k392 hu
   let p41:=nn (fun hu=>k36 p39 p40 hu)
   let p42:=fun hu=>k249 hu p41
   let p43:=fun hu=>k472 hu p25 p42
   let p44:=nn (fun hu=>k12 hu p31 p43)
   let p45:=nn (fun hu=>k416 p44 hu)
   let p46:=fun hu=>k170 hu p4
   let p47:=nn (fun hu=>k515 p30 hu p43 p26)
   let p48:=fun hu=>k177 hu p47
   let p49:=nn (fun hu=>k19 p46 p48 hu)
   k117 p45 p49
  have k624:c 0 = 0 → c 39 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu a1
   let p1:=fun hu=>k108 a0 hu
   let p2:=nn (fun hu=>k57 p1 a2 hu)
   let p3:=fun hu=>k315 p2 hu
   let p4:=nn (fun hu=>k61 p0 hu p3)
   let p5:=fun hu=>k333 p4 hu
   let p6:=fun hu=>k203 hu a1
   let p7:=fun hu=>k387 hu
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=fun hu=>k207 p8 hu
   let p10:=nn (fun hu=>k89 hu p5 p9)
   let p11:=fun hu=>k256 hu p10
   let p12:=fun hu=>k392 hu
   let p13:=fun hu=>k102 a0 hu
   let p14:=fun hu=>k253 hu p4
   let p15:=nn (fun hu=>k35 p13 p14 hu)
   let p16:=fun hu=>k249 p15 hu
   k36 p11 p12 p16
  have k625:c 5 = 2 → c 39 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu a1
   let p1:=fun hu=>k492 hu a2 a0
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k333 p2 hu
   let p4:=fun hu=>k203 hu a1
   let p5:=fun hu=>k387 hu
   let p6:=nn (fun hu=>k26 p4 p5 hu)
   let p7:=fun hu=>k207 p6 hu
   let p8:=nn (fun hu=>k89 hu p3 p7)
   let p9:=fun hu=>k256 hu p8
   let p10:=fun hu=>k392 hu
   let p11:=fun hu=>k624 hu a1 a2
   let p12:=nn (fun hu=>k472 a0 p11 hu)
   let p13:=fun hu=>k249 p12 hu
   k36 p9 p10 p13
  have k626:c 39 = 0 → c 0 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k624 hu a0 a4
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k625 hu a0 a4
   let p4:=nn (fun hu=>k12 hu p2 p3)
   let p5:=nn (fun hu=>k416 p4 hu)
   let p6:=nn (fun hu=>k515 p1 hu p3 a2)
   let p7:=fun hu=>k177 hu p6
   let p8:=nn (fun hu=>k19 a3 p7 hu)
   k117 p5 p8
  have k627:c 12 ≠ 2 → c 47 ≠ 2 → c 39 ≠ 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k607 hu a2 a0
   let p1:=nn (fun hu=>k27 a3 hu a0)
   let p2:=fun hu=>k218 p1 hu
   k81 p0 p2 a1
  have k628:c 5 ≠ 2 → c 0 = 1 → c 21 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k100 a1 hu
   let p1:=nn (fun hu=>k12 hu p0 a0)
   let p2:=nn (fun hu=>k416 p1 hu)
   let p3:=fun hu=>k170 hu a2
   let p4:=fun hu=>k258 a2 hu
   let p5:=nn (fun hu=>k515 a1 hu a0 p4)
   let p6:=fun hu=>k177 hu p5
   let p7:=nn (fun hu=>k19 p3 p6 hu)
   k117 p2 p7
  have k629:c 36 ≠ 2 → c 10 ≠ 2 → c 36 ≠ 1 → c 28 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k61 hu a2 a0)
   let p1:=fun hu=>k194 hu p0
   let p2:=fun hu=>k487 hu a0 a3 a4
   k22 p1 p2 a1
  have k630:c 36 = 2 → c 0 ≠ 2 → c 21 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k492 a0 a3 hu
   let p1:=fun hu=>k628 p0 hu a2
   let p2:=nn (fun hu=>k2 hu p1 a1)
   let p3:=fun hu=>k315 hu a0
   let p4:=nn (fun hu=>k57 hu a3 p3)
   k108 p2 p4
  have k631:c 47 ≠ 2 → c 36 ≠ 2 → c 39 ≠ 0 → c 24 = 0 → c 24 ≠ 2 → c 28 ≠ 0 → c 50 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k208 hu a3
   let p1:=nn (fun hu=>k627 hu a0 a2 p0)
   let p2:=fun hu=>k216 p1 hu
   let p3:=nn (fun hu=>k68 a2 hu p2)
   let p4:=fun hu=>k330 hu p3
   let p5:=nn (fun hu=>k629 a1 hu p4 a5 a7)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k276 a3 hu
   let p8:=fun hu=>k24 hu p5
   let p9:=fun hu=>k140 hu p5
   k426 a3 p6 a2 p7 p8 p9 a6 a0 a4
  have k632:c 46 = 2 → c 41 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k371 a0 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k372 hu p2
   let p4:=fun hu=>k353 hu a0
   let p5:=nn (fun hu=>k72 a1 hu p4)
   let p6:=fun hu=>k355 p5 hu
   k81 p3 p6 a2
  have k633:c 37 = 1 → c 17 ≠ 0 → c 59 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=fun hu=>k66 hu a0
   let p2:=fun hu=>k622 hu p1 a1 a3
   k96 a2 p0 p2
  have k634:c 39 = 0 → c 36 ≠ 2 → c 33 ≠ 2 → c 41 = 2 → c 21 = 1 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k265 a4 hu
   let p1:=fun hu=>k105 hu a5
   let p2:=fun hu=>k528 p1 hu
   let p3:=nn (fun hu=>k98 hu p0 p2)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k278 hu a3
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k383 hu p3
   let p9:=fun hu=>k390 hu
   let p10:=fun hu=>k576 hu a6
   let p11:=fun hu=>k625 hu a0 p10
   let p12:=fun hu=>k291 a5 hu
   let p13:=fun hu=>k171 hu a4
   let p14:=nn (fun hu=>k440 hu p11 p12 p13)
   let p15:=fun hu=>k122 p14 hu
   let p16:=nn (fun hu=>k83 p9 hu p15)
   let p17:=fun hu=>k375 p16 hu
   let p18:=nn (fun hu=>k91 p8 p17 hu)
   let p19:=fun hu=>k382 hu p18
   let p20:=fun hu=>k363 hu p3
   let p21:=fun hu=>k574 hu p19 p7 p20
   let p22:=fun hu=>k568 hu p19
   let p23:=nn (fun hu=>k85 p21 p22 hu)
   let p24:=fun hu=>k290 hu p23
   let p25:=nn (fun hu=>k45 hu p7 p24)
   let p26:=fun hu=>k282 p25 hu
   let p27:=fun hu=>k329 hu a0
   let p28:=nn (fun hu=>k61 p27 hu a1)
   let p29:=fun hu=>k195 hu p28
   let p30:=fun hu=>k202 hu a3
   let p31:=nn (fun hu=>k22 hu p29 p30)
   let p32:=fun hu=>k138 hu p31
   let p33:=fun hu=>k146 hu p23
   let p34:=nn (fun hu=>k10 p32 hu p33)
   let p35:=fun hu=>k142 p34 hu
   k58 p26 p35 a2
  have k635:c 36 ≠ 2 → c 12 = 2 → c 41 = 2 → c 47 ≠ 2 → c 41 ≠ 0 → c 21 = 1 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k265 a5 hu
   let p1:=fun hu=>k105 hu a6
   let p2:=fun hu=>k528 p1 hu
   let p3:=nn (fun hu=>k98 hu p0 p2)
   let p4:=fun hu=>k383 hu p3
   let p5:=fun hu=>k213 a1 hu
   let p6:=fun hu=>k634 hu a0 p5 a2 a5 a6 a7
   let p7:=fun hu=>k216 a1 hu
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k330 hu p8
   let p10:=nn (fun hu=>k61 hu p9 a0)
   let p11:=fun hu=>k576 hu a7
   let p12:=nn (fun hu=>k601 p10 p1 hu p11)
   let p13:=nn (fun hu=>k472 p12 p1 hu)
   let p14:=fun hu=>k38 hu a5
   let p15:=fun hu=>k162 hu p3
   let p16:=fun hu=>k75 hu a2
   let p17:=fun hu=>k584 p13 hu p14 p15 p16 a7
   let p18:=nn (fun hu=>k91 p4 hu p17)
   let p19:=fun hu=>k389 hu
   let p20:=fun hu=>k202 hu a2
   let p21:=nn (fun hu=>k629 a0 p20 p9 hu p11)
   let p22:=fun hu=>k300 p21 hu
   let p23:=fun hu=>k182 hu p21
   let p24:=nn (fun hu=>k513 hu p22 p23 a7)
   let p25:=fun hu=>k369 hu p24
   let p26:=nn (fun hu=>k77 p19 hu p25)
   let p27:=fun hu=>k366 p26 hu
   let p28:=fun hu=>k363 hu p3
   let p29:=nn (fun hu=>k544 p18 p27 hu p28)
   let p30:=fun hu=>k344 hu p8
   let p31:=fun hu=>k191 hu p21
   let p32:=fun hu=>k210 a1 hu
   let p33:=fun hu=>k422 hu p30 p6 a4 p31 a3 p32
   let p34:=fun hu=>k149 hu p24
   let p35:=nn (fun hu=>k10 hu p33 p34)
   let p36:=fun hu=>k144 p35 hu
   let p37:=nn (fun hu=>k85 p36 p27 hu)
   k290 p29 p37
  have k636:c 12 = 2 → c 41 = 2 → c 47 ≠ 2 → c 41 ≠ 0 → c 21 = 1 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k576 hu a6
   let p1:=nn (fun hu=>k635 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k315 hu p1
   let p3:=nn (fun hu=>k57 hu p0 p2)
   let p4:=fun hu=>k297 hu p3
   let p5:=fun hu=>k265 a4 hu
   let p6:=fun hu=>k105 hu a5
   let p7:=fun hu=>k528 p6 hu
   let p8:=nn (fun hu=>k98 hu p5 p7)
   let p9:=fun hu=>k383 hu p8
   let p10:=fun hu=>k390 hu
   let p11:=fun hu=>k254 hu p1
   let p12:=fun hu=>k472 hu p6 p11
   let p13:=fun hu=>k291 a5 hu
   let p14:=fun hu=>k171 hu a4
   let p15:=nn (fun hu=>k440 hu p12 p13 p14)
   let p16:=fun hu=>k122 p15 hu
   let p17:=nn (fun hu=>k83 p10 hu p16)
   let p18:=fun hu=>k375 p17 hu
   let p19:=nn (fun hu=>k91 p9 p18 hu)
   let p20:=fun hu=>k382 hu p19
   let p21:=fun hu=>k279 hu p8
   let p22:=fun hu=>k210 a0 hu
   let p23:=nn (fun hu=>k44 p21 hu p22)
   let p24:=fun hu=>k274 p23 hu
   let p25:=fun hu=>k363 hu p8
   let p26:=fun hu=>k574 hu p20 p24 p25
   let p27:=fun hu=>k568 hu p20
   let p28:=fun hu=>k29 hu a0
   let p29:=fun hu=>k202 hu a1
   let p30:=fun hu=>k64 hu p1
   let p31:=nn (fun hu=>k575 p26 p27 p28 p24 hu p29 p30)
   let p32:=fun hu=>k302 hu p31
   let p33:=nn (fun hu=>k51 p4 hu p32)
   let p34:=fun hu=>k192 hu p33
   let p35:=nn (fun hu=>k22 hu p34 p29)
   let p36:=fun hu=>k138 hu p35
   let p37:=nn (fun hu=>k85 p26 p27 hu)
   let p38:=fun hu=>k290 hu p37
   let p39:=nn (fun hu=>k45 hu p24 p38)
   let p40:=fun hu=>k282 p39 hu
   let p41:=fun hu=>k213 a0 hu
   let p42:=nn (fun hu=>k58 p40 hu p41)
   let p43:=fun hu=>k142 hu p42
   let p44:=fun hu=>k146 hu p37
   k10 p36 p43 p44
  have k637:c 36 = 2 → c 41 = 2 → c 21 = 1 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a2 hu
   let p1:=fun hu=>k105 hu a3
   let p2:=fun hu=>k528 p1 hu
   let p3:=nn (fun hu=>k98 hu p0 p2)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k278 hu a1
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k356 a1 hu
   let p9:=fun hu=>k74 hu a1
   let p10:=fun hu=>k636 hu a1 p8 p9 a2 a3 a4
   let p11:=nn (fun hu=>k27 hu p7 p10)
   let p12:=fun hu=>k211 p11 hu
   let p13:=fun hu=>k576 hu a4
   let p14:=fun hu=>k315 hu a0
   let p15:=nn (fun hu=>k57 hu p13 p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=fun hu=>k383 hu p3
   let p18:=fun hu=>k390 hu
   let p19:=fun hu=>k254 hu a0
   let p20:=fun hu=>k472 hu p1 p19
   let p21:=fun hu=>k291 a3 hu
   let p22:=fun hu=>k171 hu a2
   let p23:=nn (fun hu=>k440 hu p20 p21 p22)
   let p24:=fun hu=>k122 p23 hu
   let p25:=nn (fun hu=>k83 p18 hu p24)
   let p26:=fun hu=>k375 p25 hu
   let p27:=nn (fun hu=>k91 p17 p26 hu)
   let p28:=fun hu=>k382 hu p27
   let p29:=fun hu=>k274 p6 hu
   let p30:=fun hu=>k363 hu p3
   let p31:=fun hu=>k574 hu p28 p29 p30
   let p32:=fun hu=>k568 hu p28
   let p33:=fun hu=>k196 hu a0
   let p34:=fun hu=>k64 hu a0
   let p35:=nn (fun hu=>k575 p31 p32 p7 p29 hu p33 p34)
   let p36:=fun hu=>k302 hu p35
   let p37:=nn (fun hu=>k51 p16 hu p36)
   let p38:=fun hu=>k192 hu p37
   let p39:=nn (fun hu=>k22 hu p38 p33)
   let p40:=fun hu=>k138 hu p39
   let p41:=nn (fun hu=>k85 p31 p32 hu)
   let p42:=fun hu=>k146 hu p41
   let p43:=nn (fun hu=>k10 p40 hu p42)
   let p44:=fun hu=>k142 p43 hu
   let p45:=fun hu=>k197 p39 hu
   let p46:=fun hu=>k214 p11 hu
   let p47:=fun hu=>k331 a0 hu
   let p48:=nn (fun hu=>k68 p46 hu p47)
   let p49:=fun hu=>k344 hu p48
   let p50:=nn (fun hu=>k67 p45 p49 hu)
   let p51:=fun hu=>k321 hu p50
   k58 p12 p44 p51
  have k638:c 55 ≠ 1 → c 36 ≠ 2 → c 39 ≠ 0 → c 6 = 1 → c 41 ≠ 1 → c 60 = 0 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k105 hu a6
   let p1:=fun hu=>k49 a6 hu
   let p2:=fun hu=>k15 hu a3
   let p3:=nn (fun hu=>k590 a3 hu a0)
   let p4:=fun hu=>k270 hu p3
   let p5:=fun hu=>k383 hu a5
   let p6:=nn (fun hu=>k91 p5 a0 hu)
   let p7:=fun hu=>k258 hu a6
   let p8:=fun hu=>k583 p1 p4 hu p6 p7
   let p9:=nn (fun hu=>k585 a1 hu p8 a2)
   k608 p0 p1 p2 p9 a4 p4 p7 a0 a7
  have k639:c 51 = 2 → c 55 = 1 → c 24 = 1 → c 12 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k369 hu a0
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k366 p2 hu
   let p4:=fun hu=>k149 hu a0
   let p5:=fun hu=>k388 hu
   let p6:=fun hu=>k243 hu a1
   let p7:=nn (fun hu=>k33 p5 p6 hu)
   let p8:=fun hu=>k242 p7 hu
   let p9:=nn (fun hu=>k529 a2 a3 p3 p4 hu p8)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k10 p10 hu p4)
   let p12:=fun hu=>k209 hu a2
   let p13:=nn (fun hu=>k27 hu p12 a3)
   let p14:=fun hu=>k211 p13 hu
   let p15:=nn (fun hu=>k544 a1 p3 hu a4)
   let p16:=fun hu=>k284 p15 hu
   let p17:=nn (fun hu=>k58 p14 hu p16)
   k142 p11 p17
  have k640:c 41 = 2 → c 21 = 1 → c 26 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=fun hu=>k105 hu a2
   let p2:=fun hu=>k528 p1 hu
   let p3:=nn (fun hu=>k98 hu p0 p2)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k278 hu a0
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k209 hu p6
   let p9:=fun hu=>k356 a0 hu
   let p10:=fun hu=>k74 hu a0
   let p11:=fun hu=>k636 hu a0 p9 p10 a1 a2 a3
   let p12:=nn (fun hu=>k27 hu p8 p11)
   let p13:=fun hu=>k211 p12 hu
   let p14:=fun hu=>k637 hu a0 a1 a2 a3
   let p15:=fun hu=>k202 hu a0
   let p16:=fun hu=>k214 p12 hu
   let p17:=fun hu=>k162 hu p3
   let p18:=fun hu=>k161 hu a0
   let p19:=nn (fun hu=>k14 p17 hu p18)
   let p20:=fun hu=>k75 hu a0
   let p21:=nn (fun hu=>k638 hu p14 p16 p19 p20 p3 a2 a3)
   let p22:=fun hu=>k363 hu p3
   let p23:=fun hu=>k639 hu p21 p6 p11 p22
   let p24:=fun hu=>k519 hu p23 a3
   let p25:=fun hu=>k576 hu a3
   let p26:=nn (fun hu=>k629 p14 p15 hu p24 p25)
   let p27:=fun hu=>k195 hu p26
   let p28:=fun hu=>k330 p26 hu
   let p29:=nn (fun hu=>k68 p16 p28 hu)
   let p30:=fun hu=>k345 hu p29
   let p31:=fun hu=>k404 hu p7 p13 p27 p30
   let p32:=fun hu=>k388 hu
   let p33:=fun hu=>k243 hu p21
   let p34:=nn (fun hu=>k33 p32 p33 hu)
   let p35:=fun hu=>k242 p34 hu
   let p36:=fun hu=>k436 hu p35
   let p37:=fun hu=>k381 hu p21
   let p38:=nn (fun hu=>k84 p36 p37 hu)
   let p39:=fun hu=>k379 p38 hu
   let p40:=nn (fun hu=>k85 p31 hu p39)
   let p41:=fun hu=>k405 hu p24 p27 p23
   let p42:=fun hu=>k403 hu p41 p27 p30
   let p43:=nn (fun hu=>k58 p13 p42 hu)
   let p44:=fun hu=>k143 hu p43
   k488 p40 p44 p27 p24
  have k641:c 28 ≠ 0 → c 10 ≠ 0 → c 39 ≠ 0 → c 55 = 1 → c 60 = 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k487 hu a5 a0 a6
   let p1:=nn (fun hu=>k22 a1 p0 hu)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k488 hu p2 p0 a0
   let p4:=fun hu=>k363 hu a4
   let p5:=nn (fun hu=>k544 a3 p3 hu p4)
   let p6:=fun hu=>k290 p5 hu
   let p7:=nn (fun hu=>k85 hu p3 p6)
   let p8:=fun hu=>k47 hu p5
   let p9:=fun hu=>k199 p1 hu
   let p10:=nn (fun hu=>k404 p7 p8 hu p0 p9)
   let p11:=fun hu=>k319 p10 hu
   let p12:=nn (fun hu=>k67 p11 hu p9)
   let p13:=fun hu=>k279 hu a4
   let p14:=fun hu=>k275 hu p5
   let p15:=nn (fun hu=>k44 p13 hu p14)
   let p16:=fun hu=>k388 hu
   let p17:=fun hu=>k243 hu a3
   let p18:=nn (fun hu=>k33 p16 p17 hu)
   let p19:=fun hu=>k242 p18 hu
   let p20:=nn (fun hu=>k458 p15 p1 hu p3 p19)
   let p21:=fun hu=>k216 p20 hu
   let p22:=nn (fun hu=>k68 a2 hu p21)
   k344 p12 p22
  have k642:c 10 ≠ 0 → c 39 ≠ 0 → c 55 = 1 → c 60 = 0 → c 36 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k576 hu a5
   let p2:=nn (fun hu=>k641 hu a0 a1 a2 a3 a4 p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k182 hu p2
   let p5:=nn (fun hu=>k513 hu p3 p4 a5)
   let p6:=fun hu=>k369 hu p5
   let p7:=nn (fun hu=>k77 p0 hu p6)
   let p8:=fun hu=>k366 p7 hu
   let p9:=fun hu=>k388 hu
   let p10:=fun hu=>k243 hu a2
   let p11:=nn (fun hu=>k33 p9 p10 hu)
   let p12:=fun hu=>k242 p11 hu
   let p13:=fun hu=>k436 hu p12
   let p14:=fun hu=>k381 hu a2
   let p15:=nn (fun hu=>k84 p13 p14 hu)
   let p16:=fun hu=>k379 p15 hu
   let p17:=nn (fun hu=>k85 hu p8 p16)
   let p18:=fun hu=>k144 hu p17
   let p19:=fun hu=>k149 hu p5
   let p20:=nn (fun hu=>k10 p18 hu p19)
   let p21:=fun hu=>k142 p20 hu
   let p22:=fun hu=>k363 hu a3
   let p23:=nn (fun hu=>k544 a2 p8 hu p22)
   let p24:=fun hu=>k284 p23 hu
   let p25:=nn (fun hu=>k58 hu p21 p24)
   let p26:=fun hu=>k319 p25 hu
   let p27:=fun hu=>k139 p20 hu
   let p28:=nn (fun hu=>k22 a0 p27 hu)
   let p29:=fun hu=>k199 p28 hu
   let p30:=nn (fun hu=>k67 p26 hu p29)
   let p31:=fun hu=>k279 hu a3
   let p32:=fun hu=>k275 hu p23
   let p33:=nn (fun hu=>k44 p31 hu p32)
   let p34:=nn (fun hu=>k529 p33 hu p8 p19 a0 p12)
   let p35:=fun hu=>k216 p34 hu
   let p36:=nn (fun hu=>k68 a1 hu p35)
   k344 p30 p36
  have k643:c 55 = 1 → c 21 = 1 → c 36 ≠ 2 → c 41 ≠ 2 → c 27 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k375 hu a0
   let p6:=nn (fun hu=>k83 p4 p5 hu)
   let p7:=fun hu=>k122 hu p6
   let p8:=fun hu=>k171 hu a1
   let p9:=nn (fun hu=>k440 p7 hu a4 p8)
   let p10:=fun hu=>k576 hu a5
   let p11:=fun hu=>k625 p9 hu p10
   let p12:=nn (fun hu=>k642 hu p11 a0 p2 a2 a5)
   let p13:=fun hu=>k200 p12 hu
   let p14:=nn (fun hu=>k72 p13 hu a3)
   let p15:=fun hu=>k277 hu p14
   let p16:=nn (fun hu=>k44 p3 p15 hu)
   let p17:=fun hu=>k275 p16 hu
   let p18:=fun hu=>k363 hu p2
   let p19:=nn (fun hu=>k544 a0 hu p17 p18)
   let p20:=fun hu=>k23 p12 hu
   let p21:=fun hu=>k191 p12 hu
   let p22:=nn (fun hu=>k488 p19 hu p20 p21)
   let p23:=fun hu=>k388 hu
   let p24:=fun hu=>k243 hu a0
   let p25:=nn (fun hu=>k33 p23 p24 hu)
   let p26:=fun hu=>k242 p25 hu
   let p27:=nn (fun hu=>k76 p18 hu p26)
   let p28:=fun hu=>k286 hu p27
   let p29:=nn (fun hu=>k45 hu p28 p17)
   let p30:=fun hu=>k282 p29 hu
   let p31:=fun hu=>k138 hu p12
   let p32:=fun hu=>k24 p12 hu
   let p33:=nn (fun hu=>k629 a2 p32 hu p21 p10)
   let p34:=fun hu=>k330 p33 hu
   let p35:=nn (fun hu=>k68 p11 p34 hu)
   let p36:=fun hu=>k345 hu p35
   let p37:=fun hu=>k403 hu p31 p20 p36
   let p38:=nn (fun hu=>k58 p30 p37 hu)
   k143 p22 p38
  have k644:c 23 = 0 → c 46 ≠ 0 → c 6 ≠ 0 → c 55 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k580 a0 a1 hu a4)
   let p1:=fun hu=>k270 a0 hu
   let p2:=fun hu=>k590 hu p1 a3
   let p3:=nn (fun hu=>k14 a2 p2 hu)
   k125 p0 p3
  have k645:c 19 ≠ 2 → c 0 ≠ 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k585 a3 hu a0 a2)
   let p1:=fun hu=>k472 hu a1 a0
   k601 p0 a1 p1 a4
  have k646:c 46 ≠ 0 → c 60 = 0 → c 39 ≠ 0 → c 55 ≠ 1 → c 36 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k162 hu a1
   let p1:=fun hu=>k644 hu a0 p0 a3 a5
   let p2:=fun hu=>k587 hu p1 a0 a5
   let p3:=fun hu=>k264 hu a1
   let p4:=fun hu=>k609 hu p2 p1 p3 a3 a5
   let p5:=fun hu=>k576 hu a5
   let p6:=nn (fun hu=>k645 hu p4 a2 a4 p5)
   let p7:=fun hu=>k104 hu p6
   let p8:=nn (fun hu=>k2 p4 hu p7)
   let p9:=fun hu=>k383 hu a1
   let p10:=nn (fun hu=>k91 p9 a3 hu)
   let p11:=nn (fun hu=>k583 hu p1 p6 p10 p3)
   k106 p8 p11
  have k647:c 0 ≠ 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 23 ≠ 0 → c 55 = 2 → c 21 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k645 hu a0 a1 a2 a6)
   let p1:=fun hu=>k104 hu p0
   let p2:=nn (fun hu=>k2 a0 hu p1)
   let p3:=nn (fun hu=>k583 hu a3 p0 a4 a5)
   k106 p2 p3
  have k648:c 41 ≠ 2 → c 24 ≠ 1 → c 46 = 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k351 hu a2
   let p1:=fun hu=>k80 a2 hu
   let p2:=nn (fun hu=>k592 p0 hu p1 a0)
   let p3:=nn (fun hu=>k607 p2 a3 hu)
   let p4:=fun hu=>k210 p3 hu
   let p5:=nn (fun hu=>k44 hu a1 p4)
   let p6:=fun hu=>k516 hu p1 p0
   let p7:=fun hu=>k576 hu a6
   let p8:=nn (fun hu=>k631 p6 a4 a3 p5 p4 hu a5 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=nn (fun hu=>k72 p0 hu a0)
   let p11:=fun hu=>k201 hu p10
   let p12:=nn (fun hu=>k22 p9 p11 hu)
   let p13:=fun hu=>k199 p12 hu
   let p14:=fun hu=>k140 hu p12
   k426 p5 p13 a3 p0 p9 p14 a5 p6 p4
  have k649:c 24 ≠ 1 → c 46 = 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 50 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k648 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k278 hu p0
   let p2:=nn (fun hu=>k44 hu a0 p1)
   let p3:=fun hu=>k80 a1 hu
   let p4:=fun hu=>k351 hu a1
   let p5:=fun hu=>k516 hu p3 p4
   let p6:=fun hu=>k576 hu a5
   let p7:=nn (fun hu=>k631 p5 a3 a2 p2 p1 hu a4 p6)
   let p8:=fun hu=>k191 hu p7
   let p9:=fun hu=>k75 hu p0
   let p10:=nn (fun hu=>k549 p2 p1 a4 hu p8 p9)
   let p11:=fun hu=>k300 p7 hu
   let p12:=fun hu=>k182 hu p7
   let p13:=nn (fun hu=>k513 hu p11 p12 a5)
   k149 p10 p13
  have k650:c 21 = 0 → c 59 ≠ 2 → c 39 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k507 hu p0 a3 a1
   let p2:=fun hu=>k170 hu a0
   k626 a2 p1 p0 p2 a3
  have k651:c 59 ≠ 2 → c 13 = 1 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k576 hu a3
   let p1:=fun hu=>k624 hu a2 p0
   let p2:=fun hu=>k650 hu a0 a2 p0
   let p3:=fun hu=>k221 a1 hu
   let p4:=nn (fun hu=>k37 p2 p3 hu)
   let p5:=fun hu=>k31 hu a1
   let p6:=nn (fun hu=>k596 p4 hu p5 a3)
   let p7:=fun hu=>k341 p6 hu
   let p8:=nn (fun hu=>k96 hu p7 a0)
   let p9:=fun hu=>k294 hu p8
   let p10:=fun hu=>k507 hu p9 p0 a0
   let p11:=nn (fun hu=>k2 p1 hu p10)
   let p12:=fun hu=>k260 p4 hu
   let p13:=nn (fun hu=>k48 p9 hu p12)
   k106 p11 p13
  have k652:c 13 = 1 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k576 hu a2
   let p1:=nn (fun hu=>k651 hu a0 a1 a2)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k57 hu p0 p2)
   let p4:=fun hu=>k297 hu p3
   let p5:=fun hu=>k228 a0 hu
   let p6:=nn (fun hu=>k93 hu p5 a2)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k190 hu p1
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k183 p9 hu
   let p11:=fun hu=>k511 hu p7 a2
   k51 p4 p10 p11
  have k653:c 41 ≠ 0 → c 41 ≠ 2 → c 21 = 2 → c 47 ≠ 2 → c 13 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k72 a0 hu a1)
   let p1:=fun hu=>k355 p0 hu
   let p2:=nn (fun hu=>k81 hu p1 a3)
   let p3:=fun hu=>k222 hu a2
   let p4:=nn (fun hu=>k30 hu a4 p3)
   let p5:=fun hu=>k165 hu p4
   let p6:=fun hu=>k632 hu a0 a3
   let p7:=fun hu=>k572 hu p5 p6
   let p8:=nn (fun hu=>k599 p2 p7 hu a1)
   let p9:=fun hu=>k162 p8 hu
   let p10:=fun hu=>k266 a2 hu
   let p11:=nn (fun hu=>k98 p9 hu p10)
   let p12:=fun hu=>k16 p8 hu
   let p13:=fun hu=>k39 hu a2
   let p14:=fun hu=>k260 a2 hu
   let p15:=nn (fun hu=>k573 p11 p6 p12 p13 p14 a4 hu)
   let p16:=fun hu=>k156 p8 hu
   let p17:=fun hu=>k223 p4 hu
   let p18:=fun hu=>k415 hu p7 p17 p12
   let p19:=nn (fun hu=>k55 p16 p18 hu)
   let p20:=fun hu=>k120 hu p19
   let p21:=fun hu=>k416 hu p20
   let p22:=nn (fun hu=>k12 p21 hu a5)
   k100 p15 p22
  have k654:c 55 = 1 → c 36 ≠ 1 → c 21 = 2 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k652 hu a3 a4
   let p1:=fun hu=>k222 hu a2
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k375 hu a0
   let p6:=nn (fun hu=>k83 p4 p5 hu)
   let p7:=fun hu=>k122 hu p6
   let p8:=fun hu=>k416 hu p7
   let p9:=fun hu=>k576 hu a4
   let p10:=fun hu=>k625 hu a3 p9
   let p11:=nn (fun hu=>k12 p8 hu p10)
   let p12:=fun hu=>k39 hu a2
   let p13:=fun hu=>k100 hu p11
   let p14:=fun hu=>k567 a0 p12 p0 hu a1 p13
   let p15:=fun hu=>k577 hu p14 p0 p12 a4
   let p16:=fun hu=>k260 a2 hu
   let p17:=nn (fun hu=>k48 hu p15 p16)
   let p18:=fun hu=>k291 p17 hu
   let p19:=nn (fun hu=>k402 p11 p18 hu p7)
   let p20:=fun hu=>k174 p19 hu
   let p21:=fun hu=>k113 hu p11
   let p22:=nn (fun hu=>k5 hu p21 p7)
   let p23:=fun hu=>k118 p22 hu
   let p24:=fun hu=>k311 hu a0
   let p25:=nn (fun hu=>k55 p23 p24 hu)
   let p26:=fun hu=>k272 hu p25
   k42 p3 p20 p26
  have k655:c 41 = 0 → c 55 ≠ 1 → c 10 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a2)
   let p2:=fun hu=>k192 p1 hu
   let p3:=nn (fun hu=>k571 a0 a1 hu a2)
   let p4:=fun hu=>k302 hu p3
   k51 a3 p2 p4
  have k656:c 1 ≠ 2 → c 55 ≠ 1 → c 6 ≠ 2 → c 46 ≠ 2 → c 21 = 2 → c 13 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k39 hu a4
   let p1:=fun hu=>k260 a4 hu
   let p2:=fun hu=>k416 hu a0
   let p3:=nn (fun hu=>k12 p2 hu a6)
   let p4:=fun hu=>k100 hu p3
   let p5:=fun hu=>k573 hu a3 a2 p0 p1 a5 p4
   let p6:=fun hu=>k266 a4 hu
   let p7:=nn (fun hu=>k98 hu p5 p6)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k113 hu p3
   let p10:=nn (fun hu=>k5 hu p9 a0)
   let p11:=fun hu=>k118 p10 hu
   let p12:=fun hu=>k590 hu p11 a1
   k14 p8 p12 a2
  have k657:c 36 = 2 → c 41 ≠ 0 → c 21 = 2 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k652 hu a3 a4
   let p1:=fun hu=>k222 hu a2
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k165 hu p2
   let p4:=fun hu=>k322 hu a3
   let p5:=fun hu=>k396 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=fun hu=>k632 hu a1 p7
   let p9:=fun hu=>k572 hu p3 p8
   let p10:=fun hu=>k223 p2 hu
   let p11:=fun hu=>k576 hu a4
   let p12:=fun hu=>k625 hu a3 p11
   let p13:=fun hu=>k624 hu a3 p11
   let p14:=nn (fun hu=>k653 a1 hu a2 p7 p0 p12 p13)
   let p15:=fun hu=>k161 hu p14
   let p16:=fun hu=>k415 hu p9 p10 p15
   let p17:=fun hu=>k64 hu a0
   let p18:=fun hu=>k654 hu p17 a2 a3 a4
   let p19:=nn (fun hu=>k656 hu p18 p15 p8 a2 p0 p12)
   let p20:=fun hu=>k120 p19 hu
   let p21:=nn (fun hu=>k55 hu p16 p20)
   let p22:=fun hu=>k156 hu p21
   let p23:=nn (fun hu=>k14 p22 hu p15)
   let p24:=fun hu=>k163 p23 hu
   let p25:=fun hu=>k266 a2 hu
   let p26:=nn (fun hu=>k98 hu p24 p25)
   let p27:=fun hu=>k279 hu p26
   let p28:=fun hu=>k278 hu p14
   let p29:=nn (fun hu=>k44 p27 hu p28)
   let p30:=fun hu=>k274 p29 hu
   let p31:=fun hu=>k363 hu p26
   let p32:=fun hu=>k388 hu
   let p33:=fun hu=>k310 p21 hu
   let p34:=nn (fun hu=>k91 p33 p18 hu)
   let p35:=fun hu=>k244 hu p34
   let p36:=nn (fun hu=>k33 p32 hu p35)
   let p37:=fun hu=>k241 p36 hu
   let p38:=nn (fun hu=>k76 p31 p37 hu)
   let p39:=fun hu=>k287 hu p38
   let p40:=nn (fun hu=>k45 hu p30 p39)
   let p41:=fun hu=>k282 p40 hu
   let p42:=fun hu=>k214 hu a3
   let p43:=fun hu=>k209 hu p29
   let p44:=nn (fun hu=>k27 p42 p43 hu)
   let p45:=fun hu=>k213 p44 hu
   let p46:=nn (fun hu=>k58 p41 hu p45)
   let p47:=fun hu=>k142 hu p46
   let p48:=fun hu=>k382 hu p34
   let p49:=fun hu=>k574 hu p48 p30 p31
   let p50:=fun hu=>k568 hu p48
   let p51:=nn (fun hu=>k85 p49 p50 hu)
   let p52:=fun hu=>k146 hu p51
   let p53:=nn (fun hu=>k10 hu p47 p52)
   let p54:=fun hu=>k315 hu a0
   let p55:=nn (fun hu=>k57 hu p11 p54)
   let p56:=fun hu=>k297 hu p55
   let p57:=fun hu=>k196 hu a0
   let p58:=nn (fun hu=>k575 p49 p50 p43 p30 hu p57 p17)
   let p59:=fun hu=>k302 hu p58
   let p60:=nn (fun hu=>k51 p56 hu p59)
   let p61:=fun hu=>k192 hu p60
   let p62:=nn (fun hu=>k22 hu p61 p57)
   k138 p53 p62
  have k658:c 55 ≠ 1 → c 41 ≠ 0 → c 21 = 2 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 hu a3
   let p1:=fun hu=>k657 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k322 hu a3
   let p5:=fun hu=>k396 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=fun hu=>k652 hu a3 a4
   let p9:=fun hu=>k576 hu a4
   let p10:=fun hu=>k625 hu a3 p9
   let p11:=fun hu=>k624 hu a3 p9
   let p12:=nn (fun hu=>k653 a1 hu a2 p7 p8 p10 p11)
   let p13:=fun hu=>k202 hu p12
   let p14:=nn (fun hu=>k22 hu p3 p13)
   let p15:=fun hu=>k138 hu p14
   let p16:=fun hu=>k161 hu p12
   let p17:=fun hu=>k632 hu a1 p7
   let p18:=nn (fun hu=>k656 hu a0 p16 p17 a2 p8 p10)
   let p19:=fun hu=>k222 hu a2
   let p20:=nn (fun hu=>k30 hu p8 p19)
   let p21:=fun hu=>k223 p20 hu
   let p22:=fun hu=>k165 hu p20
   let p23:=fun hu=>k69 a3 hu
   let p24:=nn (fun hu=>k474 p18 p21 p22 p11 p23 p1 p0 a1 hu p16)
   let p25:=fun hu=>k310 p24 hu
   let p26:=nn (fun hu=>k91 p25 a0 hu)
   let p27:=fun hu=>k382 hu p26
   let p28:=fun hu=>k156 hu p24
   let p29:=nn (fun hu=>k14 p28 hu p16)
   let p30:=fun hu=>k163 p29 hu
   let p31:=fun hu=>k266 a2 hu
   let p32:=nn (fun hu=>k98 hu p30 p31)
   let p33:=fun hu=>k279 hu p32
   let p34:=fun hu=>k278 hu p12
   let p35:=nn (fun hu=>k44 p33 hu p34)
   let p36:=fun hu=>k274 p35 hu
   let p37:=fun hu=>k363 hu p32
   let p38:=fun hu=>k574 hu p27 p36 p37
   let p39:=fun hu=>k568 hu p27
   let p40:=nn (fun hu=>k85 p38 p39 hu)
   let p41:=fun hu=>k146 hu p40
   let p42:=nn (fun hu=>k10 p15 hu p41)
   let p43:=fun hu=>k388 hu
   let p44:=fun hu=>k244 hu p26
   let p45:=nn (fun hu=>k33 p43 hu p44)
   let p46:=fun hu=>k241 p45 hu
   let p47:=nn (fun hu=>k76 p37 p46 hu)
   let p48:=fun hu=>k287 hu p47
   let p49:=nn (fun hu=>k45 hu p36 p48)
   let p50:=fun hu=>k282 p49 hu
   let p51:=fun hu=>k214 hu a3
   let p52:=fun hu=>k209 hu p35
   let p53:=nn (fun hu=>k27 p51 p52 hu)
   let p54:=fun hu=>k213 p53 hu
   let p55:=nn (fun hu=>k58 p50 hu p54)
   k142 p42 p55
  have k659:c 41 ≠ 0 → c 21 = 2 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k652 hu a2 a3
   let p1:=fun hu=>k222 hu a1
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k390 hu
   let p5:=nn (fun hu=>k658 hu a0 a1 a2 a3)
   let p6:=fun hu=>k375 hu p5
   let p7:=nn (fun hu=>k83 p4 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k416 hu p8
   let p10:=fun hu=>k576 hu a3
   let p11:=fun hu=>k625 hu a2 p10
   let p12:=nn (fun hu=>k12 p9 hu p11)
   let p13:=fun hu=>k113 hu p12
   let p14:=nn (fun hu=>k5 hu p13 p8)
   let p15:=fun hu=>k115 p14 hu
   let p16:=fun hu=>k172 hu a1
   let p17:=nn (fun hu=>k19 p15 hu p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k118 p14 hu
   let p20:=fun hu=>k311 hu p5
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k272 hu p21
   k42 p3 p18 p22
  have k660:c 55 = 1 → c 23 ≠ 0 → c 8 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k375 hu a0
   let p2:=nn (fun hu=>k83 p0 p1 hu)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k416 hu p3
   let p5:=nn (fun hu=>k12 p4 hu a3)
   let p6:=fun hu=>k113 hu p5
   let p7:=nn (fun hu=>k5 hu p6 p3)
   let p8:=fun hu=>k115 p7 hu
   let p9:=nn (fun hu=>k19 p8 hu a2)
   let p10:=fun hu=>k174 p9 hu
   let p11:=fun hu=>k118 p7 hu
   let p12:=fun hu=>k311 hu a0
   let p13:=nn (fun hu=>k55 p11 p12 hu)
   let p14:=fun hu=>k272 hu p13
   k42 a1 p10 p14
  have k661:c 21 = 2 → c 39 = 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k659 hu a0 a1 a2)
   let p1:=fun hu=>k652 hu a1 a2
   let p2:=fun hu=>k222 hu a0
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k223 p3 hu
   let p5:=fun hu=>k172 hu a0
   let p6:=fun hu=>k576 hu a2
   let p7:=fun hu=>k625 hu a1 p6
   let p8:=fun hu=>k660 hu p4 p5 p7
   let p9:=fun hu=>k343 hu a1
   let p10:=fun hu=>k276 hu p0
   let p11:=fun hu=>k354 p0 hu
   let p12:=nn (fun hu=>k603 a1 p11 hu)
   let p13:=fun hu=>k210 p12 hu
   let p14:=nn (fun hu=>k44 p10 hu p13)
   let p15:=fun hu=>k274 p14 hu
   let p16:=fun hu=>k280 p14 hu
   let p17:=fun hu=>k266 a0 hu
   let p18:=nn (fun hu=>k98 hu p16 p17)
   let p19:=fun hu=>k383 hu p18
   let p20:=nn (fun hu=>k91 p19 p8 hu)
   let p21:=fun hu=>k382 hu p20
   let p22:=fun hu=>k363 hu p18
   let p23:=fun hu=>k574 hu p21 p15 p22
   let p24:=fun hu=>k568 hu p21
   let p25:=nn (fun hu=>k85 p23 p24 hu)
   let p26:=fun hu=>k290 hu p25
   let p27:=nn (fun hu=>k45 hu p15 p26)
   let p28:=fun hu=>k282 p27 hu
   let p29:=fun hu=>k213 p12 hu
   let p30:=nn (fun hu=>k58 p28 hu p29)
   let p31:=fun hu=>k320 p30 hu
   let p32:=nn (fun hu=>k67 p9 p31 hu)
   let p33:=fun hu=>k199 hu p32
   let p34:=nn (fun hu=>k655 p0 p8 p33 hu)
   let p35:=fun hu=>k297 p34 hu
   let p36:=nn (fun hu=>k57 p35 p6 hu)
   let p37:=fun hu=>k329 hu a1
   let p38:=fun hu=>k200 hu p0
   let p39:=nn (fun hu=>k22 p38 hu p33)
   let p40:=fun hu=>k195 p39 hu
   let p41:=nn (fun hu=>k61 p37 p40 hu)
   k315 p36 p41
  have k662:c 41 = 0 → c 60 = 0 → c 32 ≠ 1 → c 55 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k343 hu a4
   let p1:=fun hu=>k276 hu a0
   let p2:=fun hu=>k354 a0 hu
   let p3:=nn (fun hu=>k603 a4 p2 hu)
   let p4:=fun hu=>k210 p3 hu
   let p5:=nn (fun hu=>k44 p1 hu p4)
   let p6:=fun hu=>k274 p5 hu
   let p7:=fun hu=>k363 hu a1
   let p8:=fun hu=>k388 hu
   let p9:=fun hu=>k383 hu a1
   let p10:=nn (fun hu=>k91 p9 a3 hu)
   let p11:=fun hu=>k244 hu p10
   let p12:=nn (fun hu=>k33 p8 hu p11)
   let p13:=fun hu=>k241 p12 hu
   let p14:=nn (fun hu=>k76 p7 p13 hu)
   let p15:=fun hu=>k287 hu p14
   let p16:=nn (fun hu=>k45 hu p6 p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k213 p3 hu
   let p19:=nn (fun hu=>k58 p17 hu p18)
   let p20:=fun hu=>k320 p19 hu
   let p21:=nn (fun hu=>k67 p0 p20 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=nn (fun hu=>k655 a0 a3 p22 hu)
   let p24:=fun hu=>k297 p23 hu
   let p25:=nn (fun hu=>k57 p24 a2 hu)
   let p26:=fun hu=>k329 hu a4
   let p27:=fun hu=>k200 hu a0
   let p28:=nn (fun hu=>k22 p27 hu p22)
   let p29:=fun hu=>k195 p28 hu
   let p30:=nn (fun hu=>k61 p26 p29 hu)
   k315 p25 p30
  have k663:c 24 = 1 → c 28 ≠ 0 → c 10 ≠ 2 → c 57 ≠ 2 → c 25 ≠ 2 → c 49 ≠ 2 → c 43 ≠ 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a4)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k209 hu a0
   let p4:=nn (fun hu=>k27 a7 p3 hu)
   let p5:=fun hu=>k213 p4 hu
   let p6:=nn (fun hu=>k58 p2 hu p5)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k574 hu a5 p0 a6
   let p9:=fun hu=>k568 hu a5
   let p10:=nn (fun hu=>k85 p8 p9 hu)
   let p11:=fun hu=>k146 hu p10
   let p12:=nn (fun hu=>k10 hu p7 p11)
   let p13:=nn (fun hu=>k623 a6 p0 hu a5 p9 a3)
   let p14:=fun hu=>k302 hu p13
   let p15:=nn (fun hu=>k51 a1 hu p14)
   let p16:=fun hu=>k192 hu p15
   let p17:=nn (fun hu=>k22 hu p16 a2)
   k138 p12 p17
  have k664:c 24 = 2 → c 2 ≠ 1 → c 6 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=fun hu=>k599 hu a1 a2 p0
   let p2:=fun hu=>k210 hu a0
   k603 a3 p1 p2
  have k665:c 28 = 0 → c 10 ≠ 2 → c 32 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k297 a0 hu
   let p4:=nn (fun hu=>k57 p3 a2 hu)
   let p5:=fun hu=>k315 p4 hu
   k61 a3 p2 p5
  have k666:c 13 = 0 → c 32 ≠ 1 → c 55 ≠ 1 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k535 a1 hu
   let p4:=nn (fun hu=>k98 hu p2 p3)
   let p5:=fun hu=>k279 hu p4
   let p6:=fun hu=>k165 hu a0
   let p7:=fun hu=>k662 hu p4 a1 a2 a4
   let p8:=fun hu=>k322 hu a4
   let p9:=fun hu=>k396 hu
   let p10:=nn (fun hu=>k59 p8 p9 hu)
   let p11:=fun hu=>k326 p10 hu
   let p12:=fun hu=>k632 hu p7 p11
   let p13:=fun hu=>k572 hu p6 p12
   let p14:=fun hu=>k162 hu p4
   let p15:=fun hu=>k664 hu p13 p14 a4
   let p16:=nn (fun hu=>k44 p5 hu p15)
   let p17:=fun hu=>k274 p16 hu
   let p18:=fun hu=>k363 hu p4
   let p19:=fun hu=>k388 hu
   let p20:=fun hu=>k383 hu p4
   let p21:=nn (fun hu=>k91 p20 a2 hu)
   let p22:=fun hu=>k244 hu p21
   let p23:=nn (fun hu=>k33 p19 hu p22)
   let p24:=fun hu=>k241 p23 hu
   let p25:=nn (fun hu=>k76 p18 p24 hu)
   let p26:=fun hu=>k287 hu p25
   let p27:=nn (fun hu=>k45 hu p17 p26)
   let p28:=fun hu=>k282 p27 hu
   let p29:=fun hu=>k214 hu a4
   let p30:=fun hu=>k209 hu p16
   let p31:=nn (fun hu=>k27 p29 p30 hu)
   let p32:=fun hu=>k213 p31 hu
   let p33:=nn (fun hu=>k58 p28 hu p32)
   let p34:=fun hu=>k142 hu p33
   let p35:=fun hu=>k382 hu p21
   let p36:=fun hu=>k574 hu p35 p17 p18
   let p37:=fun hu=>k568 hu p35
   let p38:=nn (fun hu=>k85 p36 p37 hu)
   let p39:=fun hu=>k146 hu p38
   let p40:=nn (fun hu=>k10 hu p34 p39)
   let p41:=fun hu=>k138 p40 hu
   let p42:=fun hu=>k277 p16 hu
   let p43:=nn (fun hu=>k72 p7 p42 hu)
   let p44:=fun hu=>k202 hu p43
   let p45:=nn (fun hu=>k22 p41 hu p44)
   let p46:=fun hu=>k329 hu a4
   let p47:=fun hu=>k665 hu p44 a1 p46
   let p48:=nn (fun hu=>k565 p37 p36 p34 hu)
   let p49:=fun hu=>k302 hu p48
   let p50:=nn (fun hu=>k51 p47 hu p49)
   k192 p45 p50
  have k667:c 15 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k32 a0 hu a1)
   k391 p0
  have k668:c 16 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k33 hu a0 a1)
   k388 p0
  have k669:c 29 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k53 a0 hu a1)
   k394 p0
  have k670:c 34 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k59 a0 hu a1)
   k396 p0
  have k671:c 44 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k77 hu a0 a1)
   k389 p0
  have k672:c 48 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k83 hu a0 a1)
   k390 p0
  have k673:c 58 ≠ 0 → c 58 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k95 a0 hu a1)
   k400 p0
  have k674:c 60 ≠ 0 → c 60 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k98 a0 a1 hu)
   k536 p0
  have k675:c 13 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → c 32 ≠ 1 → c 55 = 1 → c 36 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu a4
   let p1:=nn (fun hu=>k672 p0 hu)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k601 hu a2 a1 a3
   let p4:=nn (fun hu=>k61 p3 a5 hu)
   let p5:=fun hu=>k315 hu p4
   let p6:=nn (fun hu=>k57 hu a3 p5)
   let p7:=fun hu=>k316 p6 hu
   let p8:=fun hu=>k416 hu p2
   let p9:=nn (fun hu=>k12 p8 hu a1)
   let p10:=fun hu=>k100 hu p9
   let p11:=fun hu=>k567 a4 a6 a0 hu a5 p10
   let p12:=nn (fun hu=>k96 p7 hu p11)
   let p13:=fun hu=>k295 hu p12
   let p14:=nn (fun hu=>k471 a1 p2 hu p13 a2)
   let p15:=fun hu=>k20 p14 hu
   let p16:=nn (fun hu=>k660 a4 hu p15 a1)
   let p17:=fun hu=>k223 hu p16
   let p18:=fun hu=>k171 p14 hu
   let p19:=nn (fun hu=>k37 a6 p18 hu)
   let p20:=fun hu=>k222 hu p19
   k30 p17 a0 p20
  have k676:c 13 ≠ 1 → c 27 ≠ 2 → c 55 = 1 → c 21 ≠ 0 → c 32 = 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k576 a4 hu)
   let p1:=fun hu=>k229 hu p0
   let p2:=nn (fun hu=>k30 hu a0 p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k317 a4 hu
   let p5:=fun hu=>k109 hu a4
   let p6:=fun hu=>k567 a2 a3 a0 hu a5 p5
   let p7:=nn (fun hu=>k96 hu p4 p6)
   let p8:=fun hu=>k340 hu p7
   let p9:=fun hu=>k339 hu p0
   let p10:=nn (fun hu=>k65 p8 hu p9)
   let p11:=fun hu=>k262 hu p10
   let p12:=nn (fun hu=>k37 a3 p11 hu)
   let p13:=fun hu=>k172 hu p12
   let p14:=fun hu=>k375 hu a2
   let p15:=nn (fun hu=>k672 p14 hu)
   let p16:=fun hu=>k122 hu p15
   let p17:=fun hu=>k416 hu p16
   let p18:=fun hu=>k260 p12 hu
   let p19:=fun hu=>k408 hu p5 p17 p18
   let p20:=fun hu=>k566 hu p13 p19 p17
   let p21:=nn (fun hu=>k5 hu p20 p16)
   let p22:=fun hu=>k115 p21 hu
   let p23:=nn (fun hu=>k19 p22 hu p13)
   let p24:=fun hu=>k174 p23 hu
   let p25:=fun hu=>k118 p21 hu
   let p26:=fun hu=>k311 hu a2
   let p27:=nn (fun hu=>k55 p25 p26 hu)
   let p28:=fun hu=>k272 hu p27
   k42 p3 p24 p28
  have k677:c 13 = 1 → c 55 = 1 → c 2 ≠ 1 → c 21 ≠ 0 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k109 hu a4
   let p4:=fun hu=>k375 hu a1
   let p5:=nn (fun hu=>k672 p4 hu)
   let p6:=fun hu=>k122 hu p5
   let p7:=fun hu=>k416 hu p6
   let p8:=fun hu=>k260 p1 hu
   let p9:=fun hu=>k408 hu p3 p7 p8
   let p10:=fun hu=>k566 hu p2 p9 p7
   let p11:=nn (fun hu=>k5 hu p10 p6)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k311 hu a1
   let p14:=nn (fun hu=>k576 a4 hu)
   let p15:=fun hu=>k239 hu p14
   let p16:=nn (fun hu=>k667 hu p15)
   let p17:=fun hu=>k236 p16 hu
   let p18:=nn (fun hu=>k485 a0 hu a2 p17)
   let p19:=fun hu=>k272 p18 hu
   k55 p12 p13 p19
  have k678:c 55 = 1 → c 2 ≠ 1 → c 21 ≠ 0 → c 32 = 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k677 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k576 a3 hu)
   let p2:=fun hu=>k229 hu p1
   let p3:=nn (fun hu=>k30 hu p0 p2)
   let p4:=fun hu=>k223 p3 hu
   let p5:=nn (fun hu=>k676 p0 hu a0 a2 a3 a4)
   let p6:=fun hu=>k178 hu p5
   let p7:=fun hu=>k152 hu p5
   k660 a0 p4 p6 p7
  have k679:c 41 = 0 → c 10 ≠ 2 → c 55 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k655 a0 a2 a1 hu)
   let p1:=fun hu=>k182 hu p0
   let p2:=fun hu=>k187 hu a3
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k239 hu a3
   let p5:=nn (fun hu=>k667 hu p4)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k571 a0 a2 hu a1)
   let p8:=fun hu=>k247 hu p7
   let p9:=nn (fun hu=>k34 p6 hu p8)
   k180 p3 p9
  have k680:c 51 = 2 → c 32 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k576 a1 hu)
   let p1:=fun hu=>k239 hu p0
   let p2:=nn (fun hu=>k667 hu p1)
   let p3:=fun hu=>k233 p2 hu
   let p4:=fun hu=>k298 hu a1
   let p5:=fun hu=>k302 hu a0
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k182 hu p6
   let p8:=fun hu=>k187 hu p0
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k180 p9 hu
   let p11:=fun hu=>k247 hu a0
   k34 p3 p10 p11
  have k681:c 10 = 1 → c 41 ≠ 0 → c 49 ≠ 2 → c 60 = 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu a3
   let p1:=fun hu=>k201 a0 hu
   let p2:=nn (fun hu=>k72 a1 p1 hu)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k44 p0 hu p3)
   let p5:=fun hu=>k568 hu a2
   let p6:=fun hu=>k139 hu a0
   let p7:=nn (fun hu=>k565 p5 hu p6 a4)
   let p8:=fun hu=>k363 hu a3
   let p9:=nn (fun hu=>k574 p7 a2 hu p8)
   k274 p4 p9
  have k682:c 7 = 2 → c 2 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k18 hu a0
   let p1:=fun hu=>k572 hu p0 a2
   let p2:=fun hu=>k128 hu a0
   k7 a1 p1 p2
  have k683:c 41 = 2 → c 31 ≠ 2 → c 24 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k279 p1 hu
   let p3:=nn (fun hu=>k674 p2 hu)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k161 hu a0
   let p6:=nn (fun hu=>k14 hu p4 p5)
   let p7:=fun hu=>k156 p6 hu
   let p8:=nn (fun hu=>k55 p7 hu a1)
   let p9:=fun hu=>k123 hu p6
   let p10:=fun hu=>k353 a0 hu
   let p11:=fun hu=>k682 hu p9 p10
   let p12:=fun hu=>k239 hu a3
   let p13:=nn (fun hu=>k667 hu p12)
   let p14:=fun hu=>k236 p13 hu
   let p15:=fun hu=>k409 hu p11 p14
   let p16:=fun hu=>k229 hu a3
   let p17:=nn (fun hu=>k30 hu p15 p16)
   let p18:=fun hu=>k223 p17 hu
   let p19:=nn (fun hu=>k415 p8 hu p18 p5)
   let p20:=fun hu=>k165 hu p17
   k572 p19 p20 p10
  have k684:c 55 = 2 → c 24 ≠ 1 → c 10 ≠ 2 → c 32 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k92 hu a0
   let p1:=nn (fun hu=>k576 a3 hu)
   let p2:=fun hu=>k679 hu a2 p0 p1
   let p3:=fun hu=>k312 hu a0
   let p4:=fun hu=>k683 hu p3 a1 p1
   let p5:=nn (fun hu=>k72 p2 hu p4)
   let p6:=fun hu=>k355 p5 hu
   let p7:=fun hu=>k201 hu p5
   let p8:=nn (fun hu=>k22 hu p7 a2)
   let p9:=fun hu=>k191 p8 hu
   let p10:=fun hu=>k538 p9 p0 hu p5 a3
   let p11:=nn (fun hu=>k81 hu p6 p10)
   let p12:=fun hu=>k352 p5 hu
   let p13:=fun hu=>k632 hu p2 p10
   let p14:=nn (fun hu=>k79 hu p12 p13)
   let p15:=fun hu=>k132 hu p14
   let p16:=fun hu=>k682 hu p15 p13
   let p17:=fun hu=>k239 hu p1
   let p18:=nn (fun hu=>k667 hu p17)
   let p19:=fun hu=>k236 p18 hu
   let p20:=fun hu=>k409 hu p16 p19
   let p21:=fun hu=>k229 hu p1
   let p22:=nn (fun hu=>k30 hu p20 p21)
   let p23:=fun hu=>k165 hu p22
   let p24:=fun hu=>k572 hu p23 p13
   let p25:=nn (fun hu=>k599 p11 p24 hu p4)
   let p26:=fun hu=>k156 p25 hu
   let p27:=fun hu=>k223 p22 hu
   let p28:=fun hu=>k16 p25 hu
   let p29:=fun hu=>k415 hu p24 p27 p28
   k55 p26 p29 p3
  have k685:c 32 = 1 → c 46 ≠ 2 → c 60 = 1 → c 6 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k576 a0 hu)
   let p1:=fun hu=>k229 hu p0
   let p2:=nn (fun hu=>k30 hu a4 p1)
   let p3:=fun hu=>k220 p2 hu
   let p4:=fun hu=>k265 hu a2
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k109 hu a0
   let p7:=nn (fun hu=>k573 a2 a1 a3 p3 hu a4 p6)
   k260 p5 p7
  have k686:c 57 = 2 → c 32 ≠ 1 → c 37 ≠ 1 → c 39 ≠ 2 → c 12 ≠ 0 → c 55 ≠ 1 → c 21 ≠ 1 → c 24 ≠ 1 → c 10 ≠ 1 → c 46 ≠ 2 → c 41 ≠ 0 → c 31 ≠ 0 → c 6 ≠ 2 → c 2 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=fun hu=>k516 hu a9 a10
   let p1:=fun hu=>k229 hu a0
   let p2:=nn (fun hu=>k30 hu a14 p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k415 hu a13 p3 a12
   let p5:=nn (fun hu=>k55 a11 p4 hu)
   let p6:=fun hu=>k120 hu p5
   let p7:=fun hu=>k220 p2 hu
   let p8:=nn (fun hu=>k37 p7 a6 hu)
   let p9:=nn (fun hu=>k656 p6 a5 a12 a9 p8 a14 hu)
   let p10:=fun hu=>k625 p9 hu a1
   let p11:=nn (fun hu=>k627 hu p0 p10 a4)
   let p12:=fun hu=>k210 p11 hu
   let p13:=nn (fun hu=>k44 hu a7 p12)
   let p14:=nn (fun hu=>k68 p10 hu a3)
   let p15:=fun hu=>k330 hu p14
   let p16:=fun hu=>k492 hu a1 p9
   let p17:=nn (fun hu=>k61 hu p15 p16)
   let p18:=fun hu=>k194 hu p17
   let p19:=nn (fun hu=>k22 p18 a8 hu)
   let p20:=fun hu=>k199 p19 hu
   let p21:=fun hu=>k140 hu p19
   let p22:=nn (fun hu=>k426 p13 p20 p10 a10 p18 p21 hu p0 p12)
   let p23:=nn (fun hu=>k488 p22 p21 a8 hu)
   let p24:=fun hu=>k182 hu p23
   let p25:=fun hu=>k339 hu a0
   let p26:=nn (fun hu=>k65 hu a2 p25)
   let p27:=fun hu=>k340 p26 hu
   let p28:=fun hu=>k313 hu p17
   let p29:=nn (fun hu=>k57 p28 a1 hu)
   let p30:=fun hu=>k318 p29 hu
   let p31:=nn (fun hu=>k96 p27 hu p30)
   let p32:=fun hu=>k189 hu p31
   let p33:=fun hu=>k187 hu a0
   k21 p24 p32 p33
  have k687:c 13 = 0 → c 57 ≠ 2 → c 32 ≠ 1 → c 39 ≠ 2 → c 47 ≠ 2 → c 55 ≠ 1 → c 21 ≠ 1 → c 46 = 0 → c 41 ≠ 0 → c 13 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k72 a8 hu a10)
   let p1:=fun hu=>k277 hu p0
   let p2:=fun hu=>k220 a0 hu
   let p3:=nn (fun hu=>k37 p2 a6 hu)
   let p4:=fun hu=>k661 p3 hu a1
   let p5:=fun hu=>k223 a0 hu
   let p6:=fun hu=>k609 hu a9 p5 p2 a5 a1
   let p7:=nn (fun hu=>k653 a8 a10 p3 a4 a9 hu p6)
   let p8:=fun hu=>k492 hu a2 p7
   let p9:=nn (fun hu=>k649 p1 a7 p4 p8 hu a1)
   let p10:=nn (fun hu=>k68 p4 hu a3)
   let p11:=fun hu=>k330 hu p10
   let p12:=nn (fun hu=>k61 hu p11 p8)
   let p13:=fun hu=>k194 hu p12
   let p14:=fun hu=>k201 hu p0
   let p15:=nn (fun hu=>k22 p13 p14 hu)
   let p16:=fun hu=>k140 hu p15
   let p17:=nn (fun hu=>k488 p9 p16 p14 hu)
   let p18:=fun hu=>k366 hu p9
   let p19:=nn (fun hu=>k671 p18 hu)
   let p20:=fun hu=>k369 p19 hu
   k519 p17 p20 a1
  have k688:c 6 = 0 → c 52 ≠ 0 → c 2 ≠ 1 → c 13 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k159 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a4)
   let p2:=fun hu=>k277 hu p1
   let p3:=fun hu=>k123 hu a0
   let p4:=nn (fun hu=>k7 p3 a2 hu)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k16 a0 hu
   let p7:=nn (fun hu=>k457 p1 p5 a3 hu p6)
   let p8:=fun hu=>k162 a0 hu
   let p9:=nn (fun hu=>k674 p8 hu)
   let p10:=fun hu=>k265 hu p9
   let p11:=fun hu=>k134 p4 hu
   let p12:=fun hu=>k685 hu p11 p9 p6 a3
   let p13:=fun hu=>k304 hu p7
   let p14:=nn (fun hu=>k669 p13 hu)
   let p15:=fun hu=>k307 p14 hu
   let p16:=nn (fun hu=>k88 a1 hu p15)
   let p17:=fun hu=>k336 hu p16
   let p18:=nn (fun hu=>k592 p0 hu p11 a4)
   let p19:=fun hu=>k325 hu p18
   let p20:=nn (fun hu=>k670 p19 hu)
   let p21:=fun hu=>k323 p20 hu
   let p22:=fun hu=>k217 hu p18
   let p23:=fun hu=>k384 hu p9
   let p24:=fun hu=>k201 hu p1
   let p25:=fun hu=>k156 a0 hu
   let p26:=fun hu=>k686 hu p12 p17 p21 p22 p23 p10 p2 p24 p11 p0 p25 p6 a2 a3
   let p27:=fun hu=>k516 hu p11 p0
   let p28:=fun hu=>k687 hu p26 p12 p21 p27 p23 p10 p7 p0 a3 a4
   let p29:=nn (fun hu=>k30 p28 a3 hu)
   let p30:=fun hu=>k222 p29 hu
   let p31:=nn (fun hu=>k37 hu p10 p30)
   let p32:=fun hu=>k258 p31 hu
   let p33:=fun hu=>k261 p31 hu
   let p34:=nn (fun hu=>k65 p33 p17 hu)
   let p35:=fun hu=>k342 p34 hu
   let p36:=fun hu=>k507 hu p32 p12 p35
   let p37:=fun hu=>k170 hu p31
   let p38:=fun hu=>k626 hu p36 p32 p37 p12
   let p39:=fun hu=>k630 hu p36 p31 p12
   let p40:=nn (fun hu=>k649 p2 p7 p38 p39 hu p26)
   let p41:=nn (fun hu=>k68 p38 hu p21)
   let p42:=fun hu=>k330 hu p41
   let p43:=fun hu=>k366 hu p40
   let p44:=nn (fun hu=>k671 p43 hu)
   let p45:=fun hu=>k369 p44 hu
   let p46:=fun hu=>k519 hu p45 p26
   let p47:=nn (fun hu=>k629 p39 hu p42 p46 p12)
   let p48:=fun hu=>k140 hu p47
   k488 p40 p48 p24 p46
  have k689:c 55 = 1 → c 10 ≠ 0 → c 39 ≠ 0 → c 60 = 0 → c 57 ≠ 2 → c 32 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k642 a1 a2 a0 a3 hu a4)
   let p1:=fun hu=>k492 p0 a5 hu
   let p2:=fun hu=>k64 hu p0
   let p3:=fun hu=>k264 hu a3
   let p4:=nn (fun hu=>k675 a6 p1 hu a5 a0 p2 p3)
   let p5:=fun hu=>k315 hu p0
   let p6:=nn (fun hu=>k57 hu a5 p5)
   k108 p4 p6
  have k690:c 24 = 2 → c 26 ≠ 1 → c 60 = 0 → c 41 ≠ 1 → c 2 ≠ 1 → c 57 ≠ 2 → c 32 ≠ 1 → c 6 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k72 hu a3 p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k599 hu a4 a7 p0
   let p4:=fun hu=>k210 hu a0
   let p5:=fun hu=>k603 hu p3 p4
   let p6:=fun hu=>k689 hu p2 p5 a2 a5 a6 a8
   let p7:=fun hu=>k618 hu p3 p0
   let p8:=nn (fun hu=>k646 p7 a2 p5 p6 hu a5)
   let p9:=fun hu=>k196 hu p8
   let p10:=nn (fun hu=>k655 p1 p6 p9 hu)
   let p11:=fun hu=>k63 hu p8
   k665 p10 p9 a6 p11
  have k691:c 41 = 0 → c 36 ≠ 0 → c 55 ≠ 1 → c 60 = 0 → c 57 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k383 hu a3
   let p1:=nn (fun hu=>k91 p0 a2 hu)
   let p2:=fun hu=>k264 hu a3
   let p3:=fun hu=>k159 hu a0
   let p4:=fun hu=>k73 a0 hu
   let p5:=fun hu=>k584 hu p1 p2 p3 p4 a4
   let p6:=fun hu=>k662 a0 a3 a5 a2 hu
   let p7:=nn (fun hu=>k585 hu a1 p5 p6)
   let p8:=fun hu=>k196 hu p7
   let p9:=nn (fun hu=>k655 a0 a2 p8 hu)
   k665 p9 p8 a5 a1
  have k692:c 55 ≠ 1 → c 26 ≠ 1 → c 6 = 1 → c 57 ≠ 2 → c 32 ≠ 1 → c 6 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k590 a2 hu a0)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k163 a2 hu
   let p3:=nn (fun hu=>k674 hu p2)
   let p4:=fun hu=>k264 hu p3
   let p5:=fun hu=>k609 hu a6 p1 p4 a0 a3
   let p6:=fun hu=>k160 a2 hu
   let p7:=fun hu=>k608 p5 a1 a5 hu p6 p1 p4 a0 a3
   let p8:=fun hu=>k691 hu p7 a0 p3 a3 a4
   let p9:=nn (fun hu=>k72 p8 p6 hu)
   let p10:=fun hu=>k202 hu p9
   let p11:=fun hu=>k665 hu p10 a4 p7
   let p12:=fun hu=>k279 hu p3
   let p13:=fun hu=>k124 hu a2
   let p14:=fun hu=>k690 hu a1 p3 p6 p13 a3 a4 a5 a6
   let p15:=nn (fun hu=>k44 p12 hu p14)
   let p16:=fun hu=>k310 p0 hu
   let p17:=nn (fun hu=>k91 p16 a0 hu)
   let p18:=fun hu=>k382 hu p17
   let p19:=fun hu=>k274 p15 hu
   let p20:=fun hu=>k363 hu p3
   let p21:=fun hu=>k574 hu p18 p19 p20
   let p22:=fun hu=>k568 hu p18
   let p23:=nn (fun hu=>k589 p15 a0 p21 p19 hu p22 a3)
   let p24:=fun hu=>k302 hu p23
   let p25:=nn (fun hu=>k51 p11 hu p24)
   let p26:=fun hu=>k192 hu p25
   let p27:=nn (fun hu=>k22 hu p26 p10)
   let p28:=fun hu=>k197 p27 hu
   let p29:=nn (fun hu=>k85 p21 p22 hu)
   let p30:=fun hu=>k290 hu p29
   let p31:=nn (fun hu=>k663 p15 p11 p10 a3 p30 p18 p20 hu)
   let p32:=fun hu=>k214 p31 hu
   let p33:=fun hu=>k583 a1 p1 hu p17 p4
   let p34:=nn (fun hu=>k585 hu p7 p33 p32)
   let p35:=fun hu=>k331 p34 hu
   let p36:=nn (fun hu=>k68 p32 hu p35)
   let p37:=fun hu=>k344 hu p36
   let p38:=nn (fun hu=>k45 hu p19 p30)
   let p39:=fun hu=>k282 p38 hu
   let p40:=fun hu=>k138 hu p27
   let p41:=fun hu=>k146 hu p29
   let p42:=nn (fun hu=>k10 p40 hu p41)
   let p43:=fun hu=>k142 p42 hu
   let p44:=nn (fun hu=>k58 p39 p43 hu)
   let p45:=fun hu=>k321 p44 hu
   k67 p28 p37 p45
  have k693:c 36 = 2 → c 55 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k492 a0 a4 hu
   let p1:=fun hu=>k315 hu a0
   let p2:=nn (fun hu=>k57 hu a4 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k64 hu a0
   let p5:=nn (fun hu=>k675 hu p0 p3 a4 a1 p4 a2)
   let p6:=fun hu=>k228 p5 hu
   let p7:=nn (fun hu=>k93 hu p6 a3)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k196 hu a0
   let p10:=fun hu=>k63 hu a0
   let p11:=fun hu=>k665 hu p9 a4 p10
   let p12:=fun hu=>k511 hu p8 a3
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k183 hu p13
   let p15:=fun hu=>k316 p2 hu
   let p16:=fun hu=>k31 hu p5
   let p17:=fun hu=>k375 hu a1
   let p18:=nn (fun hu=>k672 p17 hu)
   let p19:=fun hu=>k122 hu p18
   let p20:=fun hu=>k416 hu p19
   let p21:=nn (fun hu=>k12 p20 hu p0)
   let p22:=fun hu=>k113 hu p21
   let p23:=nn (fun hu=>k5 hu p22 p19)
   let p24:=fun hu=>k115 p23 hu
   let p25:=fun hu=>k597 hu p0 p3 p16 p24 a2 a3
   let p26:=nn (fun hu=>k96 p15 p25 hu)
   let p27:=fun hu=>k190 hu p26
   k21 p8 p14 p27
  have k694:c 26 = 0 → c 21 = 1 → c 36 ≠ 2 → c 55 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k640 hu a1 a0 a4
   let p1:=fun hu=>k291 a0 hu
   k643 a3 a1 a2 p0 p1 a4
  have k695:c 41 ≠ 2 → c 36 ≠ 2 → c 55 = 1 → c 0 ≠ 2 → c 26 ≠ 0 → c 21 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k265 a5 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=nn (fun hu=>k643 a2 a5 a1 a0 hu a6)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k576 hu a6
   let p6:=fun hu=>k626 hu a3 a4 p4 p5
   let p7:=nn (fun hu=>k642 hu p6 a2 p1 a1 a6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k72 p8 hu a0)
   let p10:=fun hu=>k277 hu p9
   let p11:=nn (fun hu=>k44 p2 p10 hu)
   let p12:=fun hu=>k275 p11 hu
   let p13:=fun hu=>k363 hu p1
   let p14:=nn (fun hu=>k544 a2 hu p12 p13)
   let p15:=fun hu=>k23 p7 hu
   let p16:=fun hu=>k191 p7 hu
   let p17:=nn (fun hu=>k488 p14 hu p15 p16)
   let p18:=fun hu=>k243 hu a2
   let p19:=nn (fun hu=>k668 p18 hu)
   let p20:=fun hu=>k242 p19 hu
   let p21:=nn (fun hu=>k76 p13 hu p20)
   let p22:=fun hu=>k286 hu p21
   let p23:=nn (fun hu=>k45 hu p22 p12)
   let p24:=fun hu=>k282 p23 hu
   let p25:=fun hu=>k138 hu p7
   let p26:=fun hu=>k24 p7 hu
   let p27:=nn (fun hu=>k629 a1 p26 hu p16 p5)
   let p28:=fun hu=>k330 p27 hu
   let p29:=nn (fun hu=>k68 p6 p28 hu)
   let p30:=fun hu=>k345 hu p29
   let p31:=fun hu=>k403 hu p25 p15 p30
   let p32:=nn (fun hu=>k58 p24 p31 hu)
   k143 p17 p32
  have k696:c 39 ≠ 0 → c 12 ≠ 1 → c 10 ≠ 2 → c 36 ≠ 2 → c 55 = 1 → c 21 = 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k265 a5 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k243 hu a4
   let p4:=nn (fun hu=>k668 p3 hu)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k76 p2 hu p5)
   let p7:=fun hu=>k286 hu p6
   let p8:=fun hu=>k576 hu a6
   let p9:=fun hu=>k221 hu a5
   let p10:=nn (fun hu=>k689 a4 hu a0 p1 a6 p8 p9)
   let p11:=fun hu=>k191 p10 hu
   let p12:=nn (fun hu=>k629 a3 a2 hu p11 p8)
   let p13:=fun hu=>k330 p12 hu
   let p14:=nn (fun hu=>k68 a0 p13 hu)
   let p15:=fun hu=>k216 hu p14
   let p16:=fun hu=>k694 hu a5 a3 a4 a6
   let p17:=fun hu=>k259 a5 hu
   let p18:=nn (fun hu=>k48 p16 p17 hu)
   let p19:=fun hu=>k107 hu p18
   let p20:=nn (fun hu=>k695 hu a3 a4 p19 p16 a5 a6)
   let p21:=fun hu=>k356 p20 hu
   let p22:=nn (fun hu=>k627 p15 p21 a0 hu)
   let p23:=fun hu=>k211 p22 hu
   let p24:=fun hu=>k23 p10 hu
   let p25:=fun hu=>k345 hu p14
   let p26:=fun hu=>k404 hu p7 p23 p24 p25
   let p27:=fun hu=>k436 hu p5
   let p28:=fun hu=>k381 hu a4
   let p29:=nn (fun hu=>k84 p27 p28 hu)
   let p30:=fun hu=>k379 p29 hu
   let p31:=nn (fun hu=>k85 p26 hu p30)
   let p32:=fun hu=>k138 hu p10
   let p33:=fun hu=>k403 hu p32 p24 p25
   let p34:=nn (fun hu=>k58 p23 p33 hu)
   let p35:=fun hu=>k143 hu p34
   k488 p31 p35 p24 p11
  have k697:c 55 = 1 → c 26 ≠ 0 → c 21 = 1 → c 26 ≠ 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a2 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k576 hu a5
   let p4:=fun hu=>k693 hu a0 a4 a5 p3
   let p5:=nn (fun hu=>k48 a1 a3 hu)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k695 hu p4 a0 p6 a1 a2 a5)
   let p8:=fun hu=>k278 hu p7
   let p9:=nn (fun hu=>k44 p2 hu p8)
   let p10:=fun hu=>k209 hu p9
   let p11:=fun hu=>k202 hu p7
   let p12:=nn (fun hu=>k696 hu p10 p11 p4 a0 a2 a5)
   let p13:=fun hu=>k624 hu p12 p3
   let p14:=nn (fun hu=>k2 p13 hu p6)
   let p15:=fun hu=>k375 hu a0
   let p16:=nn (fun hu=>k672 p15 hu)
   let p17:=fun hu=>k122 hu p16
   let p18:=fun hu=>k416 hu p17
   let p19:=fun hu=>k625 hu p12 p3
   let p20:=nn (fun hu=>k12 p18 hu p19)
   k100 p14 p20
  have k698:c 39 ≠ 0 → c 36 ≠ 2 → c 6 ≠ 1 → c 55 ≠ 1 → c 60 = 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k646 hu a4 a0 a3 a1 a6)
   let p1:=fun hu=>k383 hu a4
   let p2:=nn (fun hu=>k91 p1 a3 hu)
   let p3:=fun hu=>k382 hu p2
   let p4:=fun hu=>k568 hu p3
   let p5:=nn (fun hu=>k649 hu p0 a0 a1 p4 a6)
   let p6:=fun hu=>k351 hu p0
   let p7:=fun hu=>k162 hu a4
   let p8:=nn (fun hu=>k14 p7 a2 hu)
   let p9:=fun hu=>k161 p8 hu
   let p10:=nn (fun hu=>k72 p6 hu p9)
   k277 p5 p10
  have k699:c 39 = 0 → c 41 ≠ 2 → c 55 ≠ 1 → c 26 ≠ 0 → c 21 = 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a4 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k662 hu p1 a5 a2 a0
   let p3:=nn (fun hu=>k72 p2 hu a1)
   let p4:=fun hu=>k355 p3 hu
   let p5:=fun hu=>k322 hu a0
   let p6:=nn (fun hu=>k670 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k81 hu p4 p7)
   let p9:=fun hu=>k259 a4 hu
   let p10:=nn (fun hu=>k48 a3 p9 hu)
   let p11:=fun hu=>k107 hu p10
   let p12:=nn (fun hu=>k626 a0 p11 a3 hu a5)
   let p13:=fun hu=>k173 p12 hu
   let p14:=fun hu=>k40 a4 hu
   let p15:=fun hu=>k666 hu a5 a2 p14 a0
   let p16:=fun hu=>k221 hu a4
   let p17:=nn (fun hu=>k30 p15 p16 hu)
   let p18:=fun hu=>k225 p17 hu
   let p19:=nn (fun hu=>k42 p13 hu p18)
   let p20:=fun hu=>k130 hu p19
   let p21:=fun hu=>k162 hu p1
   k599 p8 p20 p21 a1
  have k700:c 26 ≠ 0 → c 21 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k259 a1 hu
   let p4:=fun hu=>k697 hu a0 a1 p3 a2 a3
   let p5:=fun hu=>k576 hu a3
   let p6:=fun hu=>k221 hu a1
   let p7:=fun hu=>k692 p4 p3 hu a3 p5 p2 p6
   let p8:=nn (fun hu=>k14 p2 p7 hu)
   let p9:=fun hu=>k161 p8 hu
   let p10:=fun hu=>k699 hu p9 p4 a0 a1 p5
   let p11:=nn (fun hu=>k698 p10 hu p7 p4 p1 a2 a3)
   let p12:=fun hu=>k63 hu p11
   let p13:=fun hu=>k691 hu p12 p4 p1 a3 p5
   let p14:=nn (fun hu=>k72 p13 hu p9)
   let p15:=fun hu=>k201 hu p14
   let p16:=fun hu=>k196 hu p11
   let p17:=nn (fun hu=>k22 hu p15 p16)
   let p18:=fun hu=>k138 hu p17
   let p19:=fun hu=>k331 p11 hu
   let p20:=nn (fun hu=>k68 p10 hu p19)
   let p21:=fun hu=>k215 hu p20
   let p22:=fun hu=>k279 hu p1
   let p23:=fun hu=>k277 hu p14
   let p24:=nn (fun hu=>k44 p22 p23 hu)
   let p25:=fun hu=>k210 hu p24
   let p26:=nn (fun hu=>k27 hu p21 p25)
   let p27:=fun hu=>k211 p26 hu
   let p28:=fun hu=>k197 p17 hu
   let p29:=fun hu=>k344 hu p20
   let p30:=nn (fun hu=>k67 p28 p29 hu)
   let p31:=fun hu=>k321 hu p30
   let p32:=nn (fun hu=>k58 p27 hu p31)
   let p33:=fun hu=>k142 hu p32
   let p34:=nn (fun hu=>k10 p18 p33 hu)
   let p35:=fun hu=>k383 hu p1
   let p36:=nn (fun hu=>k91 p35 p4 hu)
   let p37:=fun hu=>k382 hu p36
   let p38:=fun hu=>k283 hu p32
   let p39:=fun hu=>k363 hu p1
   let p40:=fun hu=>k574 hu p37 p38 p39
   let p41:=fun hu=>k568 hu p37
   let p42:=nn (fun hu=>k85 p40 p41 hu)
   k146 p34 p42
  have k701:c 39 ≠ 0 → c 55 ≠ 1 → c 21 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k259 a2 hu
   let p1:=fun hu=>k576 hu a4
   let p2:=fun hu=>k265 a2 hu
   let p3:=nn (fun hu=>k674 hu p2)
   let p4:=fun hu=>k162 hu p3
   let p5:=fun hu=>k221 hu a2
   let p6:=fun hu=>k692 a1 p0 hu a4 p1 p4 p5
   let p7:=nn (fun hu=>k698 a0 hu p6 a1 p3 a3 a4)
   let p8:=fun hu=>k63 hu p7
   let p9:=fun hu=>k691 hu p8 a1 p3 a4 p1
   let p10:=nn (fun hu=>k700 hu a2 a3 a4)
   let p11:=fun hu=>k640 hu a2 p10 a4
   let p12:=nn (fun hu=>k72 p9 hu p11)
   let p13:=fun hu=>k201 hu p12
   let p14:=fun hu=>k196 hu p7
   let p15:=nn (fun hu=>k22 hu p13 p14)
   let p16:=fun hu=>k138 hu p15
   let p17:=fun hu=>k331 p7 hu
   let p18:=nn (fun hu=>k68 a0 hu p17)
   let p19:=fun hu=>k215 hu p18
   let p20:=fun hu=>k279 hu p3
   let p21:=fun hu=>k277 hu p12
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k210 hu p22
   let p24:=nn (fun hu=>k27 hu p19 p23)
   let p25:=fun hu=>k211 p24 hu
   let p26:=fun hu=>k197 p15 hu
   let p27:=fun hu=>k344 hu p18
   let p28:=nn (fun hu=>k67 p26 p27 hu)
   let p29:=fun hu=>k321 hu p28
   let p30:=nn (fun hu=>k58 p25 hu p29)
   let p31:=fun hu=>k142 hu p30
   let p32:=nn (fun hu=>k10 p16 p31 hu)
   let p33:=fun hu=>k383 hu p3
   let p34:=nn (fun hu=>k91 p33 a1 hu)
   let p35:=fun hu=>k382 hu p34
   let p36:=fun hu=>k283 hu p30
   let p37:=fun hu=>k363 hu p3
   let p38:=fun hu=>k574 hu p35 p36 p37
   let p39:=fun hu=>k568 hu p35
   let p40:=nn (fun hu=>k85 p38 p39 hu)
   k146 p32 p40
  have k702:c 55 ≠ 1 → c 21 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 hu a1
   let p1:=nn (fun hu=>k701 hu a0 a1 a2 a3)
   let p2:=fun hu=>k576 hu a3
   let p3:=fun hu=>k625 hu p1 p2
   let p4:=nn (fun hu=>k700 hu a1 a2 a3)
   let p5:=fun hu=>k291 p4 hu
   let p6:=nn (fun hu=>k440 hu p3 p5 p0)
   let p7:=fun hu=>k117 p6 hu
   let p8:=nn (fun hu=>k19 hu p0 p7)
   let p9:=fun hu=>k173 p8 hu
   let p10:=fun hu=>k265 a1 hu
   let p11:=nn (fun hu=>k674 hu p10)
   let p12:=fun hu=>k662 hu p11 p2 a0 p1
   let p13:=fun hu=>k640 hu a1 p4 a3
   let p14:=nn (fun hu=>k72 p12 hu p13)
   let p15:=fun hu=>k355 p14 hu
   let p16:=fun hu=>k322 hu p1
   let p17:=nn (fun hu=>k670 p16 hu)
   let p18:=fun hu=>k326 p17 hu
   let p19:=nn (fun hu=>k81 hu p15 p18)
   let p20:=fun hu=>k162 hu p11
   let p21:=nn (fun hu=>k599 p19 hu p20 p13)
   let p22:=fun hu=>k130 p21 hu
   let p23:=fun hu=>k40 a1 hu
   let p24:=fun hu=>k666 hu p2 a0 p23 p1
   let p25:=fun hu=>k221 hu a1
   let p26:=nn (fun hu=>k30 p24 p25 hu)
   let p27:=fun hu=>k225 p26 hu
   k42 p9 p22 p27
  have k703:c 21 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k702 hu a0 a1 a2)
   let p1:=nn (fun hu=>k700 hu a0 a1 a2)
   let p2:=fun hu=>k640 hu a0 p1 a2
   let p3:=fun hu=>k291 p1 hu
   let p4:=nn (fun hu=>k643 p0 a0 hu p2 p3 a2)
   let p5:=fun hu=>k576 hu a2
   k693 p4 p0 a1 a2 p5
  have k704:c 25 ≠ 2 → c 33 ≠ 1 → c 28 ≠ 0 → c 10 ≠ 1 → c 55 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k384 a4 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k243 hu a4
   let p4:=nn (fun hu=>k668 p3 hu)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k76 p2 hu p5)
   let p7:=fun hu=>k286 hu p6
   let p8:=nn (fun hu=>k45 hu p7 a0)
   let p9:=fun hu=>k282 p8 hu
   let p10:=nn (fun hu=>k544 a4 hu a0 p2)
   let p11:=nn (fun hu=>k488 p10 hu a3 a2)
   let p12:=fun hu=>k143 p11 hu
   k58 p9 a1 p12
  have k705:c 55 = 1 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k703 hu a1 a2
   let p1:=nn (fun hu=>k37 a1 p0 hu)
   let p2:=fun hu=>k661 p1 hu a2
   let p3:=fun hu=>k384 a0 hu
   let p4:=nn (fun hu=>k674 hu p3)
   let p5:=fun hu=>k576 hu a2
   let p6:=fun hu=>k693 hu a0 a1 a2 p5
   let p7:=nn (fun hu=>k642 hu p2 a0 p4 p6 a2)
   let p8:=fun hu=>k138 hu p7
   let p9:=fun hu=>k23 p7 hu
   let p10:=fun hu=>k24 p7 hu
   let p11:=fun hu=>k191 p7 hu
   let p12:=nn (fun hu=>k629 p6 p10 hu p11 p5)
   let p13:=fun hu=>k330 p12 hu
   let p14:=nn (fun hu=>k68 p2 p13 hu)
   let p15:=fun hu=>k345 hu p14
   let p16:=fun hu=>k403 hu p8 p9 p15
   let p17:=nn (fun hu=>k704 hu p16 p11 p9 a0)
   let p18:=fun hu=>k284 p17 hu
   let p19:=nn (fun hu=>k58 hu p16 p18)
   let p20:=fun hu=>k211 hu p19
   let p21:=fun hu=>k279 hu p4
   let p22:=fun hu=>k275 hu p17
   let p23:=nn (fun hu=>k44 p21 hu p22)
   let p24:=fun hu=>k209 hu p23
   let p25:=fun hu=>k216 hu p14
   k27 p20 p24 p25
  have k706:c 47 = 2 → c 19 = 2 → c 47 ≠ 0 → c 41 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k705 hu a4 a5
   let p1:=fun hu=>k356 hu a0
   let p2:=fun hu=>k618 hu a2 p1
   let p3:=nn (fun hu=>k516 a0 hu a3)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k554 hu p2 p4 a5
   let p6:=fun hu=>k580 hu p2 p4 a5
   let p7:=fun hu=>k609 hu p5 p6 a4 p0 a5
   let p8:=fun hu=>k104 hu a1
   let p9:=nn (fun hu=>k2 p7 hu p8)
   let p10:=nn (fun hu=>k615 a1 hu p0 p9 a2 p6 a4 p1)
   let p11:=nn (fun hu=>k453 a1 hu p7)
   k13 p10 p11
  have k707:c 39 = 2 → c 10 = 0 → c 24 ≠ 2 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k331 hu a0
   let p2:=fun hu=>k194 a1 hu
   let p3:=fun hu=>k70 hu a0
   let p4:=nn (fun hu=>k585 p1 p2 hu p3)
   let p5:=fun hu=>k607 hu p3 p0
   let p6:=fun hu=>k200 a1 hu
   let p7:=fun hu=>k706 hu p4 p5 p6 a3 a4
   let p8:=nn (fun hu=>k627 p0 p7 p3 hu)
   let p9:=fun hu=>k208 p8 hu
   let p10:=nn (fun hu=>k44 p9 hu a2)
   let p11:=fun hu=>k280 p10 hu
   let p12:=nn (fun hu=>k674 hu p11)
   let p13:=fun hu=>k383 hu p12
   let p14:=fun hu=>k705 hu a3 a4
   let p15:=nn (fun hu=>k698 p3 p1 hu p14 p12 a3 a4)
   let p16:=fun hu=>k15 hu p15
   let p17:=nn (fun hu=>k81 p5 hu p7)
   let p18:=fun hu=>k355 hu p17
   let p19:=fun hu=>k584 p4 hu a3 p16 p18 a4
   k91 p13 p14 p19
  have k708:c 12 ≠ 2 → c 10 = 0 → c 24 ≠ 2 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k703 hu a3 a4
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k661 p1 hu a4
   let p3:=fun hu=>k707 hu a1 a2 a3 a4
   let p4:=nn (fun hu=>k68 p2 hu p3)
   let p5:=fun hu=>k215 hu p4
   let p6:=nn (fun hu=>k27 hu p5 a0)
   let p7:=fun hu=>k208 p6 hu
   let p8:=nn (fun hu=>k44 p7 hu a2)
   let p9:=fun hu=>k280 p8 hu
   let p10:=nn (fun hu=>k674 hu p9)
   let p11:=fun hu=>k383 hu p10
   let p12:=fun hu=>k705 hu a3 a4
   let p13:=nn (fun hu=>k91 p11 p12 hu)
   let p14:=fun hu=>k382 hu p13
   let p15:=fun hu=>k274 p8 hu
   let p16:=fun hu=>k363 hu p10
   let p17:=fun hu=>k574 hu p14 p15 p16
   let p18:=fun hu=>k568 hu p14
   let p19:=fun hu=>k138 hu a1
   let p20:=fun hu=>k211 p6 hu
   let p21:=fun hu=>k197 a1 hu
   let p22:=fun hu=>k344 hu p4
   let p23:=nn (fun hu=>k67 p21 p22 hu)
   let p24:=fun hu=>k321 hu p23
   let p25:=nn (fun hu=>k58 p20 hu p24)
   let p26:=fun hu=>k142 hu p25
   let p27:=nn (fun hu=>k10 p19 p26 hu)
   let p28:=fun hu=>k149 p27 hu
   let p29:=fun hu=>k24 a1 hu
   let p30:=fun hu=>k330 hu p4
   k575 p17 p18 p5 p15 p28 p29 p30
  have k709:c 60 = 0 → c 12 = 2 → c 10 = 0 → c 55 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu a0
   let p1:=fun hu=>k210 a1 hu
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k191 a2 hu
   let p4:=fun hu=>k24 a2 hu
   let p5:=fun hu=>k383 hu a0
   let p6:=nn (fun hu=>k91 p5 a3 hu)
   let p7:=fun hu=>k382 hu p6
   let p8:=fun hu=>k363 hu a0
   let p9:=fun hu=>k28 hu a1
   let p10:=nn (fun hu=>k663 p2 p3 p4 a4 hu p7 p8 p9)
   let p11:=fun hu=>k274 p2 hu
   let p12:=fun hu=>k574 hu p7 p11 p8
   let p13:=fun hu=>k568 hu p7
   let p14:=nn (fun hu=>k85 p12 p13 hu)
   k290 p10 p14
  have k710:c 13 = 0 → c 31 = 1 → c 6 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k415 a1 hu p0 a2)
   let p2:=fun hu=>k165 hu a0
   k572 p1 p2 a3
  have k711:c 37 = 1 → c 59 ≠ 0 → c 28 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k633 a0 hu a1 a3)
   let p1:=fun hu=>k179 hu p0
   let p2:=fun hu=>k341 a0 hu
   let p3:=nn (fun hu=>k96 a1 p2 hu)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k21 p1 hu p4)
   let p6:=fun hu=>k511 hu p1 a3
   let p7:=nn (fun hu=>k51 a2 hu p6)
   k183 p5 p7
  have k712:c 6 ≠ 2 → c 13 = 0 → c 6 ≠ 1 → c 5 ≠ 2 → c 46 ≠ 2 → c 55 ≠ 1 → c 21 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k31 a1 hu
   let p1:=nn (fun hu=>k656 hu a5 a0 a4 a6 p0 a3)
   let p2:=nn (fun hu=>k14 hu a2 a0)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k710 a1 hu a0 a4
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   k120 p1 p5
  have k713:c 12 = 2 → c 10 = 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k703 hu a2 a3
   let p1:=nn (fun hu=>k37 a2 p0 hu)
   let p2:=fun hu=>k576 hu a3
   let p3:=fun hu=>k24 a1 hu
   let p4:=fun hu=>k661 p1 hu a3
   let p5:=fun hu=>k216 a0 hu
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k330 hu p6
   let p8:=fun hu=>k191 a1 hu
   let p9:=nn (fun hu=>k629 hu p3 p7 p8 p2)
   let p10:=fun hu=>k315 hu p9
   let p11:=nn (fun hu=>k57 hu p2 p10)
   let p12:=fun hu=>k316 p11 hu
   let p13:=fun hu=>k711 hu p12 p8 a3
   let p14:=nn (fun hu=>k596 p1 p13 hu a3)
   let p15:=fun hu=>k705 hu a2 a3
   let p16:=fun hu=>k709 hu a0 a1 p15 a3
   let p17:=nn (fun hu=>k674 p16 hu)
   let p18:=fun hu=>k163 hu p17
   let p19:=fun hu=>k492 p9 p2 hu
   let p20:=fun hu=>k200 a1 hu
   let p21:=fun hu=>k219 a0 hu
   let p22:=fun hu=>k632 hu p20 p21
   let p23:=nn (fun hu=>k712 hu p14 p18 p19 p22 p15 p1)
   let p24:=fun hu=>k263 p1 hu
   let p25:=nn (fun hu=>k65 hu p13 p24)
   let p26:=fun hu=>k335 p25 hu
   let p27:=fun hu=>k499 hu p26 a3
   let p28:=fun hu=>k108 hu p11
   let p29:=nn (fun hu=>k653 p20 hu p1 p21 p27 p19 p28)
   k161 p23 p29
  have k714:c 10 = 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k138 hu a0
   let p1:=fun hu=>k713 hu a0 a1 a2
   let p2:=fun hu=>k703 hu a1 a2
   let p3:=nn (fun hu=>k37 a1 p2 hu)
   let p4:=fun hu=>k661 p3 hu a2
   let p5:=fun hu=>k194 a0 hu
   let p6:=fun hu=>k200 a0 hu
   let p7:=fun hu=>k607 hu p4 p1
   let p8:=nn (fun hu=>k708 p1 a0 hu a1 a2)
   let p9:=fun hu=>k278 p8 hu
   let p10:=nn (fun hu=>k592 p6 p7 hu p9)
   let p11:=nn (fun hu=>k632 p10 p6 hu)
   let p12:=fun hu=>k706 p11 hu p7 p6 a1 a2
   let p13:=nn (fun hu=>k585 hu p5 p12 p4)
   let p14:=fun hu=>k331 p13 hu
   let p15:=nn (fun hu=>k68 p4 hu p14)
   let p16:=fun hu=>k344 hu p15
   let p17:=fun hu=>k563 hu p1 p16 p7
   let p18:=fun hu=>k197 a0 hu
   let p19:=nn (fun hu=>k67 p18 p16 hu)
   let p20:=fun hu=>k321 hu p19
   let p21:=nn (fun hu=>k58 p17 hu p20)
   let p22:=fun hu=>k142 hu p21
   let p23:=nn (fun hu=>k10 p0 p22 hu)
   let p24:=fun hu=>k705 hu a1 a2
   let p25:=nn (fun hu=>k570 p8 p16 p22 p7 p24 hu)
   k149 p23 p25
  have k715:c 47 = 2 → c 41 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k714 hu a2 a3
   let p1:=fun hu=>k356 hu a0
   let p2:=nn (fun hu=>k72 a1 hu p1)
   let p3:=fun hu=>k201 hu p2
   let p4:=nn (fun hu=>k22 p0 p3 hu)
   let p5:=fun hu=>k82 hu a0
   let p6:=fun hu=>k706 a0 hu p5 a1 a2 a3
   let p7:=fun hu=>k618 hu p5 p1
   let p8:=nn (fun hu=>k516 a0 hu a1)
   let p9:=fun hu=>k134 hu p8
   let p10:=fun hu=>k554 hu p7 p9 a3
   let p11:=fun hu=>k580 hu p7 p9 a3
   let p12:=fun hu=>k705 hu a2 a3
   let p13:=fun hu=>k609 hu p10 p11 a2 p12 a3
   let p14:=fun hu=>k219 hu a0
   let p15:=fun hu=>k603 hu p5 p14
   let p16:=fun hu=>k576 hu a3
   let p17:=nn (fun hu=>k645 p6 p13 p15 hu p16)
   k196 p4 p17
  have k716:c 41 = 1 → c 46 ≠ 2 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k277 hu a0
   let p1:=fun hu=>k352 a0 hu
   let p2:=nn (fun hu=>k79 hu p1 a1)
   let p3:=fun hu=>k703 hu a2 a3
   let p4:=nn (fun hu=>k37 a2 p3 hu)
   let p5:=fun hu=>k661 p4 hu a3
   let p6:=fun hu=>k714 hu a2 a3
   let p7:=fun hu=>k201 hu a0
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k196 p8 hu
   let p10:=nn (fun hu=>k649 p0 p2 p5 p9 hu a3)
   let p11:=fun hu=>k366 hu p10
   let p12:=nn (fun hu=>k671 p11 hu)
   let p13:=fun hu=>k140 hu p8
   let p14:=nn (fun hu=>k488 p10 p13 p7 hu)
   let p15:=nn (fun hu=>k519 p14 hu a3)
   k369 p12 p15
  have k717:c 36 ≠ 2 → c 41 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k703 hu a2 a3
   let p1:=nn (fun hu=>k37 a2 p0 hu)
   let p2:=fun hu=>k714 hu a2 a3
   let p3:=fun hu=>k715 hu a1 a2 a3
   let p4:=fun hu=>k632 hu a1 p3
   let p5:=fun hu=>k716 hu p4 a2 a3
   let p6:=nn (fun hu=>k72 a1 p5 hu)
   let p7:=fun hu=>k202 hu p6
   let p8:=nn (fun hu=>k22 p2 hu p7)
   let p9:=fun hu=>k576 hu a3
   let p10:=nn (fun hu=>k487 p8 a0 hu p9)
   let p11:=fun hu=>k182 hu p10
   let p12:=fun hu=>k705 hu a2 a3
   let p13:=fun hu=>k661 p1 hu a3
   let p14:=fun hu=>k278 hu p6
   let p15:=nn (fun hu=>k519 p10 hu a3)
   let p16:=fun hu=>k369 hu p15
   let p17:=nn (fun hu=>k671 hu p16)
   let p18:=fun hu=>k366 p17 hu
   let p19:=fun hu=>k149 hu p15
   let p20:=nn (fun hu=>k560 p14 hu p18 p19 p2 p5)
   let p21:=fun hu=>k280 p20 hu
   let p22:=nn (fun hu=>k674 hu p21)
   let p23:=nn (fun hu=>k698 p13 a0 hu p12 p22 a2 a3)
   let p24:=fun hu=>k638 p12 a0 p13 p23 p5 p22 hu a3
   let p25:=fun hu=>k260 p1 hu
   let p26:=nn (fun hu=>k48 p24 hu p25)
   let p27:=fun hu=>k295 p26 hu
   let p28:=nn (fun hu=>k539 p1 p11 hu p27 a3)
   let p29:=nn (fun hu=>k590 p23 hu p12)
   let p30:=fun hu=>k270 hu p29
   let p31:=fun hu=>k124 hu p23
   k550 p28 p30 p31 a3
  have k718:c 41 ≠ 0 → c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k715 hu a0 a1 a2
   let p1:=fun hu=>k632 hu a0 p0
   let p2:=fun hu=>k716 hu p1 a1 a2
   let p3:=nn (fun hu=>k72 a0 p2 hu)
   let p4:=fun hu=>k161 hu p3
   let p5:=fun hu=>k703 hu a1 a2
   let p6:=nn (fun hu=>k37 a1 p5 hu)
   let p7:=fun hu=>k576 hu a2
   let p8:=nn (fun hu=>k717 hu a0 a1 a2)
   let p9:=fun hu=>k315 hu p8
   let p10:=nn (fun hu=>k57 hu p7 p9)
   let p11:=fun hu=>k316 p10 hu
   let p12:=fun hu=>k196 hu p8
   let p13:=fun hu=>k63 hu p8
   let p14:=fun hu=>k665 hu p12 p7 p13
   let p15:=fun hu=>k711 hu p11 p14 a2
   let p16:=nn (fun hu=>k596 p6 p15 hu a2)
   let p17:=fun hu=>k492 p8 p7 hu
   let p18:=fun hu=>k705 hu a1 a2
   let p19:=nn (fun hu=>k712 p4 p16 hu p17 p1 p18 p6)
   let p20:=nn (fun hu=>k590 p19 hu p18)
   let p21:=fun hu=>k310 p20 hu
   let p22:=fun hu=>k714 hu a1 a2
   let p23:=nn (fun hu=>k22 p22 hu p12)
   let p24:=fun hu=>k163 p19 hu
   let p25:=nn (fun hu=>k674 hu p24)
   let p26:=fun hu=>k192 p23 hu
   let p27:=nn (fun hu=>k51 p14 p26 hu)
   let p28:=fun hu=>k302 p27 hu
   let p29:=nn (fun hu=>k681 p23 a0 hu p25 p28)
   let p30:=fun hu=>k382 p29 hu
   k91 p21 p18 p30
  have k719:c 36 = 2 → c 41 = 0 → c 55 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k655 a1 a2 p0 hu)
   let p2:=fun hu=>k63 hu a0
   k665 p1 p0 a3 p2
  have k720:c 21 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k705 hu a0 a1
   let p1:=nn (fun hu=>k718 hu a0 a1)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k159 hu p1
   let p4:=fun hu=>k644 hu p2 p3 p0 a1
   let p5:=fun hu=>k587 hu p4 p2 a1
   let p6:=fun hu=>k609 hu p5 p4 a0 p0 a1
   let p7:=fun hu=>k703 hu a0 a1
   let p8:=nn (fun hu=>k37 a0 p7 hu)
   let p9:=fun hu=>k661 p8 hu a1
   let p10:=fun hu=>k576 hu a1
   let p11:=fun hu=>k719 hu p1 p0 p10
   let p12:=fun hu=>k647 p6 p9 p11 p4 hu a0 p10
   let p13:=nn (fun hu=>k91 hu p0 p12)
   let p14:=fun hu=>k310 hu p13
   let p15:=fun hu=>k646 p2 hu p9 p0 p11 a1
   let p16:=nn (fun hu=>k674 p15 hu)
   let p17:=fun hu=>k163 hu p16
   let p18:=fun hu=>k354 p1 hu
   let p19:=fun hu=>k74 p1 hu
   let p20:=fun hu=>k610 hu p17 p18 p4 p19
   let p21:=nn (fun hu=>k55 p14 hu p20)
   let p22:=nn (fun hu=>k645 hu p6 p9 p11 p10)
   let p23:=nn (fun hu=>k453 p22 hu p6)
   let p24:=fun hu=>k114 hu p23
   let p25:=nn (fun hu=>k475 p21 p24 p4 hu)
   let p26:=fun hu=>k104 hu p22
   let p27:=nn (fun hu=>k2 p6 hu p26)
   let p28:=fun hu=>k106 p27 hu
   k581 p25 p28 p22 a0
  have k721:c 41 = 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k354 a0 hu
   let p1:=nn (fun hu=>k720 hu a1)
   let p2:=fun hu=>k264 p1 hu
   let p3:=nn (fun hu=>k674 p2 hu)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k593 a0 p4 hu a1
   let p6:=fun hu=>k220 hu p1
   let p7:=fun hu=>k170 hu p1
   let p8:=fun hu=>k74 a0 hu
   let p9:=fun hu=>k384 hu p3
   k619 p0 p5 p4 p6 p7 p8 p9 a1
  have k722:c 39 ≠ 0 → c 36 ≠ 2 → c 39 ≠ 2 → c 46 = 0 → c 10 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k720 hu a5)
   let p1:=fun hu=>k264 p0 hu
   let p2:=nn (fun hu=>k674 p1 hu)
   let p3:=fun hu=>k280 hu p2
   let p4:=nn (fun hu=>k649 p3 a3 a0 a1 hu a5)
   let p5:=fun hu=>k366 hu p4
   let p6:=nn (fun hu=>k671 p5 hu)
   let p7:=nn (fun hu=>k68 a0 hu a2)
   let p8:=fun hu=>k330 hu p7
   let p9:=nn (fun hu=>k61 hu p8 a1)
   let p10:=fun hu=>k194 hu p9
   let p11:=nn (fun hu=>k22 p10 a4 hu)
   let p12:=fun hu=>k140 hu p11
   let p13:=nn (fun hu=>k488 p4 p12 a4 hu)
   let p14:=nn (fun hu=>k519 p13 hu a5)
   k369 p6 p14
  have k723:c 59 = 2 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k720 hu a1)
   let p1:=fun hu=>k261 p0 hu
   let p2:=fun hu=>k97 hu a0
   let p3:=fun hu=>k576 hu a1
   let p4:=fun hu=>k318 hu a0
   let p5:=nn (fun hu=>k57 hu p3 p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k711 hu p2 p6 a1
   let p8:=fun hu=>k342 hu a0
   k65 p1 p7 p8
  have k724:c 46 ≠ 2 → c 41 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k721 hu a2
   let p1:=nn (fun hu=>k592 p0 hu a0 a1)
   let p2:=nn (fun hu=>k720 hu a2)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k576 hu a2
   let p5:=fun hu=>k723 hu a2
   let p6:=fun hu=>k507 hu p3 p4 p5
   let p7:=fun hu=>k170 hu p2
   let p8:=fun hu=>k626 hu p6 p3 p7 p4
   let p9:=nn (fun hu=>k607 p1 p8 hu)
   let p10:=fun hu=>k630 hu p6 p2 p4
   let p11:=nn (fun hu=>k72 p0 hu a1)
   let p12:=fun hu=>k352 p11 hu
   let p13:=nn (fun hu=>k79 hu p12 a0)
   let p14:=fun hu=>k201 hu p11
   let p15:=nn (fun hu=>k722 p8 p10 hu p13 p14 a2)
   k216 p9 p15
  have k725:c 41 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k724 hu a0 a1)
   let p1:=fun hu=>k721 hu a1
   let p2:=nn (fun hu=>k632 p0 p1 hu)
   let p3:=fun hu=>k82 hu p2
   let p4:=fun hu=>k80 hu p0
   let p5:=fun hu=>k134 hu p0
   let p6:=fun hu=>k580 hu p4 p5 a1
   let p7:=nn (fun hu=>k72 p1 hu a0)
   let p8:=fun hu=>k160 hu p7
   let p9:=nn (fun hu=>k720 hu a1)
   let p10:=fun hu=>k220 hu p9
   let p11:=fun hu=>k170 hu p9
   let p12:=fun hu=>k264 p9 hu
   let p13:=nn (fun hu=>k674 p12 hu)
   let p14:=fun hu=>k384 hu p13
   k619 p3 p6 p8 p10 p11 a0 p14 a1
  have k726:c 57 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k720 hu a0)
   let p1:=fun hu=>k258 p0 hu
   let p2:=fun hu=>k576 hu a0
   let p3:=fun hu=>k723 hu a0
   let p4:=fun hu=>k507 hu p1 p2 p3
   let p5:=fun hu=>k630 hu p4 p0 p2
   let p6:=nn (fun hu=>k725 hu a0)
   let p7:=fun hu=>k202 hu p6
   let p8:=fun hu=>k170 hu p0
   let p9:=fun hu=>k626 hu p4 p1 p8 p2
   let p10:=fun hu=>k356 p6 hu
   let p11:=fun hu=>k264 p0 hu
   let p12:=nn (fun hu=>k674 p11 hu)
   let p13:=fun hu=>k280 hu p12
   let p14:=fun hu=>k278 hu p6
   let p15:=nn (fun hu=>k44 hu p13 p14)
   let p16:=fun hu=>k208 hu p15
   let p17:=nn (fun hu=>k627 hu p10 p9 p16)
   let p18:=fun hu=>k216 p17 hu
   let p19:=nn (fun hu=>k68 p9 hu p18)
   let p20:=fun hu=>k330 hu p19
   let p21:=nn (fun hu=>k629 p5 p7 p20 hu p2)
   let p22:=fun hu=>k300 p21 hu
   let p23:=fun hu=>k182 hu p21
   let p24:=nn (fun hu=>k513 hu p22 p23 a0)
   let p25:=fun hu=>k369 hu p24
   let p26:=nn (fun hu=>k671 hu p25)
   let p27:=fun hu=>k149 hu p24
   let p28:=fun hu=>k191 hu p21
   let p29:=fun hu=>k75 hu p6
   let p30:=nn (fun hu=>k549 p15 p14 hu p27 p28 p29)
   k366 p26 p30
  have k727:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k187 a0 hu
   k726 p0
  have k728:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k229 a0 hu
   k726 p0
  have k729:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k239 a0 hu
   k726 p0
  have k730:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k339 a0 hu
   k726 p0
  have k731:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k233 hu a0
   let p1:=nn (fun hu=>k667 p0 hu)
   k729 p1
  have k732:c 52 = 0 → False :=fun a0=>
   let p0:=fun hu=>k236 hu a0
   let p1:=nn (fun hu=>k667 p0 hu)
   k729 p1
  have k733:c 6 ≠ 1 → c 55 ≠ 1 → c 12 ≠ 1 → c 41 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k161 hu a3
   let p1:=nn (fun hu=>k14 hu a0 p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=nn (fun hu=>k674 p2 hu)
   let p4:=fun hu=>k123 hu p1
   let p5:=fun hu=>k682 hu p4 a4
   let p6:=fun hu=>k732 hu
   let p7:=fun hu=>k409 hu p5 p6
   let p8:=fun hu=>k728 hu
   let p9:=nn (fun hu=>k30 hu p7 p8)
   let p10:=fun hu=>k220 p9 hu
   let p11:=fun hu=>k265 hu p3
   let p12:=nn (fun hu=>k37 p10 p11 hu)
   let p13:=fun hu=>k260 p12 hu
   let p14:=nn (fun hu=>k573 p3 a4 p0 p10 p13 p7 hu)
   let p15:=fun hu=>k106 p14 hu
   let p16:=nn (fun hu=>k48 hu p15 p13)
   let p17:=fun hu=>k294 p16 hu
   let p18:=fun hu=>k685 hu a4 p3 p0 p7
   let p19:=fun hu=>k280 hu p3
   let p20:=nn (fun hu=>k726 hu)
   let p21:=nn (fun hu=>k683 a3 hu p19 p20)
   let p22:=fun hu=>k120 hu p21
   let p23:=nn (fun hu=>k656 p22 a1 p0 a4 p12 p7 hu)
   let p24:=fun hu=>k492 hu p18 p23
   let p25:=fun hu=>k202 hu a3
   let p26:=fun hu=>k625 p23 hu p18
   let p27:=fun hu=>k278 hu a3
   let p28:=nn (fun hu=>k44 hu p19 p27)
   let p29:=fun hu=>k208 hu p28
   let p30:=nn (fun hu=>k27 p29 a2 hu)
   let p31:=fun hu=>k216 p30 hu
   let p32:=nn (fun hu=>k68 p26 hu p31)
   let p33:=fun hu=>k330 hu p32
   let p34:=nn (fun hu=>k629 p24 p25 p33 hu p18)
   let p35:=fun hu=>k182 hu p34
   let p36:=fun hu=>k727 hu
   let p37:=nn (fun hu=>k21 p35 hu p36)
   let p38:=fun hu=>k189 p37 hu
   let p39:=fun hu=>k297 p34 hu
   let p40:=nn (fun hu=>k57 p39 p18 hu)
   let p41:=fun hu=>k318 p40 hu
   k96 p17 p38 p41
  have k734:c 36 ≠ 1 → c 36 ≠ 2 → c 50 ≠ 0 → c 50 ≠ 1 → c 25 ≠ 1 → c 12 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k61 hu a0 a1)
   let p1:=fun hu=>k194 hu p0
   let p2:=nn (fun hu=>k22 p1 hu a6)
   let p3:=nn (fun hu=>k575 a2 a3 a5 a4 hu a6 a0)
   let p4:=fun hu=>k680 p3 hu
   let p5:=nn (fun hu=>k487 p2 a1 hu p4)
   let p6:=fun hu=>k182 hu p5
   let p7:=fun hu=>k731 hu
   let p8:=fun hu=>k247 hu p3
   let p9:=nn (fun hu=>k34 p7 hu p8)
   let p10:=fun hu=>k180 hu p9
   let p11:=fun hu=>k727 hu
   k21 p6 p10 p11
  have k735:c 36 ≠ 2 → c 39 ≠ 0 → c 23 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 1 → c 55 = 2 → c 21 ≠ 0 → c 12 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k382 hu a5
   let p1:=fun hu=>k568 hu p0
   let p2:=nn (fun hu=>k734 hu a0 a3 p1 a4 a7 a8)
   let p3:=fun hu=>k62 hu p2
   let p4:=nn (fun hu=>k585 a0 p3 hu a1)
   let p5:=nn (fun hu=>k583 hu a2 p4 a5 a6)
   let p6:=fun hu=>k295 p5 hu
   let p7:=fun hu=>k314 hu p2
   let p8:=nn (fun hu=>k647 hu a1 a0 a2 a5 a6 p7)
   let p9:=fun hu=>k108 p8 hu
   let p10:=nn (fun hu=>k57 p9 p7 hu)
   let p11:=fun hu=>k318 p10 hu
   let p12:=nn (fun hu=>k96 hu p6 p11)
   let p13:=fun hu=>k188 hu p12
   let p14:=fun hu=>k665 hu a8 p7 p3
   let p15:=fun hu=>k299 hu p10
   let p16:=nn (fun hu=>k51 p14 hu p15)
   let p17:=fun hu=>k183 hu p16
   let p18:=fun hu=>k727 hu
   k21 p13 p17 p18
  have k736:c 39 ≠ 0 → c 23 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 1 → c 55 = 2 → c 21 ≠ 0 → c 12 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k382 hu a4
   let p1:=fun hu=>k568 hu p0
   let p2:=nn (fun hu=>k85 a2 p1 hu)
   let p3:=fun hu=>k290 hu p2
   let p4:=nn (fun hu=>k45 hu a3 p3)
   let p5:=fun hu=>k282 p4 hu
   let p6:=nn (fun hu=>k735 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p7:=fun hu=>k64 hu p6
   let p8:=nn (fun hu=>k575 a2 p1 a6 a3 hu a7 p7)
   let p9:=fun hu=>k680 p8 hu
   let p10:=fun hu=>k315 hu p6
   let p11:=nn (fun hu=>k57 hu p9 p10)
   let p12:=fun hu=>k297 hu p11
   let p13:=fun hu=>k302 hu p8
   let p14:=nn (fun hu=>k51 p12 hu p13)
   let p15:=fun hu=>k192 hu p14
   let p16:=nn (fun hu=>k22 hu p15 a7)
   let p17:=fun hu=>k138 hu p16
   let p18:=fun hu=>k146 hu p2
   let p19:=nn (fun hu=>k10 p17 hu p18)
   let p20:=fun hu=>k142 p19 hu
   let p21:=fun hu=>k197 p16 hu
   let p22:=fun hu=>k331 p6 hu
   let p23:=nn (fun hu=>k68 a0 hu p22)
   let p24:=fun hu=>k344 hu p23
   let p25:=nn (fun hu=>k67 p21 p24 hu)
   let p26:=fun hu=>k321 hu p25
   k58 p5 p20 p26
  have k737:c 39 = 0 → c 33 ≠ 0 → c 50 ≠ 0 → c 50 ≠ 1 → c 47 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k603 a0 a4 hu)
   let p1:=fun hu=>k213 p0 hu
   let p2:=nn (fun hu=>k58 a1 hu p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k85 a2 a3 hu)
   let p5:=fun hu=>k146 hu p4
   let p6:=nn (fun hu=>k10 hu p3 p5)
   let p7:=fun hu=>k138 p6 hu
   let p8:=nn (fun hu=>k22 p7 hu a5)
   let p9:=nn (fun hu=>k565 a3 a2 p3 hu)
   let p10:=fun hu=>k680 p9 hu
   let p11:=fun hu=>k329 hu a0
   let p12:=fun hu=>k665 hu a5 p10 p11
   let p13:=fun hu=>k302 hu p9
   let p14:=nn (fun hu=>k51 p12 hu p13)
   k192 p8 p14
  have k738:c 55 ≠ 1 → c 12 ≠ 1 → c 47 ≠ 0 → c 41 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k733 hu a0 a1 a3 a4)
   let p1:=nn (fun hu=>k590 p0 hu a0)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k310 p1 hu
   let p4:=nn (fun hu=>k91 p3 a0 hu)
   let p5:=fun hu=>k382 hu p4
   let p6:=fun hu=>k56 p1 hu
   let p7:=nn (fun hu=>k726 hu)
   let p8:=nn (fun hu=>k683 a3 p6 hu p7)
   let p9:=fun hu=>k274 p8 hu
   let p10:=fun hu=>k163 p0 hu
   let p11:=nn (fun hu=>k674 hu p10)
   let p12:=fun hu=>k363 hu p11
   let p13:=fun hu=>k574 hu p5 p9 p12
   let p14:=fun hu=>k264 hu p11
   let p15:=fun hu=>k202 hu a3
   let p16:=nn (fun hu=>k736 hu p2 p13 p9 p4 p14 a1 p15)
   let p17:=fun hu=>k568 hu p5
   let p18:=nn (fun hu=>k737 p16 hu p13 p17 a2 p15)
   let p19:=fun hu=>k282 hu p18
   let p20:=nn (fun hu=>k85 p13 p17 hu)
   let p21:=fun hu=>k290 hu p20
   k45 p19 p9 p21
  have k739:c 28 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 0 → c 50 = 0 → c 25 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k487 hu a1 a0 a2
   let p1:=nn (fun hu=>k404 a5 a6 a3 p0 hu)
   let p2:=nn (fun hu=>k629 a1 a7 hu a0 a2)
   let p3:=fun hu=>k330 p2 hu
   let p4:=nn (fun hu=>k68 a4 p3 hu)
   k345 p1 p4
  have k740:c 59 = 0 → c 1 = 1 → c 55 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 hu a0
   let p1:=fun hu=>k384 a2 hu
   let p2:=nn (fun hu=>k674 hu p1)
   let p3:=fun hu=>k264 hu p2
   let p4:=fun hu=>k340 hu a0
   let p5:=fun hu=>k730 hu
   let p6:=nn (fun hu=>k65 p4 hu p5)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k37 p3 p7 hu)
   let p9:=fun hu=>k260 p8 hu
   let p10:=nn (fun hu=>k48 p0 hu p9)
   let p11:=fun hu=>k172 hu p8
   let p12:=fun hu=>k6 a1 hu
   let p13:=fun hu=>k416 hu p12
   let p14:=nn (fun hu=>k566 a1 p11 hu p13)
   k292 p10 p14
  have k741:c 59 = 1 → c 5 = 2 → c 33 ≠ 0 → c 39 ≠ 0 → c 50 = 0 → c 25 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k727 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k317 hu a0
   let p4:=fun hu=>k492 hu p3 a1
   let p5:=nn (fun hu=>k739 hu p4 p3 a2 a3 a4 a5 a6)
   k182 p2 p5
  have k742:c 1 = 1 → c 33 ≠ 0 → c 39 ≠ 0 → c 50 = 0 → c 55 = 1 → c 24 ≠ 2 → c 10 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k384 a4 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k731 hu
   let p4:=fun hu=>k740 hu a0 a4
   let p5:=fun hu=>k6 a0 hu
   let p6:=fun hu=>k416 hu p5
   let p7:=fun hu=>k113 a0 hu
   let p8:=nn (fun hu=>k12 p6 p7 hu)
   let p9:=fun hu=>k86 a3 hu
   let p10:=fun hu=>k363 hu p1
   let p11:=nn (fun hu=>k544 a4 p9 hu p10)
   let p12:=fun hu=>k47 hu p11
   let p13:=fun hu=>k741 hu p8 a1 a2 a3 p12 a6
   let p14:=nn (fun hu=>k96 p4 p13 hu)
   let p15:=fun hu=>k410 a4 hu p3 a7 p14 a5
   let p16:=nn (fun hu=>k37 p2 p15 hu)
   let p17:=fun hu=>k172 hu p16
   let p18:=nn (fun hu=>k566 a0 p17 hu p6)
   let p19:=fun hu=>k296 hu p14
   let p20:=nn (fun hu=>k408 p18 hu p6 p19)
   let p21:=fun hu=>k109 p20 hu
   let p22:=fun hu=>k492 hu p21 p8
   let p23:=nn (fun hu=>k739 hu p22 p21 a1 a2 a3 p12 a6)
   let p24:=fun hu=>k318 hu p14
   let p25:=nn (fun hu=>k57 hu p21 p24)
   k297 p23 p25
  have k743:c 33 ≠ 0 → c 23 ≠ 0 → c 39 ≠ 0 → c 50 = 0 → c 55 = 1 → c 24 ≠ 2 → c 10 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k384 a4 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k742 hu a0 a2 a3 a4 a5 a6 a7
   let p4:=fun hu=>k375 hu a4
   let p5:=nn (fun hu=>k672 p4 hu)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k5 hu p3 p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k118 p7 hu
   let p10:=fun hu=>k311 hu a4
   let p11:=nn (fun hu=>k55 p9 p10 hu)
   let p12:=fun hu=>k272 hu p11
   let p13:=nn (fun hu=>k42 a1 hu p12)
   let p14:=fun hu=>k174 hu p13
   let p15:=nn (fun hu=>k19 p8 p14 hu)
   let p16:=fun hu=>k172 p15 hu
   let p17:=nn (fun hu=>k37 p2 hu p16)
   let p18:=fun hu=>k262 p17 hu
   let p19:=fun hu=>k730 hu
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k340 p20 hu
   let p22:=fun hu=>k731 hu
   let p23:=fun hu=>k410 a4 p17 p22 a7 hu a5
   let p24:=nn (fun hu=>k96 p21 hu p23)
   let p25:=fun hu=>k86 a3 hu
   let p26:=fun hu=>k363 hu p1
   let p27:=nn (fun hu=>k544 a4 p25 hu p26)
   let p28:=fun hu=>k47 hu p27
   let p29:=fun hu=>k741 p24 hu a0 a2 a3 p28 a6
   let p30:=fun hu=>k259 p17 hu
   let p31:=nn (fun hu=>k471 p29 p6 p14 p30 hu)
   let p32:=fun hu=>k108 p31 hu
   let p33:=fun hu=>k317 hu p24
   let p34:=fun hu=>k189 hu p24
   let p35:=fun hu=>k727 hu
   let p36:=nn (fun hu=>k21 hu p34 p35)
   let p37:=fun hu=>k182 p36 hu
   let p38:=nn (fun hu=>k739 p37 hu p33 a0 a2 a3 p28 a6)
   let p39:=fun hu=>k315 hu p38
   k57 p32 p33 p39
  have k744:c 59 = 1 → c 32 ≠ 1 → c 36 ≠ 1 → c 23 ≠ 0 → c 55 = 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k727 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=nn (fun hu=>k629 hu a5 a2 p3 a1)
   let p5:=fun hu=>k492 p4 a1 hu
   let p6:=fun hu=>k375 hu a4
   let p7:=nn (fun hu=>k672 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k660 a4 a3 hu p5)
   let p10:=fun hu=>k20 hu p9
   let p11:=fun hu=>k295 hu a0
   let p12:=fun hu=>k315 hu p4
   let p13:=nn (fun hu=>k57 hu a1 p12)
   let p14:=fun hu=>k108 hu p13
   k471 p5 p8 p10 p11 p14
  have k745:c 59 = 2 → c 32 ≠ 1 → c 23 ≠ 0 → c 55 = 1 → c 24 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k384 a3 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k731 hu
   let p4:=fun hu=>k410 a3 hu p3 a5 a0 a4
   let p5:=nn (fun hu=>k37 p2 p4 hu)
   let p6:=fun hu=>k172 hu p5
   let p7:=fun hu=>k318 hu a0
   let p8:=nn (fun hu=>k57 hu a1 p7)
   let p9:=fun hu=>k108 hu p8
   let p10:=fun hu=>k243 hu a3
   let p11:=nn (fun hu=>k668 p10 hu)
   let p12:=fun hu=>k242 p11 hu
   let p13:=fun hu=>k436 hu p12
   let p14:=fun hu=>k381 hu a3
   let p15:=nn (fun hu=>k84 p13 p14 hu)
   let p16:=fun hu=>k379 p15 hu
   let p17:=fun hu=>k411 p16 hu p8 p3 a5 a0 a4
   let p18:=fun hu=>k472 hu p9 p17
   k660 a3 a2 p6 p18
  have k746:c 23 ≠ 0 → c 39 ≠ 0 → c 50 = 0 → c 55 = 1 → c 12 ≠ 1 → c 24 ≠ 2 → c 10 ≠ 2 → c 47 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k384 a3 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=nn (fun hu=>k743 hu a0 a1 a2 a3 a5 a6 a7)
   let p4:=fun hu=>k211 hu p3
   let p5:=nn (fun hu=>k627 hu a7 a1 p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=nn (fun hu=>k68 a1 hu p6)
   let p8:=fun hu=>k330 hu p7
   let p9:=fun hu=>k678 a3 a8 p2 hu p8
   let p10:=fun hu=>k744 hu p9 p8 a0 a3 a6
   let p11:=fun hu=>k745 hu p9 a0 a3 a5 a7
   let p12:=nn (fun hu=>k96 hu p10 p11)
   let p13:=fun hu=>k740 p12 hu a3
   let p14:=fun hu=>k375 hu a3
   let p15:=nn (fun hu=>k672 p14 hu)
   let p16:=fun hu=>k122 hu p15
   let p17:=nn (fun hu=>k5 hu p13 p16)
   let p18:=fun hu=>k115 p17 hu
   let p19:=fun hu=>k340 hu p12
   let p20:=fun hu=>k730 hu
   let p21:=nn (fun hu=>k65 p19 hu p20)
   let p22:=fun hu=>k262 hu p21
   let p23:=nn (fun hu=>k37 p2 p22 hu)
   let p24:=fun hu=>k172 hu p23
   let p25:=nn (fun hu=>k19 p18 hu p24)
   let p26:=fun hu=>k118 p17 hu
   let p27:=fun hu=>k311 hu a3
   let p28:=nn (fun hu=>k55 p26 p27 hu)
   let p29:=fun hu=>k272 hu p28
   let p30:=nn (fun hu=>k42 a0 hu p29)
   k174 p25 p30
  have k747:c 23 = 0 → c 2 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k728 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k129 hu a0
   let p4:=nn (fun hu=>k7 p3 a1 hu)
   let p5:=fun hu=>k128 p4 hu
   let p6:=fun hu=>k732 hu
   k409 p2 p5 p6
  have k748:c 59 = 0 → c 8 ≠ 1 → c 55 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k740 a0 hu a2
   let p1:=fun hu=>k375 hu a2
   let p2:=nn (fun hu=>k672 p1 hu)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k5 hu p0 p3)
   let p5:=fun hu=>k115 p4 hu
   let p6:=fun hu=>k384 a2 hu
   let p7:=nn (fun hu=>k674 hu p6)
   let p8:=fun hu=>k264 hu p7
   let p9:=fun hu=>k340 hu a0
   let p10:=fun hu=>k730 hu
   let p11:=nn (fun hu=>k65 p9 hu p10)
   let p12:=fun hu=>k262 hu p11
   let p13:=nn (fun hu=>k37 p8 p12 hu)
   let p14:=fun hu=>k172 hu p13
   k19 p5 a1 p14
  have k749:c 21 = 1 → c 8 ≠ 1 → c 39 = 0 → c 55 = 1 → c 24 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k748 hu a1 a3
   let p1:=fun hu=>k731 hu
   let p2:=fun hu=>k410 a3 a0 p1 a5 hu a4
   let p3:=nn (fun hu=>k96 p0 hu p2)
   let p4:=fun hu=>k317 hu p3
   let p5:=fun hu=>k625 hu a2 p4
   let p6:=fun hu=>k375 hu a3
   let p7:=nn (fun hu=>k672 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k259 a0 hu
   let p10:=fun hu=>k624 hu a2 p4
   k471 p5 p8 a1 p9 p10
  have k750:c 32 = 1 → c 55 = 1 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k678 a1 a2 hu a0 p0)
   let p2:=fun hu=>k384 a1 hu
   let p3:=nn (fun hu=>k674 hu p2)
   k264 p1 p3
  have k751:c 39 = 0 → c 32 ≠ 1 → c 55 = 1 → c 24 ≠ 2 → c 47 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k384 a2 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k625 hu a0 a1
   let p4:=nn (fun hu=>k660 a2 a5 hu p3)
   let p5:=fun hu=>k20 hu p4
   let p6:=fun hu=>k749 hu p5 a0 a2 a3 a4
   let p7:=fun hu=>k172 p4 hu
   k37 p2 p6 p7
  have k752:c 59 = 1 → c 50 = 1 → c 39 ≠ 0 → c 32 ≠ 1 → c 55 = 1 → c 10 ≠ 2 → c 47 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k744 a0 a3 hu a7 a4 a5)
   let p1:=fun hu=>k330 p0 hu
   let p2:=nn (fun hu=>k68 a2 p1 hu)
   let p3:=fun hu=>k216 hu p2
   let p4:=nn (fun hu=>k627 p3 a6 a2 hu)
   let p5:=fun hu=>k189 hu a0
   let p6:=fun hu=>k727 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k182 p7 hu
   let p9:=fun hu=>k195 hu p0
   let p10:=fun hu=>k366 hu a1
   let p11:=nn (fun hu=>k671 p10 hu)
   let p12:=fun hu=>k369 p11 hu
   let p13:=fun hu=>k405 hu p8 p9 p12
   let p14:=fun hu=>k345 hu p2
   let p15:=fun hu=>k403 hu p13 p9 p14
   let p16:=nn (fun hu=>k488 a1 hu p9 p8)
   let p17:=fun hu=>k143 p16 hu
   let p18:=nn (fun hu=>k58 hu p15 p17)
   k211 p4 p18
  have k753:c 47 ≠ 0 → c 41 = 2 → c 47 ≠ 2 → c 2 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k747 hu a3
   let p1:=nn (fun hu=>k81 a0 hu a2)
   let p2:=fun hu=>k218 hu p1
   let p3:=nn (fun hu=>k738 hu p2 a0 a1 a4)
   let p4:=fun hu=>k750 hu p3 a3
   let p5:=fun hu=>k278 hu a1
   let p6:=fun hu=>k751 hu p4 p3 p5 a2 p0
   let p7:=fun hu=>k202 hu a1
   let p8:=fun hu=>k746 p0 p6 hu p3 p2 p5 p7 a2 a3
   let p9:=fun hu=>k243 hu p3
   let p10:=nn (fun hu=>k668 p9 hu)
   let p11:=fun hu=>k242 p10 hu
   let p12:=fun hu=>k436 hu p11
   let p13:=fun hu=>k381 hu p3
   let p14:=nn (fun hu=>k84 p12 p13 hu)
   let p15:=fun hu=>k379 p14 hu
   let p16:=nn (fun hu=>k85 p8 hu p15)
   let p17:=fun hu=>k752 hu p16 p6 p4 p3 p7 a2 p0
   let p18:=fun hu=>k745 hu p4 p0 p3 p5 a2
   let p19:=nn (fun hu=>k96 hu p17 p18)
   let p20:=nn (fun hu=>k748 p19 hu p3)
   let p21:=fun hu=>k174 p20 hu
   let p22:=nn (fun hu=>k42 p0 p21 hu)
   let p23:=fun hu=>k740 p19 hu p3
   let p24:=fun hu=>k375 hu p3
   let p25:=nn (fun hu=>k672 p24 hu)
   let p26:=fun hu=>k122 hu p25
   let p27:=nn (fun hu=>k5 hu p23 p26)
   let p28:=fun hu=>k118 p27 hu
   let p29:=fun hu=>k311 hu p3
   let p30:=nn (fun hu=>k55 p28 p29 hu)
   k272 p22 p30
  have k754:c 55 = 1 → c 39 ≠ 2 → c 31 ≠ 1 → c 24 ≠ 2 → c 10 ≠ 2 → c 47 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k747 hu a6
   let p1:=fun hu=>k750 hu a0 a6
   let p2:=fun hu=>k751 hu p1 a0 a3 a5 p0
   let p3:=nn (fun hu=>k68 p2 hu a1)
   let p4:=fun hu=>k330 hu p3
   let p5:=fun hu=>k744 hu p1 p4 p0 a0 a4
   let p6:=fun hu=>k745 hu p1 p0 a0 a3 a5
   let p7:=nn (fun hu=>k96 hu p5 p6)
   let p8:=nn (fun hu=>k748 p7 hu a0)
   let p9:=fun hu=>k174 p8 hu
   let p10:=nn (fun hu=>k42 p0 p9 hu)
   let p11:=fun hu=>k740 p7 hu a0
   let p12:=fun hu=>k375 hu a0
   let p13:=nn (fun hu=>k672 p12 hu)
   let p14:=fun hu=>k122 hu p13
   let p15:=nn (fun hu=>k5 hu p11 p14)
   let p16:=fun hu=>k118 p15 hu
   let p17:=nn (fun hu=>k55 p16 a2 hu)
   k272 p10 p17
  have k755:c 12 ≠ 1 → c 55 ≠ 1 → c 12 ≠ 0 → c 41 = 2 → c 23 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k733 hu a1 a0 a3 a5)
   let p1:=nn (fun hu=>k590 p0 hu a1)
   let p2:=fun hu=>k56 p1 hu
   let p3:=nn (fun hu=>k726 hu)
   let p4:=nn (fun hu=>k683 a3 p2 hu p3)
   let p5:=fun hu=>k274 p4 hu
   let p6:=fun hu=>k310 p1 hu
   let p7:=nn (fun hu=>k91 p6 a1 hu)
   let p8:=fun hu=>k382 hu p7
   let p9:=fun hu=>k163 p0 hu
   let p10:=nn (fun hu=>k674 hu p9)
   let p11:=fun hu=>k363 hu p10
   let p12:=fun hu=>k574 hu p8 p5 p11
   let p13:=fun hu=>k568 hu p8
   let p14:=nn (fun hu=>k85 p12 p13 hu)
   let p15:=fun hu=>k290 hu p14
   let p16:=nn (fun hu=>k45 hu p5 p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k27 a2 a0 hu)
   let p19:=fun hu=>k213 p18 hu
   let p20:=nn (fun hu=>k58 p17 hu p19)
   let p21:=fun hu=>k142 hu p20
   let p22:=fun hu=>k146 hu p14
   let p23:=nn (fun hu=>k10 hu p21 p22)
   let p24:=fun hu=>k138 p23 hu
   let p25:=fun hu=>k202 hu a3
   let p26:=nn (fun hu=>k22 p24 hu p25)
   let p27:=nn (fun hu=>k565 p13 p12 p21 hu)
   let p28:=fun hu=>k680 p27 hu
   let p29:=fun hu=>k264 hu p10
   let p30:=nn (fun hu=>k736 hu a4 p12 p5 p7 p29 a0 p25)
   let p31:=fun hu=>k329 hu p30
   let p32:=fun hu=>k665 hu p25 p28 p31
   let p33:=fun hu=>k302 hu p27
   let p34:=nn (fun hu=>k51 p32 hu p33)
   k192 p26 p34
  have k756:c 41 ≠ 0 → c 41 ≠ 1 → c 2 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k72 a0 a1 hu)
   let p1:=fun hu=>k356 p0 hu
   let p2:=nn (fun hu=>k753 hu p0 p1 a2 a3)
   let p3:=fun hu=>k325 hu p2
   let p4:=nn (fun hu=>k670 p3 hu)
   let p5:=fun hu=>k323 p4 hu
   let p6:=fun hu=>k747 hu a2
   let p7:=fun hu=>k161 hu p0
   let p8:=fun hu=>k415 hu a2 p6 p7
   let p9:=fun hu=>k278 hu p0
   let p10:=fun hu=>k202 hu p0
   let p11:=fun hu=>k754 hu p5 p8 p9 p10 p1 a2
   let p12:=fun hu=>k217 hu p2
   let p13:=nn (fun hu=>k755 hu p11 p12 p0 p6 a3)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k726 hu)
   let p16:=nn (fun hu=>k683 p0 hu p14 p15)
   let p17:=fun hu=>k272 hu p16
   let p18:=fun hu=>k732 hu
   let p19:=fun hu=>k485 hu p17 a2 p18
   let p20:=fun hu=>k728 hu
   let p21:=nn (fun hu=>k30 hu p19 p20)
   let p22:=nn (fun hu=>k44 hu p14 p9)
   let p23:=fun hu=>k279 p22 hu
   let p24:=nn (fun hu=>k674 p23 hu)
   let p25:=fun hu=>k685 hu a3 p24 p7 p19
   let p26:=fun hu=>k120 hu p16
   let p27:=fun hu=>k29 p13 hu
   let p28:=nn (fun hu=>k607 p2 hu p27)
   let p29:=fun hu=>k625 hu p28 p25
   let p30:=fun hu=>k656 p26 p11 p7 a3 hu p19 p29
   k666 p21 p25 p11 p30 p28
  have k757:c 39 = 0 → c 55 ≠ 1 → c 41 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu a2
   let p1:=fun hu=>k159 hu a2
   let p2:=fun hu=>k664 hu a3 p1 a0
   let p3:=nn (fun hu=>k44 p0 hu p2)
   let p4:=fun hu=>k280 p3 hu
   let p5:=nn (fun hu=>k674 hu p4)
   let p6:=nn (fun hu=>k662 a2 p5 hu a1 a0)
   let p7:=fun hu=>k329 hu a0
   let p8:=nn (fun hu=>k721 a2 hu)
   let p9:=nn (fun hu=>k679 a2 hu a1 p8)
   let p10:=fun hu=>k196 p9 hu
   let p11:=nn (fun hu=>k61 p7 hu p10)
   k314 p6 p11
  have k758:c 60 = 0 → c 32 ≠ 1 → c 39 ≠ 0 → c 10 = 2 → c 55 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k264 hu a0
   let p1:=fun hu=>k196 a3 hu
   let p2:=fun hu=>k383 hu a0
   let p3:=nn (fun hu=>k91 p2 a4 hu)
   let p4:=nn (fun hu=>k647 hu a2 p1 a5 p3 p0 a1)
   let p5:=fun hu=>k105 p4 hu
   let p6:=fun hu=>k731 hu
   let p7:=fun hu=>k382 hu p3
   let p8:=fun hu=>k568 hu p7
   let p9:=fun hu=>k727 hu
   let p10:=nn (fun hu=>k456 hu a3 p6 p8 p9)
   let p11:=fun hu=>k183 hu p10
   let p12:=nn (fun hu=>k21 hu p11 p9)
   let p13:=fun hu=>k188 p12 hu
   let p14:=fun hu=>k108 p4 hu
   let p15:=nn (fun hu=>k57 p14 a1 hu)
   let p16:=fun hu=>k318 p15 hu
   let p17:=nn (fun hu=>k96 p13 hu p16)
   let p18:=fun hu=>k295 hu p17
   let p19:=nn (fun hu=>k48 p5 p18 hu)
   let p20:=fun hu=>k260 hu p19
   let p21:=nn (fun hu=>k37 p0 hu p20)
   let p22:=fun hu=>k171 hu p21
   let p23:=fun hu=>k293 p19 hu
   let p24:=fun hu=>k99 p4 hu
   let p25:=fun hu=>k530 hu p22 p23 p24
   k582 p25 p22 a5 p3
  have k759:c 59 = 2 → c 26 ≠ 0 → c 32 ≠ 1 → c 39 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k48 a1 hu p3)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k2 p2 p5 hu)
   let p7:=fun hu=>k313 p1 hu
   let p8:=nn (fun hu=>k585 a4 p7 hu a3)
   k104 p6 p8
  have k760:c 50 = 1 → c 25 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k285 p1 hu
   let p3:=nn (fun hu=>k568 a0 hu)
   let p4:=fun hu=>k362 hu p3
   k76 p2 a2 p4
  have k761:c 21 = 0 → c 59 ≠ 0 → c 32 ≠ 1 → c 39 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=fun hu=>k730 hu
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k258 a0 hu
   let p4:=fun hu=>k759 hu p3 a2 a3 a4
   let p5:=nn (fun hu=>k96 a1 hu p4)
   k341 p2 p5
  have k762:c 26 ≠ 1 → c 31 = 1 → c 26 ≠ 2 → c 21 ≠ 0 → c 32 ≠ 1 → c 39 ≠ 0 → c 36 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k48 hu a0 a2)
   let p1:=fun hu=>k105 hu p0
   let p2:=nn (fun hu=>k645 hu p1 a5 a6 a4)
   let p3:=nn (fun hu=>k453 p2 hu p1)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k581 hu a0 p2 a3
   k475 a1 p4 a7 p5
  have k763:c 26 = 1 → c 59 ≠ 0 → c 32 ≠ 1 → c 39 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=fun hu=>k49 hu a0
   let p2:=fun hu=>k759 hu p1 a2 a3 a4
   k96 a1 p0 p2
  have k764:c 32 ≠ 1 → c 39 ≠ 0 → c 10 = 2 → c 55 ≠ 1 → c 47 ≠ 0 → c 24 ≠ 0 → c 41 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k731 hu
   let p1:=fun hu=>k758 hu a0 a1 a2 a3 a7
   let p2:=nn (fun hu=>k674 p1 hu)
   let p3:=fun hu=>k280 hu p2
   let p4:=nn (fun hu=>k44 a5 p3 hu)
   let p5:=fun hu=>k275 p4 hu
   let p6:=fun hu=>k364 hu p2
   let p7:=fun hu=>k760 hu p5 p6
   let p8:=fun hu=>k727 hu
   let p9:=nn (fun hu=>k456 hu a2 p0 p7 p8)
   let p10:=fun hu=>k183 hu p9
   let p11:=nn (fun hu=>k21 hu p10 p8)
   let p12:=fun hu=>k188 p11 hu
   let p13:=fun hu=>k196 a2 hu
   let p14:=fun hu=>k763 hu p12 a0 a1 p13
   let p15:=fun hu=>k761 hu p12 a0 a1 p13
   let p16:=fun hu=>k265 hu p2
   let p17:=nn (fun hu=>k37 p15 p16 hu)
   let p18:=fun hu=>k260 p17 hu
   let p19:=fun hu=>k762 p14 hu p18 p15 a0 a1 p13 a7
   let p20:=fun hu=>k163 hu p2
   let p21:=fun hu=>k610 hu p20 a4 a7 a6
   let p22:=nn (fun hu=>k55 hu p19 p21)
   let p23:=fun hu=>k310 p22 hu
   let p24:=nn (fun hu=>k48 hu p14 p18)
   let p25:=fun hu=>k105 hu p24
   let p26:=fun hu=>k647 p25 a1 p13 a7 hu p15 a0
   k91 p23 a3 p26
  have k765:c 39 ≠ 0 → c 10 = 2 → c 23 ≠ 0 → c 55 ≠ 1 → c 47 ≠ 0 → c 24 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k764 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k298 hu p0
   let p2:=fun hu=>k731 hu
   let p3:=fun hu=>k727 hu
   let p4:=nn (fun hu=>k456 p1 a1 p2 hu p3)
   let p5:=nn (fun hu=>k568 p4 hu)
   let p6:=fun hu=>k382 p5 hu
   let p7:=nn (fun hu=>k91 hu a3 p6)
   let p8:=fun hu=>k383 p7 hu
   let p9:=nn (fun hu=>k674 p8 hu)
   let p10:=fun hu=>k280 hu p9
   let p11:=nn (fun hu=>k44 a5 p10 hu)
   let p12:=fun hu=>k364 hu p9
   let p13:=nn (fun hu=>k760 p4 hu p12)
   k275 p11 p13
  have k766:c 55 ≠ 1 → c 41 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k757 hu a0 a1 a2
   let p1:=fun hu=>k747 hu a2
   let p2:=fun hu=>k354 a1 hu
   let p3:=fun hu=>k276 hu a1
   let p4:=fun hu=>k74 a1 hu
   let p5:=fun hu=>k765 p0 hu p1 a0 p2 p3 p4
   let p6:=nn (fun hu=>k721 a1 hu)
   k679 a1 p5 a0 p6
  have k767:c 59 = 0 → c 55 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k740 a0 hu a1
   let p1:=fun hu=>k375 hu a1
   let p2:=nn (fun hu=>k672 p1 hu)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k5 hu p0 p3)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k311 hu a1
   let p7:=nn (fun hu=>k748 a0 hu a1)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k42 a2 p8 hu)
   let p10:=fun hu=>k272 p9 hu
   k55 p5 p6 p10
  have k768:c 59 = 2 → c 36 ≠ 2 → c 55 = 1 → c 47 ≠ 0 → c 10 ≠ 0 → c 6 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k384 a2 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k750 hu a2 a6
   let p4:=fun hu=>k318 hu a0
   let p5:=nn (fun hu=>k57 hu p3 p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=nn (fun hu=>k641 p6 a4 hu a2 p1 a1 p3)
   let p8:=fun hu=>k664 hu a6 a5 p7
   let p9:=nn (fun hu=>k44 p2 hu p8)
   let p10:=fun hu=>k487 hu a1 p6 p3
   let p11:=nn (fun hu=>k22 a4 p10 hu)
   let p12:=fun hu=>k747 hu a6
   let p13:=nn (fun hu=>k745 a0 p3 p12 a2 p8 hu)
   let p14:=fun hu=>k219 hu p13
   let p15:=fun hu=>k243 hu a2
   let p16:=nn (fun hu=>k668 p15 hu)
   let p17:=fun hu=>k242 p16 hu
   let p18:=nn (fun hu=>k458 p9 p11 p14 hu p17)
   let p19:=fun hu=>k140 hu p11
   k488 p18 p19 p10 p6
  have k769:c 39 = 0 → c 55 = 1 → c 47 ≠ 0 → c 6 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k603 a0 a2 hu)
   let p1:=fun hu=>k750 hu a1 a4
   let p2:=fun hu=>k664 hu a4 a3 a0
   let p3:=fun hu=>k747 hu a4
   let p4:=nn (fun hu=>k751 a0 p1 a1 p2 hu p3)
   k219 p0 p4
  have k770:c 36 ≠ 2 → c 55 = 1 → c 47 ≠ 0 → c 10 ≠ 0 → c 6 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k747 hu a5
   let p1:=fun hu=>k767 hu a1 p0
   let p2:=fun hu=>k768 hu a0 a1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k96 p1 hu p2)
   let p4:=fun hu=>k189 hu p3
   let p5:=fun hu=>k727 hu
   let p6:=nn (fun hu=>k21 hu p4 p5)
   let p7:=fun hu=>k769 hu a1 a2 a4 a5
   let p8:=fun hu=>k384 a1 hu
   let p9:=nn (fun hu=>k674 hu p8)
   let p10:=fun hu=>k750 hu a1 a5
   let p11:=nn (fun hu=>k641 hu a3 p7 a1 p9 a0 p10)
   k182 p6 p11
  have k771:c 46 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k79 a1 hu a0)
   let p1:=fun hu=>k352 hu p0
   let p2:=fun hu=>k133 hu p0
   let p3:=nn (fun hu=>k756 hu p1 p2 a0)
   let p4:=nn (fun hu=>k766 hu p3 p2)
   let p5:=fun hu=>k384 p4 hu
   let p6:=nn (fun hu=>k674 hu p5)
   let p7:=fun hu=>k264 hu p6
   let p8:=fun hu=>k747 hu p2
   let p9:=fun hu=>k354 p3 hu
   let p10:=fun hu=>k200 hu p3
   let p11:=fun hu=>k159 hu p3
   let p12:=nn (fun hu=>k770 hu p4 p9 p10 p11 p2)
   let p13:=fun hu=>k750 hu p4 p2
   let p14:=fun hu=>k492 p12 p13 hu
   let p15:=nn (fun hu=>k660 p4 p8 hu p14)
   let p16:=fun hu=>k175 p15 hu
   let p17:=fun hu=>k732 hu
   let p18:=fun hu=>k485 hu p16 p2 p17
   let p19:=fun hu=>k767 hu p4 p8
   let p20:=fun hu=>k64 hu p12
   let p21:=fun hu=>k196 hu p12
   let p22:=fun hu=>k744 hu p13 p20 p8 p4 p21
   let p23:=nn (fun hu=>k96 p19 p22 hu)
   let p24:=fun hu=>k375 hu p4
   let p25:=nn (fun hu=>k672 p24 hu)
   let p26:=fun hu=>k122 hu p25
   let p27:=fun hu=>k416 hu p26
   let p28:=nn (fun hu=>k12 p27 hu p14)
   let p29:=fun hu=>k100 hu p28
   k567 p4 p7 p18 p23 p20 p29
  have k772:c 36 = 2 → c 2 ≠ 1 → c 55 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k750 hu a2 a1
   let p1:=fun hu=>k315 hu a0
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k254 hu a0
   let p5:=fun hu=>k472 hu p3 p4
   let p6:=fun hu=>k64 hu a0
   let p7:=fun hu=>k384 a2 hu
   let p8:=nn (fun hu=>k674 hu p7)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k675 hu p5 p3 p0 a2 p6 p9)
   let p11:=fun hu=>k747 hu a1
   let p12:=nn (fun hu=>k660 a2 p11 hu p5)
   let p13:=fun hu=>k175 p12 hu
   let p14:=fun hu=>k732 hu
   k485 p10 p13 a1 p14
  have k773:c 2 ≠ 1 → c 55 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k384 a1 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k772 hu a0 a1
   let p4:=fun hu=>k371 a2 hu
   let p5:=nn (fun hu=>k673 hu p4)
   let p6:=fun hu=>k372 hu p5
   let p7:=fun hu=>k134 hu a2
   let p8:=nn (fun hu=>k7 hu a0 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=nn (fun hu=>k770 p3 a1 p6 hu p9 a0)
   let p11:=fun hu=>k200 p10 hu
   let p12:=fun hu=>k353 hu a2
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k277 hu p13
   let p15:=nn (fun hu=>k44 p2 p14 hu)
   let p16:=fun hu=>k275 p15 hu
   let p17:=fun hu=>k138 hu p10
   let p18:=fun hu=>k23 p10 hu
   let p19:=fun hu=>k769 hu a1 p6 p9 a0
   let p20:=fun hu=>k24 p10 hu
   let p21:=fun hu=>k191 p10 hu
   let p22:=fun hu=>k750 hu a1 a0
   let p23:=nn (fun hu=>k629 p3 p20 hu p21 p22)
   let p24:=fun hu=>k330 p23 hu
   let p25:=nn (fun hu=>k68 p19 p24 hu)
   let p26:=fun hu=>k345 hu p25
   let p27:=fun hu=>k403 hu p17 p18 p26
   k704 p16 p27 p21 p18 a1
  have k774:c 10 = 0 → c 36 ≠ 2 → c 39 ≠ 0 → c 32 ≠ 1 → c 55 = 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k384 a4 hu
   let p1:=nn (fun hu=>k674 hu p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k200 a0 hu
   let p4:=nn (fun hu=>k72 p3 hu a5)
   let p5:=fun hu=>k277 hu p4
   let p6:=nn (fun hu=>k44 p2 p5 hu)
   let p7:=fun hu=>k275 p6 hu
   let p8:=fun hu=>k138 hu a0
   let p9:=fun hu=>k23 a0 hu
   let p10:=fun hu=>k24 a0 hu
   let p11:=fun hu=>k191 a0 hu
   let p12:=nn (fun hu=>k629 a1 p10 hu p11 a3)
   let p13:=fun hu=>k330 p12 hu
   let p14:=nn (fun hu=>k68 a2 p13 hu)
   let p15:=fun hu=>k345 hu p14
   let p16:=fun hu=>k403 hu p8 p9 p15
   k704 p7 p16 p11 p9 a4
  have k775:c 32 ≠ 1 → c 5 = 2 → c 59 ≠ 0 → c 55 = 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k492 hu a0 a1
   let p1:=fun hu=>k625 a1 hu a0
   let p2:=fun hu=>k774 hu p0 p1 a0 a3 a4
   let p3:=fun hu=>k384 a3 hu
   let p4:=nn (fun hu=>k674 hu p3)
   let p5:=nn (fun hu=>k641 hu p2 p1 a3 p4 p0 a0)
   let p6:=fun hu=>k182 hu p5
   let p7:=fun hu=>k727 hu
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k189 p8 hu
   let p10:=fun hu=>k297 p5 hu
   let p11:=nn (fun hu=>k57 p10 a0 hu)
   let p12:=fun hu=>k318 p11 hu
   k96 a2 p9 p12
  have k776:c 55 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a0
   let p1:=fun hu=>k384 a0 hu
   let p2:=nn (fun hu=>k674 hu p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=nn (fun hu=>k773 hu a0 a1)
   let p5:=fun hu=>k124 p4 hu
   let p6:=nn (fun hu=>k14 p3 p5 hu)
   let p7:=fun hu=>k158 p6 hu
   let p8:=nn (fun hu=>k55 hu p0 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=fun hu=>k375 hu a0
   let p11:=nn (fun hu=>k672 p10 hu)
   let p12:=fun hu=>k122 hu p11
   let p13:=nn (fun hu=>k5 p9 hu p12)
   let p14:=fun hu=>k270 hu p8
   let p15:=fun hu=>k130 p4 hu
   let p16:=nn (fun hu=>k42 p14 p15 hu)
   let p17:=fun hu=>k175 hu p16
   let p18:=fun hu=>k416 hu p12
   let p19:=nn (fun hu=>k566 p13 p17 hu p18)
   let p20:=nn (fun hu=>k660 a0 p14 p17 hu)
   let p21:=fun hu=>k767 hu a0 p14
   let p22:=fun hu=>k353 hu a1
   let p23:=nn (fun hu=>k775 hu p20 p21 a0 p22)
   let p24:=fun hu=>k109 hu p23
   let p25:=nn (fun hu=>k408 p19 p24 p18 hu)
   let p26:=fun hu=>k317 p23 hu
   let p27:=nn (fun hu=>k96 p21 p26 hu)
   k296 p25 p27
  have k777:c 55 = 2 → c 32 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k298 hu a1
   let p1:=fun hu=>k731 hu
   let p2:=fun hu=>k382 hu a0
   let p3:=fun hu=>k568 hu p2
   let p4:=fun hu=>k727 hu
   let p5:=fun hu=>k456 p0 hu p1 p3 p4
   let p6:=nn (fun hu=>k684 a0 hu p5 a1)
   let p7:=fun hu=>k92 hu a0
   let p8:=fun hu=>k680 hu a1
   let p9:=fun hu=>k571 hu p7 p8 p5
   let p10:=fun hu=>k353 hu a2
   let p11:=nn (fun hu=>k72 p9 hu p10)
   k277 p6 p11
  have k778:c 10 ≠ 2 → c 32 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k776 hu a2
   let p1:=fun hu=>k680 hu a1
   let p2:=fun hu=>k571 hu p0 p1 a0
   let p3:=fun hu=>k353 hu a2
   let p4:=nn (fun hu=>k72 p2 hu p3)
   let p5:=fun hu=>k201 hu p4
   let p6:=nn (fun hu=>k22 hu p5 a0)
   let p7:=nn (fun hu=>k632 a2 p2 hu)
   let p8:=nn (fun hu=>k538 hu p0 p7 p4 a1)
   k191 p6 p8
  have k779:c 24 = 0 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k27 p0 a1 hu)
   let p2:=fun hu=>k276 a0 hu
   let p3:=nn (fun hu=>k632 a2 p2 hu)
   k219 p1 p3
  have k780:c 32 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k776 hu a1
   let p1:=fun hu=>k777 hu a0 a1
   let p2:=nn (fun hu=>k91 hu p0 p1)
   let p3:=fun hu=>k383 p2 hu
   let p4:=nn (fun hu=>k674 p3 hu)
   let p5:=fun hu=>k280 hu p4
   let p6:=fun hu=>k298 hu a0
   let p7:=nn (fun hu=>k778 hu a0 a1)
   let p8:=fun hu=>k731 hu
   let p9:=fun hu=>k727 hu
   let p10:=nn (fun hu=>k456 p6 p7 p8 hu p9)
   let p11:=fun hu=>k364 hu p4
   let p12:=nn (fun hu=>k760 p10 hu p11)
   let p13:=fun hu=>k275 hu p12
   let p14:=nn (fun hu=>k44 hu p5 p13)
   let p15:=fun hu=>k140 hu p7
   let p16:=fun hu=>k46 hu p12
   let p17:=nn (fun hu=>k466 p10 p15 hu p16)
   let p18:=fun hu=>k212 hu p17
   k779 p14 p18 a1
  have k781:c 59 ≠ 0 → c 21 ≠ 1 → c 8 ≠ 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k761 hu a0 a5 a3 a4
   let p1:=nn (fun hu=>k37 p0 a1 hu)
   let p2:=fun hu=>k172 hu p1
   let p3:=nn (fun hu=>k19 a2 hu p2)
   let p4:=fun hu=>k763 hu a0 a5 a3 a4
   let p5:=fun hu=>k581 p3 p4 hu p0
   let p6:=fun hu=>k260 p1 hu
   let p7:=nn (fun hu=>k48 hu p4 p6)
   let p8:=fun hu=>k105 hu p7
   k645 p5 p8 a3 a4 a5
  have k782:c 33 = 1 → c 24 ≠ 0 → c 10 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k776 hu a3
   let p1:=fun hu=>k320 a0 hu
   let p2:=fun hu=>k199 a2 hu
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k343 p3 hu
   let p5:=fun hu=>k371 a3 hu
   let p6:=nn (fun hu=>k673 hu p5)
   let p7:=fun hu=>k372 hu p6
   let p8:=fun hu=>k202 a2 hu
   let p9:=nn (fun hu=>k765 p4 a2 hu p0 p7 a1 p8)
   let p10:=fun hu=>k223 hu p9
   let p11:=fun hu=>k728 hu
   let p12:=nn (fun hu=>k30 p10 hu p11)
   let p13:=fun hu=>k221 p12 hu
   let p14:=fun hu=>k173 hu p9
   let p15:=fun hu=>k196 a2 hu
   let p16:=fun hu=>k780 hu a3
   let p17:=nn (fun hu=>k781 hu p13 p14 p4 p15 p16)
   let p18:=fun hu=>k188 hu p17
   let p19:=fun hu=>k727 hu
   let p20:=nn (fun hu=>k21 p18 hu p19)
   let p21:=fun hu=>k183 p20 hu
   let p22:=fun hu=>k731 hu
   let p23:=nn (fun hu=>k456 p21 a2 p22 hu p19)
   let p24:=nn (fun hu=>k568 p23 hu)
   let p25:=fun hu=>k382 p24 hu
   let p26:=nn (fun hu=>k91 hu p0 p25)
   let p27:=fun hu=>k383 p26 hu
   let p28:=fun hu=>k142 hu a0
   let p29:=fun hu=>k180 p20 hu
   let p30:=nn (fun hu=>k34 p22 p29 hu)
   let p31:=fun hu=>k247 p30 hu
   let p32:=fun hu=>k570 hu p1 p28 p7 p0 p31
   let p33:=nn (fun hu=>k44 a1 hu p32)
   let p34:=fun hu=>k280 p33 hu
   k674 p27 p34
  have k783:c 28 ≠ 1 → c 33 ≠ 1 → c 10 = 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k731 hu
   let p1:=fun hu=>k727 hu
   let p2:=nn (fun hu=>k456 a0 a2 p0 hu p1)
   let p3:=nn (fun hu=>k568 p2 hu)
   let p4:=fun hu=>k382 p3 hu
   let p5:=nn (fun hu=>k91 hu a3 p4)
   let p6:=fun hu=>k383 p5 hu
   let p7:=fun hu=>k140 hu a2
   let p8:=nn (fun hu=>k466 p2 p7 a1 hu)
   let p9:=fun hu=>k46 p8 hu
   let p10:=nn (fun hu=>k760 p2 p9 hu)
   let p11:=fun hu=>k364 p10 hu
   k674 p6 p11
  have k784:c 39 = 0 → c 24 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k371 a2 hu
   let p1:=nn (fun hu=>k673 hu p0)
   let p2:=fun hu=>k372 hu p1
   let p3:=nn (fun hu=>k603 a0 p2 hu)
   let p4:=fun hu=>k210 p3 hu
   let p5:=fun hu=>k322 hu a0
   let p6:=nn (fun hu=>k670 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k632 a2 hu p7)
   let p9:=fun hu=>k780 hu a2
   let p10:=fun hu=>k776 hu a2
   let p11:=fun hu=>k662 p8 hu p9 p10 a0
   let p12:=nn (fun hu=>k674 p11 hu)
   let p13:=fun hu=>k280 hu p12
   let p14:=fun hu=>k353 hu a2
   let p15:=nn (fun hu=>k725 p14 hu)
   let p16:=nn (fun hu=>k679 p8 hu p10 p15)
   let p17:=fun hu=>k140 hu p16
   let p18:=fun hu=>k25 hu p16
   let p19:=fun hu=>k782 hu a1 p16 a2
   let p20:=nn (fun hu=>k783 hu p19 p16 p10)
   let p21:=fun hu=>k52 hu p20
   let p22:=fun hu=>k488 hu p17 p18 p21
   let p23:=fun hu=>k24 hu p16
   let p24:=fun hu=>k73 p8 hu
   k560 p4 p13 p22 p17 p23 p24
  have k785:c 24 ≠ 0 → c 10 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k784 hu a0 a2
   let p1:=fun hu=>k776 hu a2
   let p2:=fun hu=>k371 a2 hu
   let p3:=nn (fun hu=>k673 hu p2)
   let p4:=fun hu=>k372 hu p3
   let p5:=fun hu=>k202 a1 hu
   let p6:=nn (fun hu=>k765 p0 a1 hu p1 p4 a0 p5)
   let p7:=fun hu=>k223 hu p6
   let p8:=fun hu=>k728 hu
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k782 hu a0 a1 a2
   let p11:=nn (fun hu=>k783 hu p10 a1 p1)
   let p12:=fun hu=>k183 hu p11
   let p13:=fun hu=>k727 hu
   let p14:=nn (fun hu=>k21 hu p12 p13)
   let p15:=fun hu=>k188 p14 hu
   let p16:=fun hu=>k173 hu p6
   let p17:=fun hu=>k196 a1 hu
   let p18:=fun hu=>k780 hu a2
   let p19:=nn (fun hu=>k781 p15 hu p16 p0 p17 p18)
   k221 p9 p19
  have k786:c 10 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k785 hu a0 a1)
   let p1:=nn (fun hu=>k779 p0 hu a1)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k273 p0 hu
   let p4:=fun hu=>k193 a0 hu
   let p5:=fun hu=>k25 hu a0
   let p6:=fun hu=>k202 a0 hu
   let p7:=nn (fun hu=>k725 p6 hu)
   let p8:=nn (fun hu=>k478 hu p2 p3 p4 p5 p7)
   let p9:=fun hu=>k183 hu p8
   let p10:=fun hu=>k727 hu
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k188 p11 hu
   let p13:=fun hu=>k780 hu a1
   let p14:=fun hu=>k371 a1 hu
   let p15:=nn (fun hu=>k673 hu p14)
   let p16:=fun hu=>k372 hu p15
   let p17:=fun hu=>k29 p1 hu
   let p18:=fun hu=>k603 hu p16 p17
   let p19:=fun hu=>k196 a0 hu
   let p20:=fun hu=>k763 hu p12 p13 p18 p19
   let p21:=fun hu=>k761 hu p12 p13 p18 p19
   let p22:=fun hu=>k279 p0 hu
   let p23:=nn (fun hu=>k674 p22 hu)
   let p24:=fun hu=>k265 hu p23
   let p25:=nn (fun hu=>k37 p21 p24 hu)
   let p26:=fun hu=>k260 p25 hu
   let p27:=nn (fun hu=>k781 p12 p24 hu p18 p19 p13)
   let p28:=fun hu=>k173 p27 hu
   let p29:=fun hu=>k762 p20 hu p26 p21 p13 p18 p19 p28
   let p30:=fun hu=>k276 p0 hu
   let p31:=nn (fun hu=>k72 p30 hu p6)
   let p32:=fun hu=>k160 hu p31
   let p33:=fun hu=>k610 hu p32 p16 p28 p6
   let p34:=nn (fun hu=>k55 hu p29 p33)
   let p35:=fun hu=>k310 p34 hu
   let p36:=fun hu=>k776 hu a1
   let p37:=nn (fun hu=>k48 hu p20 p26)
   let p38:=fun hu=>k105 hu p37
   let p39:=fun hu=>k647 p38 p18 p19 p28 hu p21 p13
   k91 p35 p36 p39
  have k787:c 59 ≠ 0 → c 24 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k780 hu a2
   let p1:=fun hu=>k276 a1 hu
   let p2:=nn (fun hu=>k632 a2 p1 hu)
   let p3:=fun hu=>k82 hu p2
   let p4:=nn (fun hu=>k779 a1 hu a2)
   let p5:=fun hu=>k29 p4 hu
   let p6:=fun hu=>k603 hu p3 p5
   let p7:=fun hu=>k215 p4 hu
   let p8:=nn (fun hu=>k68 p6 p7 hu)
   let p9:=fun hu=>k331 hu p8
   let p10:=fun hu=>k763 hu a0 p0 p6 p9
   let p11:=fun hu=>k761 hu a0 p0 p6 p9
   let p12:=fun hu=>k279 a1 hu
   let p13:=nn (fun hu=>k674 p12 hu)
   let p14:=fun hu=>k265 hu p13
   let p15:=nn (fun hu=>k37 p11 p14 hu)
   let p16:=fun hu=>k260 p15 hu
   let p17:=nn (fun hu=>k781 a0 p14 hu p6 p9 p0)
   let p18:=fun hu=>k173 p17 hu
   let p19:=fun hu=>k762 p10 hu p16 p11 p0 p6 p9 p18
   let p20:=fun hu=>k353 hu a2
   let p21:=nn (fun hu=>k72 p1 hu p20)
   let p22:=fun hu=>k160 hu p21
   let p23:=fun hu=>k610 hu p22 p3 p18 p20
   let p24:=nn (fun hu=>k55 hu p19 p23)
   let p25:=fun hu=>k776 hu a2
   let p26:=fun hu=>k201 hu p21
   let p27:=fun hu=>k786 hu a2
   let p28:=nn (fun hu=>k22 hu p26 p27)
   let p29:=fun hu=>k194 p28 hu
   let p30:=nn (fun hu=>k585 p9 p29 hu p6)
   let p31:=fun hu=>k583 p10 p18 p30 hu p11
   let p32:=nn (fun hu=>k91 hu p25 p31)
   k310 p24 p32
  have k788:c 59 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k188 hu a0
   let p1:=fun hu=>k727 hu
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k316 hu a0
   let p5:=fun hu=>k780 hu a1
   let p6:=nn (fun hu=>k57 p4 p5 hu)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k51 hu p3 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k786 hu a1
   let p11:=fun hu=>k776 hu a1
   let p12:=fun hu=>k353 hu a1
   let p13:=nn (fun hu=>k725 p12 hu)
   let p14:=fun hu=>k679 hu p10 p11 p13
   let p15:=nn (fun hu=>k72 p14 hu p12)
   let p16:=fun hu=>k201 hu p15
   k22 p9 p16 p10
  have k789:c 36 ≠ 2 → c 0 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k786 hu a2
   let p1:=fun hu=>k776 hu a2
   let p2:=fun hu=>k353 hu a2
   let p3:=nn (fun hu=>k725 p2 hu)
   let p4:=fun hu=>k679 hu p0 p1 p3
   let p5:=nn (fun hu=>k72 p4 hu p2)
   let p6:=fun hu=>k201 hu p5
   let p7:=nn (fun hu=>k22 hu p6 p0)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k788 hu a2
   let p10:=fun hu=>k787 p9 hu a2
   let p11:=fun hu=>k784 hu p10 a2
   let p12:=nn (fun hu=>k585 a0 p8 hu p11)
   let p13:=nn (fun hu=>k453 p12 hu a1)
   let p14:=fun hu=>k13 hu p13
   let p15:=fun hu=>k104 hu p12
   let p16:=nn (fun hu=>k2 a1 hu p15)
   let p17:=fun hu=>k371 a2 hu
   let p18:=nn (fun hu=>k673 hu p17)
   let p19:=fun hu=>k372 hu p18
   let p20:=fun hu=>k780 hu a2
   let p21:=fun hu=>k761 hu p9 p20 p11 a0
   let p22:=nn (fun hu=>k615 p12 p14 p1 p16 p19 hu p21 p2)
   let p23:=fun hu=>k223 hu p22
   let p24:=fun hu=>k728 hu
   let p25:=nn (fun hu=>k30 p23 hu p24)
   let p26:=fun hu=>k173 hu p22
   let p27:=nn (fun hu=>k781 p9 hu p26 p11 a0 p20)
   k221 p25 p27
  have k790:c 38 ≠ 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k786 hu a1
   let p1:=fun hu=>k776 hu a1
   let p2:=fun hu=>k353 hu a1
   let p3:=nn (fun hu=>k725 p2 hu)
   let p4:=fun hu=>k679 hu p0 p1 p3
   let p5:=nn (fun hu=>k72 p4 hu p2)
   let p6:=fun hu=>k201 hu p5
   let p7:=nn (fun hu=>k22 hu p6 p0)
   let p8:=fun hu=>k138 hu p7
   let p9:=fun hu=>k788 hu a1
   let p10:=fun hu=>k787 p9 hu a1
   let p11:=fun hu=>k277 hu p5
   let p12:=nn (fun hu=>k44 p10 p11 hu)
   let p13:=fun hu=>k210 hu p12
   let p14:=fun hu=>k371 a1 hu
   let p15:=nn (fun hu=>k673 hu p14)
   let p16:=fun hu=>k372 hu p15
   let p17:=fun hu=>k563 hu p13 a0 p16
   let p18:=fun hu=>k197 p7 hu
   let p19:=nn (fun hu=>k67 p18 a0 hu)
   let p20:=fun hu=>k321 hu p19
   let p21:=nn (fun hu=>k58 p17 hu p20)
   let p22:=fun hu=>k142 hu p21
   let p23:=nn (fun hu=>k10 p8 p22 hu)
   let p24:=nn (fun hu=>k570 p12 a0 p22 p16 p1 hu)
   k149 p23 p24
  have k791:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k788 hu a0
   let p1:=fun hu=>k780 hu a0
   let p2:=fun hu=>k787 p0 hu a0
   let p3:=fun hu=>k784 hu p2 a0
   let p4:=nn (fun hu=>k790 hu a0)
   let p5:=fun hu=>k344 p4 hu
   let p6:=nn (fun hu=>k68 p3 p5 hu)
   let p7:=fun hu=>k331 hu p6
   let p8:=fun hu=>k761 hu p0 p1 p3 p7
   let p9:=nn (fun hu=>k789 p7 hu a0)
   let p10:=fun hu=>k105 p9 hu
   let p11:=fun hu=>k763 hu p0 p1 p3 p7
   let p12:=nn (fun hu=>k48 p10 p11 hu)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k37 p8 hu p13)
   let p15:=fun hu=>k265 p14 hu
   let p16:=nn (fun hu=>k674 hu p15)
   let p17:=fun hu=>k383 hu p16
   let p18:=fun hu=>k776 hu a0
   let p19:=fun hu=>k198 hu p4
   let p20:=fun hu=>k786 hu a0
   let p21:=nn (fun hu=>k22 hu p19 p20)
   let p22:=fun hu=>k194 p21 hu
   let p23:=nn (fun hu=>k585 p7 p22 hu p3)
   let p24:=fun hu=>k581 hu p11 p23 p8
   let p25:=fun hu=>k293 p12 hu
   let p26:=fun hu=>k99 p9 hu
   let p27:=fun hu=>k530 hu p24 p25 p26
   let p28:=fun hu=>k221 hu p14
   let p29:=fun hu=>k728 hu
   let p30:=nn (fun hu=>k30 hu p28 p29)
   let p31:=fun hu=>k223 p30 hu
   let p32:=fun hu=>k582 p27 p24 p31 hu
   k91 p17 p18 p32
  have k792:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k771 hu p0)
   k791 p1
  have k793:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k771 hu p0)
   k791 p1
  have k794:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k771 hu p0)
   k791 p1
  have k795:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k669 hu p0)
   k793 p1
  have k796:c 29 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k669 hu a0)
   k793 p0
  have k797:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k796 hu)
   let p1:=fun hu=>k732 hu
   let p2:=fun hu=>k226 a0 hu
   let p3:=nn (fun hu=>k88 p1 p2 hu)
   k307 p0 p3
  have k798:c 13 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k797 hu
   let p1:=fun hu=>k728 hu
   k30 a0 p0 p1
  have k799:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k165 a0 hu
   k798 p0
  have k800:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k799 hu
   let p1:=fun hu=>k127 a0 hu
   let p2:=fun hu=>k795 hu
   k17 p0 p1 p2
  have k801:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k792 hu
   let p1:=fun hu=>k800 hu
   k7 p0 p1 a0
  have k802:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k794 hu
   let p1:=fun hu=>k800 hu
   let p2:=fun hu=>k791 hu
   k756 p0 a0 p1 p2
  have k803:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k125 hu a0
   k801 p0
  have k804:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k74 hu a0
   let p1:=fun hu=>k75 hu a0
   let p2:=fun hu=>k353 a0 hu
   let p3:=nn (fun hu=>k756 p0 p1 hu p2)
   k800 p3
  have k805:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k160 a0 hu
   k802 p0
  have k806:c 6 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k805 hu
   let p1:=fun hu=>k803 hu
   k14 a0 p0 p1
  have k807:False :=
   let p0:=nn (fun hu=>k806 hu)
   let p1:=fun hu=>k732 hu
   let p2:=fun hu=>k800 hu
   let p3:=fun hu=>k797 hu
   let p4:=fun hu=>k804 hu
   k688 p0 p1 p2 p3 p4
  exact k807
