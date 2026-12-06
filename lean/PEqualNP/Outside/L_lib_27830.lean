import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27830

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

end PEqualNP.Outside.L_lib_27830

open PEqualNP.Outside.L_lib_27830 in
theorem PEqualNP.Outside.L_lib_27830 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 8), (0, 13), (0, 26), (0, 42), (1, 7), (1, 39), (1, 46), (1, 49), (2, 24), (2, 32), (2, 34), (3, 11), (3, 24), (3, 45), (3, 55), (4, 21), (4, 45), (4, 52), (4, 56), (5, 18), (5, 33), (5, 34), (5, 41), (6, 24), (6, 48), (6, 51), (7, 13), (7, 21), (7, 23), (7, 56), (8, 9), (8, 32), (8, 53), (9, 25), (9, 41), (10, 12), (10, 39), (10, 48), (10, 52), (10, 54), (10, 58), (11, 16), (11, 17), (11, 31), (12, 37), (12, 47), (12, 57), (13, 17), (14, 15), (14, 26), (14, 30), (14, 42), (15, 22), (15, 25), (16, 46), (16, 47), (16, 57), (17, 45), (17, 56), (17, 57), (18, 22), (18, 50), (18, 53), (19, 38), (19, 49), (19, 51), (20, 39), (20, 51), (20, 55), (21, 46), (21, 47), (22, 26), (22, 36), (23, 29), (23, 38), (23, 49), (24, 25), (24, 27), (25, 30), (25, 32), (25, 36), (25, 43), (26, 53), (27, 45), (27, 48), (27, 52), (28, 39), (28, 49), (28, 51), (29, 37), (29, 56), (29, 57), (30, 33), (31, 39), (31, 46), (31, 55), (33, 42), (33, 43), (34, 42), (34, 50), (35, 48), (35, 51), (35, 54), (36, 50), (37, 38), (37, 54), (37, 58), (38, 44), (40, 50), (40, 51), (40, 55), (41, 43), (41, 53), (41, 58), (44, 51), (44, 54), (47, 52)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 10) (col0 39) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 8), (0, 13), (0, 26), (0, 42), (1, 7), (1, 39), (1, 46), (1, 49), (2, 24), (2, 32), (2, 34), (3, 11), (3, 24), (3, 45), (3, 55), (4, 21), (4, 45), (4, 52), (4, 56), (5, 18), (5, 33), (5, 34), (5, 41), (6, 24), (6, 48), (6, 51), (7, 13), (7, 21), (7, 23), (7, 56), (8, 9), (8, 32), (8, 53), (9, 25), (9, 41), (10, 12), (10, 39), (10, 48), (10, 52), (10, 54), (10, 58), (11, 16), (11, 17), (11, 31), (12, 37), (12, 47), (12, 57), (13, 17), (14, 15), (14, 26), (14, 30), (14, 42), (15, 22), (15, 25), (16, 46), (16, 47), (16, 57), (17, 45), (17, 56), (17, 57), (18, 22), (18, 50), (18, 53), (19, 38), (19, 49), (19, 51), (20, 39), (20, 51), (20, 55), (21, 46), (21, 47), (22, 26), (22, 36), (23, 29), (23, 38), (23, 49), (24, 25), (24, 27), (25, 30), (25, 32), (25, 36), (25, 43), (26, 53), (27, 45), (27, 48), (27, 52), (28, 39), (28, 49), (28, 51), (29, 37), (29, 56), (29, 57), (30, 33), (31, 39), (31, 46), (31, 55), (33, 42), (33, 43), (34, 42), (34, 50), (35, 48), (35, 51), (35, 54), (36, 50), (37, 38), (37, 54), (37, 58), (38, 44), (40, 50), (40, 51), (40, 55), (41, 43), (41, 53), (41, 58), (44, 51), (44, 54), (47, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 39) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 10 = 0 := perm_left (col0 10) (col0 39)
  have cv0 : c 39 = 1 := perm_right (col0 10) (col0 39) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e117 := (peel h).1
  have k0 : c 10 ≠ 0 → False := fun h => h cu0
  have k1 : c 39 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k12 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k14 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k16 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k33 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k35 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k36 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k37 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k40 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k41 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k42 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k43 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k46 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k47 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k49 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k50 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k51 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k52 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k53 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k54 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k56 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k57 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k58 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k60 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k61 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k62 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k63 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k64 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k65 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k66 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k69 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k71 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k73 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k74 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k75 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k77 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k78 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k79 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k80 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k81 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k82 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k83 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k84 : c 20 = 0 → c 51 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k85 : c 20 = 2 → c 51 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k86 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k87 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k88 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k89 : c 25 = 0 → c 43 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k90 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k91 : c 25 = 2 → c 43 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k92 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k93 : c 14 = 1 → c 26 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k94 : c 14 = 2 → c 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k95 : c 10 = 0 → c 58 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k96 : c 4 = 0 → c 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k97 : c 4 = 1 → c 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k98 : c 4 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k99 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k100 : c 27 = 1 → c 45 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k101 : c 27 = 2 → c 45 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k102 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k103 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k104 : c 31 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k105 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k106 : c 18 = 0 → c 50 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k107 : c 18 = 1 → c 50 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k108 : c 18 = 2 → c 50 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k109 : c 7 = 0 → c 56 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k110 : c 7 = 1 → c 56 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k111 : c 7 = 2 → c 56 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k112 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k113 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k114 : c 2 = 0 → c 24 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k115 : c 2 = 2 → c 24 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k116 : c 37 = 1 → c 54 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k117 : c 37 = 2 → c 54 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k118 : c 12 = 1 → c 57 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k119 : c 12 = 2 → c 57 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k120 : c 23 = 0 → c 49 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k121 : c 23 = 1 → c 49 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k122 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k123 : c 37 = 1 → c 58 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k124 : c 37 = 2 → c 58 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k125 : c 29 = 0 → c 57 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k126 : c 29 = 1 → c 57 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k127 : c 29 = 2 → c 57 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k128 : c 6 = 0 → c 51 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k129 : c 6 = 1 → c 51 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k130 : c 6 = 2 → c 51 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k131 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k132 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k133 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k134 : c 8 = 0 → c 32 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k135 : c 8 = 1 → c 32 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k136 : c 8 = 2 → c 32 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k137 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k138 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k139 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k140 : c 1 = 0 → c 46 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k141 : c 1 = 2 → c 46 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k142 : c 9 = 0 → c 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k143 : c 9 = 1 → c 25 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k144 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k145 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k146 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k147 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k148 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k149 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k150 : c 1 = 0 → c 49 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k151 : c 1 = 2 → c 49 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k152 : c 17 = 0 → c 57 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k153 : c 17 = 1 → c 57 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k154 : c 17 = 2 → c 57 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k155 : c 14 = 0 → c 42 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k156 : c 14 = 1 → c 42 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k157 : c 14 = 2 → c 42 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k158 : c 12 = 1 → c 47 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k159 : c 12 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k160 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k161 : c 19 = 1 → c 49 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k162 : c 19 = 2 → c 49 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k163 : c 10 = 0 → c 48 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k164 : c 14 = 0 → c 30 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k165 : c 14 = 1 → c 30 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k166 : c 14 = 2 → c 30 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k167 : c 14 = 0 → c 15 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k168 : c 14 = 1 → c 15 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k169 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k170 : c 23 = 0 → c 29 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k171 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k172 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k173 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k174 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k175 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k176 : c 19 = 0 → c 51 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k177 : c 19 = 1 → c 51 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k178 : c 19 = 2 → c 51 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k179 : c 18 = 0 → c 53 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k180 : c 18 = 1 → c 53 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k181 : c 18 = 2 → c 53 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k182 : c 27 = 1 → c 48 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k183 : c 27 = 2 → c 48 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k184 : c 17 = 0 → c 56 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k185 : c 17 = 1 → c 56 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k186 : c 17 = 2 → c 56 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k187 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k188 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k189 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k190 : c 40 = 0 → c 51 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k191 : c 40 = 1 → c 51 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k192 : c 40 = 2 → c 51 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k193 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k194 : c 6 = 1 → c 24 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k195 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k196 : c 1 = 1 → c 39 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k197 : c 31 = 0 → c 55 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k198 : c 31 = 2 → c 55 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k199 : c 20 = 1 → c 39 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k200 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k201 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k202 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k203 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k204 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k205 : c 11 = 0 → c 16 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k206 : c 11 = 1 → c 16 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k207 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k208 : c 0 = 1 → c 13 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k209 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k210 : c 35 = 1 → c 48 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k211 : c 35 = 2 → c 48 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k212 : c 21 = 0 → c 46 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k213 : c 21 = 1 → c 46 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k214 : c 21 = 2 → c 46 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k216 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k217 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k218 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k219 : c 5 = 0 → c 41 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k220 : c 5 = 1 → c 41 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k221 : c 5 = 2 → c 41 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k222 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k223 : c 16 = 1 → c 46 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k224 : c 16 = 2 → c 46 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k225 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k226 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k227 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k228 : c 10 = 0 → c 52 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k229 : c 10 = 0 → c 54 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k230 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k231 : c 4 = 1 → c 52 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k232 : c 4 = 2 → c 52 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k233 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k234 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k235 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k236 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k237 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k238 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k239 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k240 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k241 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k242 : c 3 = 0 → c 55 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k243 : c 3 = 1 → c 55 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k244 : c 3 = 2 → c 55 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k245 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k246 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k247 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k248 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k249 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k250 : c 8 = 0 → c 53 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k251 : c 8 = 1 → c 53 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k252 : c 8 = 2 → c 53 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k253 : c 11 = 0 → c 31 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k254 : c 11 = 2 → c 31 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k255 : c 12 = 1 → c 37 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k256 : c 12 = 2 → c 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k257 : c 3 = 0 → c 11 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k258 : c 3 = 1 → c 11 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k259 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k260 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k261 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k262 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k263 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k264 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k265 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k266 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k267 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k268 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k269 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k270 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k271 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k272 : c 33 = 0 → c 43 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k273 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k274 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k275 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k276 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k277 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k278 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k279 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k280 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k281 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k282 : c 11 = 1 → c 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k283 : c 11 = 2 → c 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k284 : c 35 = 0 → c 51 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k285 : c 5 = 0 → c 18 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k286 : c 5 = 1 → c 18 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k287 : c 5 = 2 → c 18 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k288 : c 0 = 0 → c 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k289 : c 0 = 1 → c 2 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k290 : c 0 = 2 → c 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k291 : c 41 = 0 → c 53 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k292 : c 41 = 1 → c 53 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k293 : c 41 = 2 → c 53 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k294 : c 35 = 1 → c 54 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k295 : c 35 = 2 → c 54 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k296 : c 16 = 0 → c 57 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k297 : c 16 = 1 → c 57 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k298 : c 16 = 2 → c 57 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k299 : c 40 = 0 → c 55 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k300 : c 40 = 1 → c 55 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k301 : c 40 = 2 → c 55 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k302 : c 15 = 0 → c 22 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k303 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k304 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k305 : c 37 = 0 → c 38 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k306 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k307 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k308 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k309 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k310 : c 26 = 0 → c 53 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k311 : c 26 = 1 → c 53 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k312 : c 26 = 2 → c 53 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k313 : c 29 = 0 → c 56 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k314 : c 29 = 1 → c 56 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k315 : c 29 = 2 → c 56 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k316 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k317 : c 6 = 2 → c 48 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k318 : c 21 = 0 → c 47 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k319 : c 21 = 1 → c 47 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k320 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k321 : c 34 = 0 → c 50 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k322 : c 34 = 1 → c 50 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k323 : c 34 = 2 → c 50 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k324 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k325 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k326 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k327 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k328 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k329 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k330 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k331 : c 7 = 0 → c 13 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k332 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k333 : c 36 = 0 → c 50 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k334 : c 36 = 1 → c 50 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k335 : c 36 = 2 → c 50 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k336 : c 44 = 0 → c 51 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k337 : c 44 = 1 → c 51 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k338 : c 44 = 2 → c 51 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k339 : c 0 = 0 → c 42 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k340 : c 0 = 1 → c 42 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k341 : c 0 = 2 → c 42 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k342 : c 15 = 0 → c 25 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k343 : c 15 = 1 → c 25 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k344 : c 15 = 2 → c 25 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k345 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k346 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k347 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k348 : c 2 = 0 → c 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k349 : c 2 = 1 → c 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k350 : c 2 = 2 → c 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k351 : c 20 = 0 → c 55 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k352 : c 20 = 2 → c 55 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k353 : c 40 = 0 → c 50 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k354 : c 40 = 2 → c 50 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k355 : c 27 = 1 → c 52 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k356 : c 27 = 2 → c 52 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k357 : c 3 = 0 → c 24 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k358 : c 3 = 1 → c 24 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k359 : c 3 = 2 → c 24 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k360 : c 41 = 1 → c 58 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k361 : c 41 = 2 → c 58 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k362 : c 4 = 0 → c 45 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k363 : c 4 = 1 → c 45 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k364 : c 4 = 2 → c 45 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k365 : c 7 = 0 → c 21 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k366 : c 7 = 1 → c 21 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k367 : c 7 = 2 → c 21 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k368 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k369 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k370 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k371 : c 9 = 0 → c 41 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k372 : c 9 = 1 → c 41 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k373 : c 9 = 2 → c 41 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k374 : c 31 = 1 → c 39 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k375 : c 0 = 0 → c 26 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k376 : c 0 = 1 → c 26 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k377 : c 0 = 2 → c 26 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k378 : c 3 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k379 : c 3 = 1 → c 45 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k380 : c 3 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k381 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k382 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k383 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k384:c 58 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k95 p0 a0
  have k385:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k163 p0 a0
  have k386:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k196 a0 p0
  have k387:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k199 a0 p0
  have k388:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k218 p0 a0
  have k389:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k228 p0 a0
  have k390:c 54 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k229 p0 a0
  have k391:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k230 a0 p0
  have k392:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k374 a0 p0
  have k393:c 47 = 0 → c 46 ≠ 0 → c 7 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k225 hu a0
   let p2:=nn (fun hu=>k26 p1 hu a3)
   let p3:=fun hu=>k223 p2 hu
   let p4:=nn (fun hu=>k68 a1 p3 hu)
   let p5:=fun hu=>k141 hu p4
   let p6:=nn (fun hu=>k5 hu p0 p5)
   let p7:=fun hu=>k248 p6 hu
   let p8:=fun hu=>k318 hu a0
   let p9:=fun hu=>k214 hu p4
   let p10:=nn (fun hu=>k32 p8 hu p9)
   let p11:=fun hu=>k366 hu p10
   k15 p7 p11 a2
  have k394:c 46 ≠ 0 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k111 hu a1
   let p2:=fun hu=>k298 hu a2
   let p3:=fun hu=>k393 hu a0 p1 p2
   let p4:=fun hu=>k388 hu
   let p5:=fun hu=>k119 hu a2
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k158 p6 hu
   let p8:=nn (fun hu=>k70 p3 p7 hu)
   let p9:=fun hu=>k149 p8 hu
   let p10:=nn (fun hu=>k77 p0 hu p9)
   let p11:=fun hu=>k231 hu p10
   let p12:=fun hu=>k277 hu a1
   let p13:=nn (fun hu=>k9 hu p11 p12)
   let p14:=fun hu=>k96 p13 hu
   let p15:=fun hu=>k320 hu p8
   let p16:=nn (fun hu=>k32 p14 hu p15)
   let p17:=fun hu=>k366 hu p16
   let p18:=nn (fun hu=>k15 hu p17 p1)
   let p19:=fun hu=>k248 hu p18
   let p20:=fun hu=>k386 hu
   let p21:=fun hu=>k213 p16 hu
   let p22:=nn (fun hu=>k68 a0 p21 hu)
   let p23:=fun hu=>k141 hu p22
   k5 p19 p20 p23
  have k395:c 42 = 2 → c 22 ≠ 0 → c 36 ≠ 1 → c 34 ≠ 1 → c 26 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k52 hu a3 p0)
   let p2:=fun hu=>k348 hu p1
   let p3:=nn (fun hu=>k6 p2 hu a6)
   let p4:=fun hu=>k289 hu p3
   let p5:=nn (fun hu=>k2 hu p4 a7)
   let p6:=fun hu=>k375 p5 hu
   let p7:=nn (fun hu=>k41 p6 hu a4)
   let p8:=fun hu=>k240 hu p7
   let p9:=nn (fun hu=>k34 a1 p8 hu)
   let p10:=fun hu=>k113 p9 hu
   let p11:=nn (fun hu=>k55 hu a2 p10)
   let p12:=fun hu=>k381 hu p11
   let p13:=fun hu=>k93 hu p7
   let p14:=fun hu=>k157 hu a0
   let p15:=nn (fun hu=>k23 hu p13 p14)
   let p16:=fun hu=>k167 p15 hu
   let p17:=fun hu=>k304 hu p9
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k343 p18 hu
   k40 p12 p19 a5
  have k396:c 42 = 1 → c 25 = 1 → c 33 ≠ 2 → c 22 ≠ 0 → c 26 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k156 hu a0
   let p1:=fun hu=>k188 hu a0
   let p2:=nn (fun hu=>k51 hu p1 a2)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k270 a1 hu
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k166 hu p5
   let p7:=nn (fun hu=>k23 hu p0 p6)
   let p8:=fun hu=>k167 p7 hu
   let p9:=fun hu=>k343 hu a1
   let p10:=fun hu=>k340 hu a0
   let p11:=nn (fun hu=>k2 hu p10 a5)
   let p12:=fun hu=>k375 p11 hu
   let p13:=nn (fun hu=>k41 p12 hu a4)
   let p14:=fun hu=>k240 hu p13
   let p15:=nn (fun hu=>k34 a3 p14 hu)
   let p16:=fun hu=>k304 hu p15
   k25 p8 p9 p16
  have k397:c 42 = 0 → c 33 ≠ 2 → c 5 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a0
   let p1:=nn (fun hu=>k51 p0 hu a1)
   let p2:=fun hu=>k138 hu p1
   let p3:=fun hu=>k263 hu a0
   let p4:=nn (fun hu=>k52 p3 a3 hu)
   let p5:=fun hu=>k175 hu p4
   k11 a2 p2 p5
  have k398:c 33 ≠ 2 → c 42 ≠ 2 → c 5 ≠ 0 → c 22 ≠ 0 → c 36 ≠ 1 → c 34 ≠ 1 → c 26 ≠ 2 → c 25 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k397 hu a0 a2 a5
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k340 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a8)
   let p4:=fun hu=>k375 p3 hu
   let p5:=nn (fun hu=>k41 p4 hu a6)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k396 p1 hu a0 a3 a6 a8
   let p8:=nn (fun hu=>k40 hu p7 a7)
   let p9:=fun hu=>k381 p8 hu
   let p10:=nn (fun hu=>k55 p9 a4 hu)
   let p11:=fun hu=>k113 hu p10
   k34 a3 p6 p11
  have k399:c 50 = 1 → c 53 = 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k107 hu a0
   let p1:=fun hu=>k181 hu a1
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k285 hu p2
   let p5:=fun hu=>k334 hu a0
   let p6:=fun hu=>k322 hu a0
   let p7:=fun hu=>k312 hu a1
   let p8:=fun hu=>k395 hu p3 p5 p6 p7 a2 a3 a4
   let p9:=nn (fun hu=>k398 hu p8 p4 p3 p5 p6 p7 a2 a4)
   let p10:=fun hu=>k139 hu p9
   let p11:=nn (fun hu=>k11 p4 hu p10)
   let p12:=fun hu=>k220 p11 hu
   let p13:=nn (fun hu=>k60 hu p12 a5)
   let p14:=fun hu=>k86 p13 hu
   let p15:=fun hu=>k274 p9 hu
   let p16:=nn (fun hu=>k63 p14 hu p15)
   let p17:=fun hu=>k90 hu p16
   let p18:=nn (fun hu=>k40 hu p17 a2)
   let p19:=fun hu=>k381 p18 hu
   let p20:=nn (fun hu=>k55 p19 p5 hu)
   let p21:=fun hu=>k113 hu p20
   let p22:=nn (fun hu=>k34 p3 hu p21)
   let p23:=fun hu=>k240 p22 hu
   let p24:=nn (fun hu=>k41 hu p23 p7)
   let p25:=fun hu=>k92 hu p24
   let p26:=fun hu=>k269 p18 hu
   let p27:=fun hu=>k217 hu p9
   let p28:=nn (fun hu=>k48 p26 hu p27)
   let p29:=fun hu=>k165 hu p28
   let p30:=fun hu=>k342 hu p18
   let p31:=fun hu=>k303 hu p22
   let p32:=nn (fun hu=>k25 p30 p31 hu)
   let p33:=fun hu=>k169 hu p32
   k23 p25 p29 p33
  have k400:c 33 = 2 → c 43 ≠ 2 → c 5 ≠ 1 → c 22 ≠ 1 → c 36 ≠ 0 → c 26 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k11 hu a2 p0)
   let p2:=fun hu=>k219 p1 hu
   let p3:=nn (fun hu=>k60 p2 hu a7)
   let p4:=fun hu=>k87 p3 hu
   let p5:=nn (fun hu=>k63 hu p4 a1)
   let p6:=fun hu=>k89 hu p5
   let p7:=nn (fun hu=>k40 p6 hu a6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k217 hu a0
   let p10:=nn (fun hu=>k48 hu p8 p9)
   let p11:=fun hu=>k164 hu p10
   let p12:=fun hu=>k382 p7 hu
   let p13:=nn (fun hu=>k55 a4 p12 hu)
   let p14:=fun hu=>k113 hu p13
   let p15:=nn (fun hu=>k34 hu a3 p14)
   let p16:=fun hu=>k239 p15 hu
   let p17:=nn (fun hu=>k41 p16 hu a5)
   let p18:=fun hu=>k93 hu p17
   let p19:=fun hu=>k302 hu p15
   let p20:=fun hu=>k343 hu p7
   let p21:=nn (fun hu=>k25 p19 p20 hu)
   let p22:=fun hu=>k169 hu p21
   k23 p11 p18 p22
  have k401:c 33 = 0 → c 42 ≠ 2 → c 5 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k137 hu a0
   let p4:=nn (fun hu=>k11 p3 a2 hu)
   let p5:=fun hu=>k175 p4 hu
   k52 a3 p2 p5
  have k402:c 33 = 1 → c 42 ≠ 2 → c 22 ≠ 1 → c 36 ≠ 0 → c 26 ≠ 2 → c 25 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k339 hu p1
   let p4:=nn (fun hu=>k2 p3 hu a6)
   let p5:=fun hu=>k376 p4 hu
   let p6:=nn (fun hu=>k41 hu p5 a4)
   let p7:=fun hu=>k239 hu p6
   let p8:=nn (fun hu=>k34 p7 a2 hu)
   let p9:=fun hu=>k113 p8 hu
   let p10:=nn (fun hu=>k55 a3 hu p9)
   let p11:=fun hu=>k382 hu p10
   let p12:=nn (fun hu=>k40 hu p11 a5)
   let p13:=fun hu=>k342 hu p12
   let p14:=fun hu=>k304 hu p8
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k168 hu p15
   let p17:=fun hu=>k269 p12 hu
   let p18:=fun hu=>k216 hu a0
   let p19:=nn (fun hu=>k48 p17 p18 hu)
   let p20:=fun hu=>k166 hu p19
   k23 p2 p16 p20
  have k403:c 33 = 2 → c 5 ≠ 1 → c 22 ≠ 1 → c 36 ≠ 0 → c 26 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k274 a0 hu
   k400 a0 p0 a1 a2 a3 a4 a5 a6
  have k404:c 42 = 2 → c 22 ≠ 1 → c 36 ≠ 0 → c 34 ≠ 0 → c 26 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k52 a3 hu p0)
   let p2:=fun hu=>k349 hu p1
   let p3:=nn (fun hu=>k6 hu p2 a6)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k2 p4 hu a7)
   let p6:=fun hu=>k376 p5 hu
   let p7:=nn (fun hu=>k41 hu p6 a4)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k157 hu a0
   let p10:=nn (fun hu=>k23 p8 hu p9)
   let p11:=fun hu=>k168 p10 hu
   let p12:=fun hu=>k239 hu p7
   let p13:=nn (fun hu=>k34 p12 a1 hu)
   let p14:=fun hu=>k304 hu p13
   let p15:=nn (fun hu=>k25 hu p11 p14)
   let p16:=fun hu=>k342 p15 hu
   let p17:=fun hu=>k113 p13 hu
   let p18:=nn (fun hu=>k55 a2 hu p17)
   let p19:=fun hu=>k382 hu p18
   k40 p16 p19 a5
  have k405:c 53 = 2 → c 50 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k399 hu a0 a2 a3 a4 a5
   let p1:=nn (fun hu=>k74 hu p0 a1)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k181 hu a0
   let p4:=nn (fun hu=>k29 p2 hu p3)
   let p5:=fun hu=>k201 p4 hu
   let p6:=fun hu=>k333 hu p1
   let p7:=fun hu=>k321 hu p1
   let p8:=fun hu=>k312 hu a0
   let p9:=fun hu=>k404 hu p5 p6 p7 p8 a2 a3 a4
   let p10:=fun hu=>k286 hu p4
   let p11:=fun hu=>k401 hu p9 p10 p7
   let p12:=fun hu=>k402 hu p9 p5 p6 p8 a2 a4
   let p13:=fun hu=>k403 hu p10 p5 p6 p8 a2 a5
   k51 p11 p12 p13
  have k406:c 26 ≠ 2 → c 33 ≠ 0 → c 36 ≠ 0 → c 34 ≠ 0 → c 5 ≠ 1 → c 22 ≠ 1 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k403 hu a4 a5 a2 a0 a6 a9
   let p1:=nn (fun hu=>k51 a1 hu p0)
   let p2:=fun hu=>k404 hu a5 a2 a3 a0 a6 a7 a8
   k402 p1 p2 a5 a2 a0 a6 a8
  have k407:c 0 = 1 → c 9 ≠ 1 → c 8 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k17 a2 p0 hu)
   let p2:=fun hu=>k370 p1 hu
   let p3:=nn (fun hu=>k18 hu a1 p2)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k289 a0 hu
   let p6:=fun hu=>k115 hu a3
   let p7:=nn (fun hu=>k6 hu p5 p6)
   let p8:=fun hu=>k236 p7 hu
   let p9:=fun hu=>k136 p1 hu
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k146 hu p10
   let p12:=fun hu=>k325 a3 hu
   k40 p4 p11 p12
  have k408:c 42 = 1 → c 14 ≠ 2 → c 33 ≠ 0 → c 43 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k188 hu a0
   let p1:=nn (fun hu=>k51 a2 p0 hu)
   let p2:=fun hu=>k274 p1 hu
   let p3:=nn (fun hu=>k63 hu a3 p2)
   let p4:=fun hu=>k89 hu p3
   let p5:=fun hu=>k156 hu a0
   let p6:=nn (fun hu=>k23 hu p5 a1)
   let p7:=fun hu=>k164 p6 hu
   let p8:=fun hu=>k217 hu p1
   let p9:=nn (fun hu=>k48 p7 hu p8)
   let p10:=fun hu=>k270 hu p9
   k40 p4 p10 a4
  have k409:c 18 = 1 → c 50 ≠ 2 → c 24 = 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=fun hu=>k325 a2 hu
   let p2:=fun hu=>k115 hu a2
   let p3:=fun hu=>k405 hu a1 p1 p2 a3 a4
   let p4:=nn (fun hu=>k78 hu p0 p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=nn (fun hu=>k60 p5 hu a4)
   let p7:=fun hu=>k372 hu p6
   let p8:=fun hu=>k250 hu p4
   let p9:=fun hu=>k407 hu p7 p8 a2
   let p10:=nn (fun hu=>k2 hu p9 a3)
   let p11:=fun hu=>k339 p10 hu
   let p12:=fun hu=>k107 a0 hu
   let p13:=nn (fun hu=>k74 hu p12 a1)
   let p14:=fun hu=>k321 hu p13
   let p15:=fun hu=>k288 p10 hu
   let p16:=nn (fun hu=>k6 p15 hu p2)
   let p17:=fun hu=>k349 p16 hu
   let p18:=nn (fun hu=>k52 p14 p17 hu)
   let p19:=fun hu=>k265 p18 hu
   let p20:=nn (fun hu=>k61 p11 hu p19)
   let p21:=fun hu=>k286 hu a0
   let p22:=fun hu=>k401 hu p19 p21 p14
   let p23:=fun hu=>k333 hu p13
   let p24:=fun hu=>k201 a0 hu
   let p25:=nn (fun hu=>k406 hu p22 p23 p14 p21 p24 p1 p2 a3 a4)
   let p26:=fun hu=>k94 hu p25
   let p27:=fun hu=>k87 p6 hu
   k408 p20 p26 p22 p27 p1
  have k410:c 41 = 1 → c 50 ≠ 2 → c 24 = 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k325 a2 hu
   let p2:=fun hu=>k115 hu a2
   let p3:=fun hu=>k405 hu a1 p1 p2 a3 a4
   let p4:=nn (fun hu=>k78 hu p0 p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k372 hu a0
   let p7:=fun hu=>k250 hu p4
   let p8:=fun hu=>k407 hu p6 p7 a2
   let p9:=nn (fun hu=>k2 hu p8 a3)
   let p10:=fun hu=>k339 p9 hu
   let p11:=fun hu=>k220 hu a0
   let p12:=fun hu=>k179 hu p4
   let p13:=fun hu=>k409 hu a1 a2 a3 a4
   let p14:=nn (fun hu=>k29 p12 p13 hu)
   let p15:=fun hu=>k287 hu p14
   let p16:=nn (fun hu=>k11 hu p11 p15)
   let p17:=fun hu=>k173 p16 hu
   let p18:=fun hu=>k288 p9 hu
   let p19:=nn (fun hu=>k6 p18 hu p2)
   let p20:=fun hu=>k349 p19 hu
   let p21:=nn (fun hu=>k52 p17 p20 hu)
   let p22:=fun hu=>k265 p21 hu
   let p23:=nn (fun hu=>k61 p10 hu p22)
   let p24:=fun hu=>k137 p16 hu
   let p25:=fun hu=>k87 a0 hu
   let p26:=nn (fun hu=>k408 p23 hu p24 p25 p1)
   let p27:=fun hu=>k94 p26 hu
   let p28:=nn (fun hu=>k41 p5 hu p27)
   let p29:=fun hu=>k240 hu p28
   let p30:=fun hu=>k202 p14 hu
   let p31:=nn (fun hu=>k34 hu p29 p30)
   let p32:=fun hu=>k188 hu p23
   let p33:=nn (fun hu=>k51 p24 p32 hu)
   let p34:=nn (fun hu=>k403 p33 p11 p29 hu p27 p1 a4)
   k112 p31 p34
  have k411:c 33 ≠ 2 → c 42 = 0 → c 33 ≠ 0 → c 5 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k51 a2 hu a0)
   let p1:=fun hu=>k138 hu p0
   let p2:=nn (fun hu=>k11 a3 p1 hu)
   let p3:=fun hu=>k287 p2 hu
   let p4:=nn (fun hu=>k29 hu a4 p3)
   let p5:=nn (fun hu=>k397 a1 a0 a3 hu)
   let p6:=fun hu=>k322 p5 hu
   let p7:=nn (fun hu=>k74 hu p6 a5)
   k106 p4 p7
  have k412:c 22 = 2 → c 36 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k29 hu a2 p0)
   let p2:=fun hu=>k106 p1 hu
   let p3:=fun hu=>k113 a0 hu
   let p4:=nn (fun hu=>k55 a1 hu p3)
   let p5:=fun hu=>k334 p4 hu
   k74 p2 p5 a3
  have k413:c 33 = 2 → c 26 = 0 → c 43 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k92 hu a1
   let p1:=fun hu=>k274 a0 hu
   let p2:=nn (fun hu=>k63 a2 hu p1)
   let p3:=fun hu=>k90 hu p2
   let p4:=nn (fun hu=>k40 hu p3 a5)
   let p5:=fun hu=>k269 p4 hu
   let p6:=fun hu=>k217 hu a0
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k23 p0 p8 hu)
   let p10:=fun hu=>k342 hu p4
   let p11:=fun hu=>k239 hu a1
   let p12:=fun hu=>k381 p4 hu
   let p13:=fun hu=>k412 hu p12 a3 a4
   let p14:=nn (fun hu=>k34 p11 hu p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k25 p10 p15 hu)
   k169 p9 p16
  have k414:c 26 = 0 → c 33 ≠ 0 → c 5 ≠ 0 → c 43 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k413 hu a0 a3 a4 a5 a6
   let p1:=nn (fun hu=>k51 a1 hu p0)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k11 a2 p2 hu)
   let p4:=fun hu=>k287 p3 hu
   let p5:=nn (fun hu=>k29 hu a4 p4)
   let p6:=fun hu=>k106 p5 hu
   let p7:=fun hu=>k375 hu a0
   let p8:=nn (fun hu=>k2 p7 hu a8)
   let p9:=fun hu=>k289 p8 hu
   let p10:=nn (fun hu=>k6 hu p9 a7)
   let p11:=fun hu=>k348 p10 hu
   let p12:=fun hu=>k175 p3 hu
   let p13:=nn (fun hu=>k52 p11 hu p12)
   let p14:=fun hu=>k322 p13 hu
   k74 p6 p14 a5
  have k415:c 2 = 1 → c 8 ≠ 1 → c 9 ≠ 0 → c 25 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k237 a0 hu
   let p1:=fun hu=>k289 hu a0
   let p2:=nn (fun hu=>k2 hu p1 a4)
   let p3:=fun hu=>k131 p2 hu
   let p4:=nn (fun hu=>k17 p3 a1 hu)
   let p5:=fun hu=>k136 p4 hu
   let p6:=nn (fun hu=>k50 hu p0 p5)
   let p7:=fun hu=>k145 hu p6
   let p8:=fun hu=>k370 p4 hu
   let p9:=nn (fun hu=>k18 a2 hu p8)
   let p10:=fun hu=>k143 p9 hu
   k40 p7 p10 a3
  have k416:c 42 = 2 → c 33 ≠ 0 → c 34 ≠ 0 → c 5 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k52 a2 hu p0)
   let p2:=fun hu=>k322 p1 hu
   let p3:=nn (fun hu=>k74 hu p2 a5)
   let p4:=fun hu=>k106 hu p3
   let p5:=fun hu=>k189 hu a0
   let p6:=nn (fun hu=>k51 a1 hu p5)
   let p7:=fun hu=>k138 hu p6
   let p8:=nn (fun hu=>k11 a3 p7 hu)
   let p9:=fun hu=>k287 p8 hu
   k29 p4 a4 p9
  have k417:c 33 ≠ 0 → c 42 ≠ 1 → c 34 ≠ 0 → c 26 ≠ 1 → c 5 ≠ 0 → c 43 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k416 hu a0 a2 a4 a6 a7
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k414 hu a0 a4 a5 a6 a7 a8 a9 a10
   let p4:=nn (fun hu=>k41 p3 a3 hu)
   let p5:=fun hu=>k94 hu p4
   let p6:=nn (fun hu=>k23 p2 hu p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=nn (fun hu=>k411 hu p1 a0 a4 a6 a7)
   let p9:=fun hu=>k217 hu p8
   let p10:=nn (fun hu=>k48 hu p7 p9)
   let p11:=fun hu=>k269 hu p10
   let p12:=fun hu=>k274 p8 hu
   let p13:=nn (fun hu=>k63 a5 hu p12)
   let p14:=fun hu=>k90 hu p13
   k40 p11 p14 a8
  have k418:c 42 ≠ 1 → c 34 ≠ 0 → c 0 ≠ 2 → c 26 ≠ 1 → c 5 ≠ 0 → c 43 ≠ 0 → c 18 ≠ 1 → c 50 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k417 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=fun hu=>k187 p0 hu
   let p2:=nn (fun hu=>k61 p1 a0 hu)
   let p3:=fun hu=>k265 hu p2
   let p4:=nn (fun hu=>k52 a1 hu p3)
   let p5:=fun hu=>k322 p4 hu
   let p6:=nn (fun hu=>k74 hu p5 a7)
   let p7:=fun hu=>k106 hu p6
   let p8:=fun hu=>k174 hu p4
   let p9:=nn (fun hu=>k11 a4 p8 hu)
   let p10:=fun hu=>k287 p9 hu
   k29 p7 a6 p10
  have k419:c 50 ≠ 2 → c 24 = 2 → c 0 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k410 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k60 hu p0 a3)
   let p2:=fun hu=>k291 p1 hu
   let p3:=fun hu=>k325 a1 hu
   let p4:=fun hu=>k115 hu a1
   let p5:=fun hu=>k405 hu a0 p3 p4 a2 a3
   let p6:=nn (fun hu=>k78 p2 hu p5)
   let p7:=fun hu=>k251 hu p6
   let p8:=fun hu=>k371 hu p1
   let p9:=fun hu=>k415 hu p7 p8 p3 a2
   let p10:=nn (fun hu=>k6 hu p9 p4)
   let p11:=fun hu=>k288 hu p10
   let p12:=nn (fun hu=>k2 p11 hu a2)
   let p13:=fun hu=>k348 p10 hu
   let p14:=fun hu=>k311 hu p6
   let p15:=fun hu=>k219 hu p1
   let p16:=fun hu=>k86 p1 hu
   let p17:=fun hu=>k409 hu a0 a1 a2 a3
   let p18:=nn (fun hu=>k418 hu p13 a2 p14 p15 p16 p17 a0 p3 p4)
   k340 p12 p18
  have k420:c 51 = 0 → c 6 ≠ 2 → c 49 ≠ 2 → c 23 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k336 hu a0
   let p1:=fun hu=>k390 hu
   let p2:=fun hu=>k284 hu a0
   let p3:=fun hu=>k385 hu
   let p4:=fun hu=>k128 hu a0
   let p5:=nn (fun hu=>k13 p4 hu a1)
   let p6:=fun hu=>k316 p5 hu
   let p7:=nn (fun hu=>k72 p3 p6 hu)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k53 p2 hu p8)
   let p10:=fun hu=>k294 p9 hu
   let p11:=nn (fun hu=>k79 p1 p10 hu)
   let p12:=fun hu=>k204 hu p11
   let p13:=nn (fun hu=>k64 p0 hu p12)
   let p14:=fun hu=>k267 hu p13
   let p15:=nn (fun hu=>k57 a4 p14 hu)
   let p16:=fun hu=>k347 hu p15
   let p17:=nn (fun hu=>k35 hu a3 p16)
   let p18:=fun hu=>k120 p17 hu
   let p19:=fun hu=>k176 hu a0
   let p20:=fun hu=>k327 hu p15
   let p21:=nn (fun hu=>k30 p19 hu p20)
   let p22:=fun hu=>k161 p21 hu
   k73 p18 p22 a2
  have k421:c 33 = 2 → c 5 ≠ 0 → c 18 ≠ 1 → c 26 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k11 a1 hu p0)
   let p2:=fun hu=>k220 p1 hu
   let p3:=nn (fun hu=>k60 hu p2 a6)
   let p4:=fun hu=>k291 p3 hu
   let p5:=fun hu=>k86 p3 hu
   let p6:=fun hu=>k413 a0 hu p5 a2 a4 a5
   let p7:=nn (fun hu=>k41 p6 hu a3)
   let p8:=fun hu=>k311 p7 hu
   let p9:=nn (fun hu=>k78 p4 p8 hu)
   let p10:=fun hu=>k181 hu p9
   let p11:=nn (fun hu=>k29 hu a2 p10)
   let p12:=fun hu=>k240 hu p7
   let p13:=fun hu=>k274 a0 hu
   let p14:=nn (fun hu=>k63 p5 hu p13)
   let p15:=fun hu=>k90 hu p14
   let p16:=nn (fun hu=>k40 hu p15 a5)
   let p17:=fun hu=>k381 p16 hu
   let p18:=fun hu=>k412 hu p17 a2 a4
   let p19:=nn (fun hu=>k34 hu p12 p18)
   k200 p11 p19
  have k422:c 18 = 0 → c 26 = 1 → c 33 ≠ 2 → c 5 ≠ 0 → c 18 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=fun hu=>k240 hu a1
   let p2:=nn (fun hu=>k34 p0 p1 hu)
   let p3:=nn (fun hu=>k412 p2 hu a4 a6)
   let p4:=fun hu=>k381 hu p3
   let p5:=nn (fun hu=>k40 p4 hu a7)
   let p6:=fun hu=>k343 hu p5
   let p7:=fun hu=>k304 hu p2
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k167 hu p8
   let p10:=fun hu=>k93 hu a1
   let p11:=fun hu=>k106 a0 hu
   let p12:=nn (fun hu=>k74 p11 hu a6)
   let p13:=fun hu=>k322 hu p12
   let p14:=fun hu=>k397 hu a2 a3 p13
   let p15:=nn (fun hu=>k61 p14 hu a5)
   let p16:=fun hu=>k188 hu p15
   let p17:=nn (fun hu=>k51 hu p16 a2)
   let p18:=fun hu=>k215 hu p17
   let p19:=fun hu=>k270 p5 hu
   let p20:=nn (fun hu=>k48 p18 p19 hu)
   let p21:=fun hu=>k166 hu p20
   k23 p9 p10 p21
  have k423:c 26 = 1 → c 33 ≠ 2 → c 5 ≠ 0 → c 18 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k311 a0 hu
   let p1:=fun hu=>k422 hu a0 a1 a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k29 p1 a3 hu)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k78 hu p0 p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k287 hu p2
   let p7:=nn (fun hu=>k11 a2 hu p6)
   let p8:=fun hu=>k220 p7 hu
   k60 p5 p8 a7
  have k424:c 18 = 2 → c 22 ≠ 0 → c 14 ≠ 0 → c 33 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k34 a1 hu p0)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k287 hu a0
   let p4:=nn (fun hu=>k11 a4 hu p3)
   let p5:=fun hu=>k174 p4 hu
   let p6:=fun hu=>k397 hu a3 a4 p5
   let p7:=nn (fun hu=>k61 p6 hu a5)
   let p8:=fun hu=>k156 hu p7
   let p9:=nn (fun hu=>k23 a2 p8 hu)
   let p10:=fun hu=>k169 p9 hu
   let p11:=nn (fun hu=>k25 hu p2 p10)
   let p12:=fun hu=>k342 p11 hu
   let p13:=fun hu=>k138 p4 hu
   let p14:=nn (fun hu=>k51 hu p13 a3)
   let p15:=fun hu=>k215 hu p14
   let p16:=fun hu=>k166 p9 hu
   let p17:=nn (fun hu=>k48 p15 hu p16)
   let p18:=fun hu=>k270 hu p17
   k40 p12 p18 a6
  have k425:c 5 ≠ 0 → c 18 ≠ 1 → c 26 ≠ 2 → c 42 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 hu a0 a1 a2 a4 a5 a6
   let p1:=fun hu=>k423 hu p0 a0 a1 a3 a4 a5 a6
   let p2:=nn (fun hu=>k41 hu p1 a2)
   let p3:=fun hu=>k239 hu p2
   let p4:=fun hu=>k92 hu p2
   let p5:=fun hu=>k424 hu p3 p4 p0 a0 a3 a5
   let p6:=nn (fun hu=>k29 hu a1 p5)
   let p7:=fun hu=>k106 p6 hu
   let p8:=nn (fun hu=>k74 p7 hu a4)
   let p9:=fun hu=>k322 hu p8
   let p10:=fun hu=>k397 hu p0 a0 p9
   let p11:=nn (fun hu=>k61 p10 hu a3)
   let p12:=fun hu=>k188 hu p11
   let p13:=nn (fun hu=>k51 hu p12 p0)
   let p14:=fun hu=>k215 hu p13
   let p15:=fun hu=>k156 hu p11
   let p16:=nn (fun hu=>k23 p4 p15 hu)
   let p17:=fun hu=>k166 p16 hu
   let p18:=nn (fun hu=>k48 p14 hu p17)
   let p19:=fun hu=>k270 hu p18
   let p20:=nn (fun hu=>k40 hu p19 a5)
   let p21:=fun hu=>k342 hu p20
   let p22:=fun hu=>k169 p16 hu
   let p23:=nn (fun hu=>k25 p21 hu p22)
   let p24:=fun hu=>k381 p20 hu
   let p25:=fun hu=>k412 hu p24 a1 a4
   let p26:=nn (fun hu=>k34 p3 hu p25)
   k303 p23 p26
  have k426:c 18 ≠ 1 → c 26 ≠ 2 → c 41 ≠ 2 → c 42 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k425 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k137 p0 hu
   let p2:=fun hu=>k12 p0 hu
   let p3:=fun hu=>k219 p0 hu
   let p4:=nn (fun hu=>k60 p3 hu a2)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k285 p0 hu
   let p7:=nn (fun hu=>k29 p6 a0 hu)
   let p8:=fun hu=>k181 p7 hu
   let p9:=nn (fun hu=>k78 hu p5 p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=nn (fun hu=>k41 p10 hu a1)
   let p12:=fun hu=>k240 hu p11
   let p13:=fun hu=>k202 p7 hu
   let p14:=nn (fun hu=>k34 hu p12 p13)
   let p15:=fun hu=>k112 p14 hu
   let p16:=fun hu=>k403 hu p2 p12 p15 a1 a5 a2
   let p17:=nn (fun hu=>k51 p1 hu p16)
   let p18:=fun hu=>k216 hu p17
   let p19:=fun hu=>k188 p17 hu
   let p20:=nn (fun hu=>k61 hu p19 a3)
   let p21:=fun hu=>k155 hu p20
   let p22:=fun hu=>k93 hu p11
   let p23:=nn (fun hu=>k23 p21 p22 hu)
   let p24:=fun hu=>k166 p23 hu
   let p25:=nn (fun hu=>k48 hu p18 p24)
   let p26:=fun hu=>k269 hu p25
   let p27:=fun hu=>k302 hu p14
   let p28:=fun hu=>k169 p23 hu
   let p29:=nn (fun hu=>k25 p27 hu p28)
   let p30:=fun hu=>k343 p29 hu
   k40 p26 p30 a5
  have k427:c 25 = 1 → c 14 ≠ 0 → c 36 ≠ 0 → c 22 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 a0 hu
   let p1:=nn (fun hu=>k55 a2 p0 hu)
   let p2:=fun hu=>k113 hu p1
   let p3:=nn (fun hu=>k34 hu a3 p2)
   let p4:=fun hu=>k239 p3 hu
   let p5:=nn (fun hu=>k41 p4 hu a4)
   let p6:=fun hu=>k93 hu p5
   let p7:=fun hu=>k302 hu p3
   let p8:=fun hu=>k343 hu a0
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k169 hu p9
   k23 a1 p6 p10
  have k428:c 26 ≠ 2 → c 25 ≠ 2 → c 41 ≠ 2 → c 42 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k426 hu a0 a2 a3 a4 a1)
   let p1:=fun hu=>k286 hu p0
   let p2:=fun hu=>k107 p0 hu
   let p3:=nn (fun hu=>k74 hu p2 a4)
   let p4:=fun hu=>k321 hu p3
   let p5:=fun hu=>k401 hu a3 p1 p4
   let p6:=fun hu=>k201 p0 hu
   let p7:=fun hu=>k333 hu p3
   let p8:=fun hu=>k403 hu p1 p6 p7 a0 a1 a2
   let p9:=nn (fun hu=>k51 p5 hu p8)
   let p10:=fun hu=>k188 p9 hu
   let p11:=nn (fun hu=>k61 hu p10 a3)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k427 hu p12 p7 p6 a0
   let p14:=nn (fun hu=>k40 hu p13 a1)
   let p15:=fun hu=>k269 p14 hu
   let p16:=fun hu=>k216 hu p9
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k166 hu p17
   let p19:=nn (fun hu=>k23 p12 hu p18)
   let p20:=fun hu=>k93 p19 hu
   let p21:=nn (fun hu=>k41 hu p20 a0)
   let p22:=fun hu=>k239 hu p21
   let p23:=fun hu=>k342 hu p14
   let p24:=fun hu=>k168 p19 hu
   let p25:=nn (fun hu=>k25 p23 p24 hu)
   let p26:=fun hu=>k304 p25 hu
   k34 p22 p6 p26
  have k429:c 24 = 2 → c 3 ≠ 0 → c 49 ≠ 2 → c 55 ≠ 2 → c 23 ≠ 1 → c 38 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k7 a1 hu p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=nn (fun hu=>k80 hu p2 a3)
   let p4:=fun hu=>k299 hu p3
   let p5:=fun hu=>k195 hu a0
   let p6:=fun hu=>k420 hu p5 a2 a4 a5
   let p7:=fun hu=>k351 hu p3
   let p8:=fun hu=>k387 hu
   let p9:=nn (fun hu=>k31 p7 p8 hu)
   let p10:=fun hu=>k85 p9 hu
   let p11:=nn (fun hu=>k76 p6 hu p10)
   let p12:=fun hu=>k191 hu p11
   let p13:=nn (fun hu=>k59 p4 p12 hu)
   let p14:=fun hu=>k354 p13 hu
   let p15:=nn (fun hu=>k419 p14 a0 hu a6)
   let p16:=fun hu=>k377 p15 hu
   let p17:=fun hu=>k325 a0 hu
   let p18:=fun hu=>k341 p15 hu
   k428 p16 p17 a6 p18 p14
  have k430:c 24 = 1 → c 45 ≠ 1 → c 3 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k358 hu a0
   let p2:=nn (fun hu=>k7 a2 p1 hu)
   let p3:=fun hu=>k380 p2 hu
   let p4:=nn (fun hu=>k65 hu a1 p3)
   let p5:=fun hu=>k362 hu p4
   let p6:=nn (fun hu=>k9 p5 hu a3)
   let p7:=fun hu=>k231 p6 hu
   let p8:=fun hu=>k99 hu p4
   let p9:=fun hu=>k234 a0 hu
   let p10:=nn (fun hu=>k42 p8 p9 hu)
   let p11:=fun hu=>k356 p10 hu
   k77 p0 p7 p11
  have k431:c 27 = 2 → c 45 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=nn (fun hu=>k65 hu a1 p0)
   let p2:=fun hu=>k362 hu p1
   let p3:=fun hu=>k389 hu
   let p4:=fun hu=>k356 a0 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k231 hu p5
   k9 p2 p6 a2
  have k432:c 22 = 0 → c 5 ≠ 0 → c 18 ≠ 1 → c 26 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k29 p3 a2 hu)
   let p5:=fun hu=>k181 p4 hu
   let p6:=nn (fun hu=>k78 hu p2 p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=fun hu=>k287 hu p4
   let p9:=nn (fun hu=>k11 a1 hu p8)
   let p10:=fun hu=>k220 p9 hu
   k60 p7 p10 a4
  have k433:c 22 = 2 → c 8 ≠ 0 → c 18 ≠ 1 → c 0 ≠ 2 → c 14 ≠ 2 → c 26 ≠ 2 → c 25 = 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k143 hu a6
   let p1:=fun hu=>k343 hu a6
   let p2:=fun hu=>k304 hu a0
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k167 hu p3
   let p5:=nn (fun hu=>k23 p4 hu a4)
   let p6:=fun hu=>k93 p5 hu
   let p7:=nn (fun hu=>k41 hu p6 a5)
   let p8:=fun hu=>k375 hu p7
   let p9:=nn (fun hu=>k2 p8 hu a3)
   let p10:=fun hu=>k132 p9 hu
   let p11:=nn (fun hu=>k17 a1 p10 hu)
   let p12:=fun hu=>k370 p11 hu
   let p13:=nn (fun hu=>k18 hu p0 p12)
   let p14:=fun hu=>k371 p13 hu
   let p15:=fun hu=>k202 hu a0
   let p16:=nn (fun hu=>k29 hu a2 p15)
   let p17:=fun hu=>k179 p16 hu
   let p18:=fun hu=>k252 p11 hu
   let p19:=nn (fun hu=>k78 p17 hu p18)
   let p20:=fun hu=>k292 hu p19
   k60 p14 p20 a7
  have k434:c 50 ≠ 2 → c 26 ≠ 2 → c 25 = 1 → c 25 ≠ 2 → c 50 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k143 hu a2
   let p1:=fun hu=>k146 a2 hu
   let p2:=nn (fun hu=>k428 a1 a3 a5 hu a0)
   let p3:=nn (fun hu=>k74 a4 hu a0)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k265 hu p2
   let p6:=nn (fun hu=>k52 hu p4 p5)
   let p7:=fun hu=>k173 hu p6
   let p8:=fun hu=>k107 hu p3
   let p9:=fun hu=>k432 hu p7 p8 a1 a5
   let p10:=fun hu=>k334 hu p3
   let p11:=fun hu=>k341 hu p2
   let p12:=nn (fun hu=>k395 p2 p9 p10 p4 a1 a3 hu p11)
   let p13:=fun hu=>k238 p12 hu
   let p14:=nn (fun hu=>k50 hu p1 p13)
   let p15:=fun hu=>k134 hu p14
   let p16:=fun hu=>k157 hu p2
   let p17:=fun hu=>k433 hu p15 p8 p11 p16 a1 a2 a5
   let p18:=nn (fun hu=>k34 p9 hu p17)
   let p19:=fun hu=>k240 p18 hu
   let p20:=nn (fun hu=>k41 hu p19 a1)
   let p21:=fun hu=>k375 hu p20
   let p22:=nn (fun hu=>k2 p21 hu p11)
   let p23:=fun hu=>k132 p22 hu
   let p24:=nn (fun hu=>k17 p15 p23 hu)
   let p25:=fun hu=>k370 p24 hu
   let p26:=nn (fun hu=>k18 hu p0 p25)
   let p27:=fun hu=>k371 p26 hu
   let p28:=fun hu=>k310 p20 hu
   let p29:=fun hu=>k252 p24 hu
   let p30:=nn (fun hu=>k78 p28 hu p29)
   let p31:=fun hu=>k292 hu p30
   k60 p27 p31 a5
  have k435:c 0 = 1 → c 8 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k134 p1 hu
   let p3:=fun hu=>k289 a0 hu
   let p4:=nn (fun hu=>k6 a3 p3 hu)
   let p5:=fun hu=>k238 p4 hu
   k50 p2 a2 p5
  have k436:c 41 = 1 → c 26 = 0 → c 18 = 0 → c 25 = 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k285 hu a2
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k11 p0 p1 hu)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k375 hu a1
   let p5:=fun hu=>k179 a2 hu
   let p6:=fun hu=>k292 a0 hu
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k252 hu p7
   let p9:=fun hu=>k146 a3 hu
   let p10:=fun hu=>k435 hu p8 p9 a4
   let p11:=nn (fun hu=>k2 p4 p10 hu)
   let p12:=fun hu=>k290 p11 hu
   let p13:=nn (fun hu=>k6 a4 hu p12)
   let p14:=fun hu=>k349 p13 hu
   let p15:=fun hu=>k397 hu p3 p0 p14
   let p16:=fun hu=>k341 p11 hu
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k188 hu p17
   let p19:=nn (fun hu=>k51 hu p18 p3)
   let p20:=fun hu=>k215 hu p19
   let p21:=fun hu=>k270 a3 hu
   let p22:=fun hu=>k92 hu a1
   let p23:=fun hu=>k156 hu p17
   let p24:=nn (fun hu=>k23 p22 p23 hu)
   let p25:=fun hu=>k166 p24 hu
   k48 p20 p21 p25
  have k437:c 26 = 0 → c 18 = 0 → c 25 = 1 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k436 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k60 hu p0 a4)
   let p2:=fun hu=>k86 p1 hu
   let p3:=fun hu=>k90 a2 hu
   let p4:=nn (fun hu=>k63 p2 p3 hu)
   let p5:=fun hu=>k274 hu p4
   let p6:=fun hu=>k285 hu a1
   let p7:=fun hu=>k375 hu a0
   let p8:=fun hu=>k371 hu p1
   let p9:=fun hu=>k143 hu a2
   let p10:=nn (fun hu=>k18 p8 p9 hu)
   let p11:=fun hu=>k370 hu p10
   let p12:=fun hu=>k146 a2 hu
   let p13:=fun hu=>k435 hu p11 p12 a3
   let p14:=nn (fun hu=>k2 p7 p13 hu)
   let p15:=fun hu=>k290 p14 hu
   let p16:=nn (fun hu=>k6 a3 hu p15)
   let p17:=fun hu=>k349 p16 hu
   let p18:=fun hu=>k397 hu p5 p6 p17
   let p19:=fun hu=>k341 p14 hu
   let p20:=nn (fun hu=>k61 p18 hu p19)
   let p21:=fun hu=>k188 hu p20
   let p22:=nn (fun hu=>k51 hu p21 p5)
   let p23:=fun hu=>k215 hu p22
   let p24:=fun hu=>k270 a2 hu
   let p25:=fun hu=>k92 hu a0
   let p26:=fun hu=>k156 hu p20
   let p27:=nn (fun hu=>k23 p25 p26 hu)
   let p28:=fun hu=>k166 p27 hu
   k48 p23 p24 p28
  have k438:c 33 = 2 → c 5 ≠ 0 → c 43 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k63 hu a2 p0)
   let p2:=fun hu=>k86 hu p1
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k220 p4 hu
   k60 p2 p5 a3
  have k439:c 18 = 0 → c 22 ≠ 0 → c 26 ≠ 2 → c 25 = 1 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k270 a3 hu
   let p1:=fun hu=>k343 hu a3
   let p2:=fun hu=>k437 hu a0 a3 a4 a5
   let p3:=nn (fun hu=>k41 p2 hu a2)
   let p4:=fun hu=>k240 hu p3
   let p5:=nn (fun hu=>k34 a1 p4 hu)
   let p6:=fun hu=>k304 hu p5
   let p7:=nn (fun hu=>k25 hu p1 p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k93 hu p3
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k48 hu p0 p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=fun hu=>k285 hu a0
   let p15:=fun hu=>k90 a3 hu
   let p16:=fun hu=>k438 hu p14 p15 a5
   let p17:=nn (fun hu=>k51 p13 hu p16)
   let p18:=fun hu=>k188 p17 hu
   let p19:=fun hu=>k157 p10 hu
   let p20:=nn (fun hu=>k61 hu p18 p19)
   let p21:=nn (fun hu=>k397 p20 p16 p14 hu)
   let p22:=fun hu=>k349 hu p21
   let p23:=fun hu=>k339 hu p20
   let p24:=fun hu=>k376 hu p3
   let p25:=nn (fun hu=>k2 p23 p24 hu)
   let p26:=fun hu=>k290 p25 hu
   k6 a4 p22 p26
  have k440:c 0 = 2 → c 42 ≠ 1 → c 33 ≠ 2 → c 5 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k290 a0 hu
   let p3:=nn (fun hu=>k6 a4 hu p2)
   let p4:=fun hu=>k349 p3 hu
   k397 p1 a2 a3 p4
  have k441:c 26 = 0 → c 0 ≠ 2 → c 53 ≠ 1 → c 32 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k375 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k310 a0 hu
   let p3:=nn (fun hu=>k78 p2 a2 hu)
   let p4:=fun hu=>k252 hu p3
   k435 p1 p4 a3 a4
  have k442:c 42 ≠ 1 → c 33 ≠ 2 → c 5 ≠ 0 → c 14 ≠ 0 → c 53 ≠ 1 → c 26 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k440 hu a0 a1 a2 a7
   let p1:=fun hu=>k441 hu p0 a4 a6 a7
   let p2:=nn (fun hu=>k41 p1 hu a5)
   let p3:=fun hu=>k376 hu p2
   let p4:=nn (fun hu=>k2 hu p3 p0)
   let p5:=fun hu=>k339 p4 hu
   let p6:=fun hu=>k93 hu p2
   let p7:=nn (fun hu=>k23 a3 p6 hu)
   let p8:=fun hu=>k157 p7 hu
   k61 p5 a0 p8
  have k443:c 5 ≠ 0 → c 14 ≠ 0 → c 53 ≠ 1 → c 26 ≠ 2 → c 25 = 1 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k90 a4 hu
   let p1:=fun hu=>k438 hu a0 p0 a6
   let p2:=fun hu=>k146 a4 hu
   let p3:=nn (fun hu=>k442 hu p1 a0 a1 a2 a3 p2 a5)
   let p4:=fun hu=>k188 hu p3
   let p5:=nn (fun hu=>k51 hu p4 p1)
   let p6:=fun hu=>k215 hu p5
   let p7:=fun hu=>k270 a4 hu
   let p8:=fun hu=>k156 hu p3
   let p9:=nn (fun hu=>k23 a1 p8 hu)
   let p10:=fun hu=>k166 p9 hu
   k48 p6 p7 p10
  have k444:c 26 ≠ 2 → c 25 = 1 → c 25 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k343 hu a1
   let p1:=fun hu=>k382 a1 hu
   let p2:=nn (fun hu=>k434 hu a0 a1 a2 a3 a5)
   let p3:=fun hu=>k335 hu p2
   let p4:=nn (fun hu=>k55 hu p1 p3)
   let p5:=fun hu=>k112 hu p4
   let p6:=fun hu=>k439 hu p5 a0 a1 a4 a5
   let p7:=fun hu=>k108 hu p2
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k34 p5 p9 hu)
   let p11:=fun hu=>k304 hu p10
   let p12:=nn (fun hu=>k25 hu p0 p11)
   let p13:=fun hu=>k167 hu p12
   let p14:=fun hu=>k180 p8 hu
   let p15:=nn (fun hu=>k443 hu p13 p14 a0 a1 a4 a5)
   let p16:=fun hu=>k173 p15 hu
   let p17:=fun hu=>k323 hu p2
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k349 hu p18
   let p20:=nn (fun hu=>k6 a4 p19 hu)
   let p21:=fun hu=>k290 hu p20
   let p22:=fun hu=>k146 a1 hu
   let p23:=fun hu=>k441 hu p21 p14 p22 a4
   let p24:=nn (fun hu=>k41 p23 hu a0)
   let p25:=fun hu=>k376 hu p24
   let p26:=nn (fun hu=>k2 hu p25 p21)
   let p27:=fun hu=>k339 p26 hu
   let p28:=fun hu=>k264 p18 hu
   let p29:=fun hu=>k93 hu p24
   let p30:=nn (fun hu=>k23 p13 p29 hu)
   let p31:=fun hu=>k157 p30 hu
   k61 p27 p28 p31
  have k445:c 18 = 1 → c 22 ≠ 2 → c 36 ≠ 1 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k34 hu p0 a1)
   let p2:=fun hu=>k112 p1 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k74 a3 p3 hu)
   let p5:=fun hu=>k335 hu p4
   k55 p2 a2 p5
  have k446:c 5 = 0 → c 18 ≠ 1 → c 0 ≠ 2 → c 14 ≠ 2 → c 43 ≠ 1 → c 25 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k408 hu a3 p0 a4 a5
   let p2:=fun hu=>k173 a0 hu
   let p3:=fun hu=>k285 a0 hu
   let p4:=nn (fun hu=>k29 p3 a1 hu)
   let p5:=fun hu=>k108 p4 hu
   let p6:=nn (fun hu=>k74 a6 hu p5)
   let p7:=fun hu=>k322 hu p6
   let p8:=nn (fun hu=>k52 p2 p7 hu)
   let p9:=fun hu=>k265 p8 hu
   let p10:=nn (fun hu=>k61 hu p1 p9)
   let p11:=fun hu=>k339 hu p10
   let p12:=fun hu=>k350 hu p8
   let p13:=nn (fun hu=>k6 a7 hu p12)
   let p14:=fun hu=>k289 hu p13
   k2 p11 p14 a2
  have k447:c 41 = 0 → c 2 = 1 → c 0 ≠ 2 → c 53 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k371 hu a0
   let p1:=nn (fun hu=>k415 a1 hu p0 a4 a2)
   let p2:=fun hu=>k291 a0 hu
   let p3:=nn (fun hu=>k78 p2 hu a3)
   k251 p1 p3
  have k448:c 41 = 1 → c 5 ≠ 0 → c 18 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a3)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k220 hu a0
   let p4:=nn (fun hu=>k11 a1 p3 hu)
   let p5:=fun hu=>k287 p4 hu
   k29 p2 a2 p5
  have k449:c 25 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k40 a2 hu a0)
   let p1:=nn (fun hu=>k444 hu p0 a0 a1 a3 a4)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k382 p0 hu
   let p4:=fun hu=>k445 hu p2 p3 a1
   let p5:=fun hu=>k377 hu p1
   let p6:=fun hu=>k94 hu p1
   let p7:=fun hu=>k90 p0 hu
   let p8:=fun hu=>k446 hu p4 p5 p6 p7 a0 a1 a3
   let p9:=fun hu=>k312 p1 hu
   let p10:=fun hu=>k448 hu p8 p4 p9
   let p11:=nn (fun hu=>k60 hu p10 a4)
   let p12:=fun hu=>k371 hu p11
   let p13:=fun hu=>k143 hu p0
   let p14:=nn (fun hu=>k18 p12 p13 hu)
   let p15:=fun hu=>k370 hu p14
   let p16:=fun hu=>k146 p0 hu
   let p17:=fun hu=>k435 hu p15 p16 a3
   let p18:=nn (fun hu=>k2 hu p17 p5)
   let p19:=fun hu=>k291 p11 hu
   let p20:=nn (fun hu=>k78 p19 hu p9)
   let p21:=fun hu=>k251 hu p20
   let p22:=nn (fun hu=>k17 hu p21 p15)
   k131 p18 p22
  have k450:c 14 = 1 → c 33 ≠ 1 → c 5 ≠ 0 → c 0 ≠ 2 → c 30 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=fun hu=>k165 a0 hu
   let p2:=nn (fun hu=>k48 hu p1 a4)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k51 p3 a1 hu)
   let p5:=fun hu=>k189 p4 hu
   let p6:=nn (fun hu=>k61 hu p0 p5)
   let p7:=fun hu=>k339 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a3)
   let p9:=fun hu=>k289 p8 hu
   let p10:=fun hu=>k263 hu p6
   let p11:=fun hu=>k139 hu p4
   let p12:=nn (fun hu=>k11 a2 hu p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=nn (fun hu=>k52 p10 p13 hu)
   let p15:=fun hu=>k350 hu p14
   k6 a5 p9 p15
  have k451:c 53 = 1 → c 26 = 2 → c 36 ≠ 2 → c 15 ≠ 2 → c 30 ≠ 2 → c 43 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k60 hu p0 a8)
   let p2:=fun hu=>k86 p1 hu
   let p3:=nn (fun hu=>k63 p2 hu a5)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k219 hu p1
   let p6:=fun hu=>k377 hu a1
   let p7:=fun hu=>k450 hu p4 p5 p6 a4 a7
   let p8:=fun hu=>k94 hu a1
   let p9:=nn (fun hu=>k23 hu p7 p8)
   let p10:=fun hu=>k167 p9 hu
   let p11:=nn (fun hu=>k25 p10 hu a3)
   let p12:=fun hu=>k303 p11 hu
   let p13:=fun hu=>k241 hu a1
   let p14:=nn (fun hu=>k34 hu p12 p13)
   let p15:=fun hu=>k112 p14 hu
   let p16:=nn (fun hu=>k55 p15 hu a2)
   let p17:=fun hu=>k334 p16 hu
   let p18:=fun hu=>k200 hu p14
   let p19:=fun hu=>k180 hu a0
   let p20:=nn (fun hu=>k29 p18 p19 hu)
   let p21:=fun hu=>k108 p20 hu
   k74 a6 p17 p21
  have k452:c 5 ≠ 0 → c 41 = 1 → c 53 ≠ 2 → c 22 ≠ 2 → c 14 ≠ 2 → c 25 = 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k87 a1 hu
   let p1:=fun hu=>k91 a5 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k272 hu p2
   let p4:=fun hu=>k438 hu a0 p0 a6
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k271 a5 hu
   let p8:=nn (fun hu=>k48 hu p6 p7)
   let p9:=fun hu=>k164 hu p8
   let p10:=nn (fun hu=>k448 a1 a0 hu a2)
   let p11:=fun hu=>k201 p10 hu
   let p12:=nn (fun hu=>k34 hu p11 a3)
   let p13:=fun hu=>k302 hu p12
   let p14:=fun hu=>k344 hu a5
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k168 hu p15
   k23 p9 p16 a4
  have k453:c 14 = 1 → c 34 ≠ 0 → c 18 ≠ 0 → c 0 ≠ 2 → c 22 ≠ 2 → c 15 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=fun hu=>k168 a0 hu
   let p2:=nn (fun hu=>k25 hu p1 a5)
   let p3:=fun hu=>k302 p2 hu
   let p4:=nn (fun hu=>k34 p3 hu a4)
   let p5:=fun hu=>k201 hu p4
   let p6:=nn (fun hu=>k29 a2 p5 hu)
   let p7:=fun hu=>k108 p6 hu
   let p8:=nn (fun hu=>k74 a6 hu p7)
   let p9:=fun hu=>k322 hu p8
   let p10:=nn (fun hu=>k52 a1 p9 hu)
   let p11:=fun hu=>k265 p10 hu
   let p12:=nn (fun hu=>k61 hu p0 p11)
   let p13:=fun hu=>k339 hu p12
   let p14:=fun hu=>k350 hu p10
   let p15:=nn (fun hu=>k6 a7 hu p14)
   let p16:=fun hu=>k289 hu p15
   k2 p13 p16 a3
  have k454:c 26 = 2 → c 25 = 2 → c 50 ≠ 0 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k383 a1 hu
   let p1:=fun hu=>k344 hu a1
   let p2:=fun hu=>k271 a1 hu
   let p3:=fun hu=>k91 a1 hu
   let p4:=fun hu=>k451 hu a0 p0 p1 p2 p3 a2 a3 a4
   let p5:=fun hu=>k312 a0 hu
   let p6:=nn (fun hu=>k78 hu p4 p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=nn (fun hu=>k60 p7 hu a4)
   let p9:=fun hu=>k241 hu a0
   let p10:=fun hu=>k94 hu a0
   let p11:=nn (fun hu=>k452 hu p8 p5 p9 p10 a1 a4)
   let p12:=fun hu=>k173 p11 hu
   let p13:=fun hu=>k179 hu p6
   let p14:=fun hu=>k377 hu a0
   let p15:=fun hu=>k453 hu p12 p13 p14 p9 p1 a2 a3
   let p16:=nn (fun hu=>k23 hu p15 p10)
   let p17:=fun hu=>k155 p16 hu
   let p18:=fun hu=>k137 p11 hu
   let p19:=fun hu=>k164 p16 hu
   let p20:=nn (fun hu=>k48 p19 hu p2)
   let p21:=fun hu=>k216 p20 hu
   let p22:=nn (fun hu=>k51 p18 p21 hu)
   let p23:=fun hu=>k189 p22 hu
   let p24:=nn (fun hu=>k61 p17 hu p23)
   let p25:=fun hu=>k264 hu p24
   let p26:=nn (fun hu=>k52 p12 p25 hu)
   let p27:=fun hu=>k167 p16 hu
   let p28:=nn (fun hu=>k25 p27 hu p1)
   let p29:=fun hu=>k303 p28 hu
   let p30:=nn (fun hu=>k34 hu p29 p9)
   let p31:=fun hu=>k112 p30 hu
   let p32:=nn (fun hu=>k55 p31 hu p0)
   let p33:=fun hu=>k334 p32 hu
   let p34:=nn (fun hu=>k74 a2 p33 hu)
   k323 p26 p34
  have k455:c 42 = 2 → c 14 ≠ 1 → c 33 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k51 a2 hu p3)
   let p5:=fun hu=>k216 hu p4
   k48 p2 p5 a3
  have k456:c 22 = 0 → c 0 ≠ 0 → c 34 ≠ 0 → c 26 ≠ 2 → c 36 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k376 hu p1
   let p3:=nn (fun hu=>k2 a1 p2 hu)
   let p4:=fun hu=>k290 p3 hu
   let p5:=nn (fun hu=>k6 a6 hu p4)
   let p6:=fun hu=>k112 a0 hu
   let p7:=nn (fun hu=>k55 p6 hu a4)
   let p8:=fun hu=>k334 p7 hu
   let p9:=nn (fun hu=>k74 a5 p8 hu)
   let p10:=fun hu=>k323 hu p9
   let p11:=nn (fun hu=>k52 a2 hu p10)
   k349 p5 p11
  have k457:c 22 = 1 → c 53 ≠ 1 → c 18 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k201 hu a0
   let p4:=nn (fun hu=>k29 a2 p3 hu)
   let p5:=fun hu=>k181 p4 hu
   k78 p2 a1 p5
  have k458:c 22 = 0 → c 42 ≠ 2 → c 34 ≠ 0 → c 26 ≠ 2 → c 36 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k456 a0 hu a2 a3 a4 a5 a6)
   let p1:=fun hu=>k339 p0 hu
   let p2:=nn (fun hu=>k61 p1 hu a1)
   let p3:=fun hu=>k264 hu p2
   let p4:=fun hu=>k112 a0 hu
   let p5:=nn (fun hu=>k55 p4 hu a4)
   let p6:=fun hu=>k334 p5 hu
   let p7:=nn (fun hu=>k74 a5 p6 hu)
   let p8:=fun hu=>k323 hu p7
   k52 a2 p3 p8
  have k459:c 0 = 1 → c 8 ≠ 0 → c 53 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k132 a0 hu
   let p4:=nn (fun hu=>k17 a1 p3 hu)
   let p5:=fun hu=>k252 p4 hu
   k78 p2 a2 p5
  have k460:c 0 ≠ 0 → c 0 ≠ 1 → c 22 ≠ 1 → c 18 ≠ 0 → c 34 ≠ 0 → c 26 ≠ 2 → c 36 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k456 hu a0 a4 a5 a6 a7 a8
   let p1:=nn (fun hu=>k34 p0 a2 hu)
   let p2:=fun hu=>k202 hu p1
   let p3:=nn (fun hu=>k29 a3 hu p2)
   let p4:=fun hu=>k107 p3 hu
   let p5:=nn (fun hu=>k2 a0 a1 hu)
   let p6:=fun hu=>k290 p5 hu
   let p7:=nn (fun hu=>k6 a8 hu p6)
   let p8:=fun hu=>k349 p7 hu
   let p9:=nn (fun hu=>k52 a4 p8 hu)
   let p10:=fun hu=>k323 p9 hu
   k74 a7 p4 p10
  have k461:c 5 = 0 → c 26 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 2 → c 9 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k60 p1 hu a7)
   let p3:=fun hu=>k372 hu p2
   let p4:=nn (fun hu=>k18 hu p3 a4)
   let p5:=fun hu=>k368 hu p4
   let p6:=fun hu=>k292 p2 hu
   let p7:=fun hu=>k459 hu p5 p6 a1
   let p8:=fun hu=>k457 hu p6 p0 a1
   let p9:=fun hu=>k173 a0 hu
   let p10:=nn (fun hu=>k460 hu p7 p8 p0 p9 a1 a2 a5 a6)
   let p11:=fun hu=>k375 p10 hu
   let p12:=nn (fun hu=>k41 p11 hu a1)
   let p13:=fun hu=>k93 hu p12
   let p14:=fun hu=>k137 a0 hu
   let p15:=fun hu=>k455 hu p13 p14 a3
   let p16:=fun hu=>k458 hu p15 p9 a1 a2 a5 a6
   let p17:=nn (fun hu=>k34 p16 p8 hu)
   let p18:=fun hu=>k202 hu p17
   let p19:=nn (fun hu=>k29 p0 hu p18)
   let p20:=fun hu=>k107 p19 hu
   let p21:=fun hu=>k339 p10 hu
   let p22:=nn (fun hu=>k61 p21 hu p15)
   let p23:=fun hu=>k264 hu p22
   let p24:=nn (fun hu=>k52 p9 p23 hu)
   let p25:=fun hu=>k323 p24 hu
   k74 a5 p20 p25
  have k462:c 43 ≠ 1 → c 14 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 30 ≠ 2 → c 43 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k63 hu a0 a5)
   let p1:=fun hu=>k272 hu p0
   let p2:=fun hu=>k438 hu a3 a0 a6
   let p3:=nn (fun hu=>k51 p1 hu p2)
   let p4:=fun hu=>k455 hu a1 p1 a4
   let p5:=nn (fun hu=>k61 a2 hu p4)
   k188 p3 p5
  have k463:c 0 = 0 → c 5 ≠ 0 → c 26 ≠ 2 → c 30 ≠ 2 → c 9 ≠ 2 → c 43 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=fun hu=>k375 a0 hu
   let p2:=nn (fun hu=>k41 p1 hu a2)
   let p3:=fun hu=>k93 hu p2
   let p4:=fun hu=>k339 a0 hu
   let p5:=nn (fun hu=>k462 hu p3 p4 a1 a3 a5 a6)
   let p6:=fun hu=>k87 hu p5
   let p7:=nn (fun hu=>k60 hu p6 a6)
   let p8:=fun hu=>k371 hu p7
   let p9:=nn (fun hu=>k18 p8 hu a4)
   let p10:=fun hu=>k369 hu p9
   let p11:=fun hu=>k291 p7 hu
   let p12:=fun hu=>k311 p2 hu
   let p13:=nn (fun hu=>k78 p11 p12 hu)
   let p14:=fun hu=>k252 hu p13
   k17 p0 p10 p14
  have k464:c 26 = 1 → c 0 ≠ 0 → c 5 ≠ 0 → c 30 ≠ 2 → c 32 ≠ 2 → c 9 ≠ 2 → c 43 ≠ 2 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k376 hu a0
   let p1:=nn (fun hu=>k2 a1 p0 hu)
   let p2:=fun hu=>k290 p1 hu
   let p3:=nn (fun hu=>k6 a7 hu p2)
   let p4:=fun hu=>k237 p3 hu
   let p5:=nn (fun hu=>k50 hu p4 a4)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k133 p1 hu
   let p8:=nn (fun hu=>k17 p6 hu p7)
   let p9:=fun hu=>k369 p8 hu
   let p10:=nn (fun hu=>k18 hu p9 a5)
   let p11:=fun hu=>k371 p10 hu
   let p12:=nn (fun hu=>k60 p11 hu a8)
   let p13:=fun hu=>k87 p12 hu
   let p14:=fun hu=>k93 hu a0
   let p15:=nn (fun hu=>k462 p13 p14 hu a2 a3 a6 a8)
   let p16:=fun hu=>k438 hu a2 p13 a8
   let p17:=nn (fun hu=>k440 p1 hu p16 a2 a7)
   k62 p15 p17
  have k465:c 41 = 1 → c 53 ≠ 0 → c 14 ≠ 0 → c 5 ≠ 0 → c 26 ≠ 2 → c 9 ≠ 2 → c 43 ≠ 2 → c 2 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a6)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k438 hu a3 p0 a8
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k188 p4 hu
   let p6:=fun hu=>k292 a0 hu
   let p7:=fun hu=>k372 hu a0
   let p8:=nn (fun hu=>k18 hu p7 a5)
   let p9:=fun hu=>k368 hu p8
   let p10:=nn (fun hu=>k78 a1 p6 hu)
   let p11:=fun hu=>k252 hu p10
   let p12:=nn (fun hu=>k17 p9 hu p11)
   let p13:=fun hu=>k135 p12 hu
   k442 p5 p3 a3 a2 p6 a4 p13 a7
  have k466:c 0 ≠ 2 → c 33 ≠ 1 → c 14 ≠ 0 → c 0 ≠ 0 → c 5 ≠ 0 → c 30 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k2 a3 hu a0)
   let p1:=fun hu=>k340 p0 hu
   let p2:=fun hu=>k450 hu a1 a4 a0 a5 a6
   let p3:=nn (fun hu=>k23 a2 p2 hu)
   let p4:=fun hu=>k157 p3 hu
   let p5:=nn (fun hu=>k61 hu p1 p4)
   let p6:=fun hu=>k263 hu p5
   let p7:=fun hu=>k289 p0 hu
   let p8:=nn (fun hu=>k6 a6 p7 hu)
   let p9:=fun hu=>k350 p8 hu
   let p10:=nn (fun hu=>k52 p6 hu p9)
   let p11:=fun hu=>k174 hu p10
   let p12:=fun hu=>k187 hu p5
   let p13:=nn (fun hu=>k51 p12 a1 hu)
   let p14:=fun hu=>k139 hu p13
   k11 a4 p11 p14
  have k467:c 50 ≠ 0 → c 25 ≠ 0 → c 41 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k449 hu a0 a1 a3 a2)
   let p1:=fun hu=>k454 hu p0 a0 a3 a2
   let p2:=fun hu=>k383 p0 hu
   let p3:=fun hu=>k271 p0 hu
   let p4:=fun hu=>k144 hu p0
   let p5:=fun hu=>k461 hu p1 p2 p3 p4 a0 a3 a2
   let p6:=fun hu=>k91 p0 hu
   let p7:=fun hu=>k463 hu p5 p1 p3 p4 p6 a2
   let p8:=fun hu=>k147 p0 hu
   let p9:=fun hu=>k464 hu p7 p5 p3 p8 p4 p6 a3 a2
   let p10:=nn (fun hu=>k41 hu p9 p1)
   let p11:=fun hu=>k310 p10 hu
   let p12:=fun hu=>k92 hu p10
   let p13:=fun hu=>k465 hu p11 p12 p5 p1 p4 p6 a3 a2
   let p14:=nn (fun hu=>k60 hu p13 a2)
   let p15:=fun hu=>k371 hu p14
   let p16:=nn (fun hu=>k18 p15 hu p4)
   let p17:=fun hu=>k369 hu p16
   let p18:=fun hu=>k86 p14 hu
   let p19:=nn (fun hu=>k63 p18 hu p6)
   let p20:=fun hu=>k273 hu p19
   let p21:=nn (fun hu=>k466 hu p20 p12 p7 p5 p3 a3)
   let p22:=fun hu=>k133 p21 hu
   let p23:=nn (fun hu=>k17 hu p17 p22)
   let p24:=fun hu=>k134 p23 hu
   let p25:=fun hu=>k290 p21 hu
   let p26:=nn (fun hu=>k6 a3 hu p25)
   let p27:=fun hu=>k237 p26 hu
   k50 p24 p27 p8
  have k468:c 56 = 2 → c 23 ≠ 1 → c 38 ≠ 0 → c 57 = 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k385 hu
   let p2:=nn (fun hu=>k394 hu a0 a3)
   let p3:=fun hu=>k222 hu p2
   let p4:=fun hu=>k298 hu a3
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k206 hu p5
   let p7:=fun hu=>k104 hu p2
   let p8:=fun hu=>k392 hu
   let p9:=nn (fun hu=>k49 p7 p8 hu)
   let p10:=fun hu=>k254 hu p9
   let p11:=nn (fun hu=>k19 hu p6 p10)
   let p12:=fun hu=>k281 p11 hu
   let p13:=fun hu=>k154 hu a3
   let p14:=nn (fun hu=>k27 p12 hu p13)
   let p15:=fun hu=>k246 p14 hu
   let p16:=fun hu=>k257 hu p11
   let p17:=fun hu=>k277 hu a0
   let p18:=fun hu=>k430 hu p15 p16 p17
   let p19:=fun hu=>k140 hu p2
   let p20:=fun hu=>k386 hu
   let p21:=nn (fun hu=>k5 p19 p20 hu)
   let p22:=fun hu=>k151 p21 hu
   let p23:=fun hu=>k198 p9 hu
   let p24:=fun hu=>k429 hu p16 p22 p23 a1 a2 a4
   let p25:=nn (fun hu=>k36 hu p18 p24)
   let p26:=fun hu=>k233 p25 hu
   let p27:=fun hu=>k431 hu p15 p17
   let p28:=nn (fun hu=>k42 p26 hu p27)
   let p29:=fun hu=>k182 p28 hu
   let p30:=nn (fun hu=>k72 p1 p29 hu)
   let p31:=fun hu=>k317 hu p30
   let p32:=fun hu=>k420 hu p31 p22 a1 a2
   let p33:=fun hu=>k193 hu p25
   let p34:=nn (fun hu=>k13 p33 hu p31)
   let p35:=fun hu=>k129 p34 hu
   let p36:=nn (fun hu=>k76 p32 p35 hu)
   let p37:=fun hu=>k85 hu p36
   let p38:=nn (fun hu=>k31 hu p0 p37)
   let p39:=fun hu=>k351 p38 hu
   let p40:=fun hu=>k324 p25 hu
   let p41:=fun hu=>k114 hu p25
   let p42:=nn (fun hu=>k467 hu p40 a4 p41)
   let p43:=fun hu=>k353 hu p42
   let p44:=fun hu=>k192 hu p36
   let p45:=nn (fun hu=>k59 p43 hu p44)
   let p46:=fun hu=>k300 p45 hu
   k80 p39 p46 p23
  have k469:c 4 ≠ 2 → c 24 ≠ 0 → c 11 ≠ 1 → c 45 ≠ 1 → c 4 ≠ 0 → c 23 ≠ 1 → c 38 ≠ 0 → c 47 ≠ 1 → c 16 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k9 a4 hu a0)
   let p2:=fun hu=>k231 p1 hu
   let p3:=nn (fun hu=>k77 p0 p2 hu)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k70 hu a7 p4)
   let p6:=fun hu=>k318 hu p5
   let p7:=fun hu=>k97 p1 hu
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=fun hu=>k367 hu p8
   let p10:=nn (fun hu=>k393 p5 hu p9 a8)
   let p11:=fun hu=>k104 hu p10
   let p12:=fun hu=>k392 hu
   let p13:=nn (fun hu=>k49 p11 p12 hu)
   let p14:=fun hu=>k254 hu p13
   let p15:=nn (fun hu=>k19 hu a2 p14)
   let p16:=fun hu=>k257 hu p15
   let p17:=fun hu=>k430 hu a3 p16 a0
   let p18:=fun hu=>k140 hu p10
   let p19:=fun hu=>k386 hu
   let p20:=nn (fun hu=>k5 p18 p19 hu)
   let p21:=fun hu=>k151 p20 hu
   let p22:=fun hu=>k198 p13 hu
   let p23:=fun hu=>k429 hu p16 p21 p22 a5 a6 a9
   k36 a1 p17 p23
  have k470:c 24 ≠ 0 → c 11 ≠ 1 → c 45 ≠ 1 → c 4 ≠ 0 → c 7 ≠ 0 → c 23 ≠ 1 → c 38 ≠ 0 → c 47 ≠ 1 → c 16 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k469 hu a0 a1 a2 a3 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k364 p0 hu
   let p2:=nn (fun hu=>k65 hu a2 p1)
   let p3:=fun hu=>k378 hu p2
   let p4:=fun hu=>k99 hu p2
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k232 p0 hu
   let p7:=nn (fun hu=>k77 p5 hu p6)
   let p8:=fun hu=>k355 hu p7
   let p9:=nn (fun hu=>k42 p4 p8 hu)
   let p10:=fun hu=>k235 hu p9
   let p11:=nn (fun hu=>k36 a0 hu p10)
   let p12:=fun hu=>k358 hu p11
   let p13:=nn (fun hu=>k7 p3 p12 hu)
   let p14:=fun hu=>k259 p13 hu
   let p15:=nn (fun hu=>k19 hu a1 p14)
   let p16:=fun hu=>k205 p15 hu
   let p17:=nn (fun hu=>k26 p16 hu a8)
   let p18:=fun hu=>k223 p17 hu
   let p19:=fun hu=>k253 p15 hu
   let p20:=fun hu=>k392 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k105 p21 hu
   let p23:=nn (fun hu=>k68 hu p18 p22)
   let p24:=fun hu=>k212 hu p23
   let p25:=fun hu=>k98 p0 hu
   let p26:=nn (fun hu=>k32 p24 hu p25)
   let p27:=fun hu=>k366 hu p26
   let p28:=fun hu=>k140 hu p23
   let p29:=fun hu=>k386 hu
   let p30:=nn (fun hu=>k5 p28 p29 hu)
   let p31:=fun hu=>k249 p30 hu
   k15 a4 p27 p31
  have k471:c 46 = 0 → c 21 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a1)
   let p2:=fun hu=>k366 hu p1
   let p3:=fun hu=>k140 hu a0
   let p4:=fun hu=>k386 hu
   let p5:=nn (fun hu=>k5 p3 p4 hu)
   let p6:=fun hu=>k249 p5 hu
   k15 a2 p2 p6
  have k472:c 55 = 2 → c 51 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k352 hu a0
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k84 p2 hu
   let p4:=fun hu=>k301 hu a0
   let p5:=nn (fun hu=>k59 a2 hu p4)
   let p6:=fun hu=>k191 p5 hu
   k76 p3 p6 a1
  have k473:c 31 = 2 → c 46 ≠ 0 → c 11 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k19 hu a2 p0)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k105 a0 hu
   let p4:=nn (fun hu=>k68 a1 hu p3)
   let p5:=fun hu=>k223 hu p4
   k26 p2 p5 a3
  have k474:c 4 = 2 → c 40 ≠ 0 → c 3 ≠ 0 → c 27 ≠ 0 → c 6 ≠ 0 → c 11 ≠ 1 → c 7 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k98 a0 hu
   let p2:=fun hu=>k471 hu p1 a6
   let p3:=fun hu=>k473 hu p2 a5 a7
   let p4:=nn (fun hu=>k49 hu p0 p3)
   let p5:=fun hu=>k197 p4 hu
   let p6:=fun hu=>k253 hu p4
   let p7:=nn (fun hu=>k19 p6 a5 hu)
   let p8:=fun hu=>k259 hu p7
   let p9:=nn (fun hu=>k7 a2 hu p8)
   let p10:=fun hu=>k243 p9 hu
   let p11:=nn (fun hu=>k80 p5 p10 hu)
   let p12:=fun hu=>k385 hu
   let p13:=fun hu=>k389 hu
   let p14:=fun hu=>k232 a0 hu
   let p15:=nn (fun hu=>k77 p13 hu p14)
   let p16:=fun hu=>k355 hu p15
   let p17:=nn (fun hu=>k42 a3 p16 hu)
   let p18:=fun hu=>k183 p17 hu
   let p19:=nn (fun hu=>k72 p12 hu p18)
   let p20:=fun hu=>k316 hu p19
   let p21:=nn (fun hu=>k13 a4 p20 hu)
   let p22:=fun hu=>k130 p21 hu
   k472 p11 p22 a1
  have k475:c 40 ≠ 0 → c 3 ≠ 0 → c 27 ≠ 0 → c 6 ≠ 0 → c 11 ≠ 1 → c 45 ≠ 1 → c 4 ≠ 0 → c 7 ≠ 0 → c 23 ≠ 1 → c 38 ≠ 0 → c 47 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k385 hu
   let p2:=fun hu=>k474 hu a0 a1 a2 a3 a4 a7 a11
   let p3:=fun hu=>k431 hu a5 p2
   let p4:=nn (fun hu=>k42 a2 hu p3)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k72 p1 p5 hu)
   let p7:=fun hu=>k317 hu p6
   let p8:=fun hu=>k389 hu
   let p9:=nn (fun hu=>k9 a6 hu p2)
   let p10:=fun hu=>k231 p9 hu
   let p11:=nn (fun hu=>k77 p8 p10 hu)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k70 hu a10 p12)
   let p14:=fun hu=>k318 hu p13
   let p15:=fun hu=>k97 p9 hu
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k367 hu p16
   let p18:=nn (fun hu=>k393 p13 hu p17 a11)
   let p19:=fun hu=>k140 hu p18
   let p20:=fun hu=>k386 hu
   let p21:=nn (fun hu=>k5 p19 p20 hu)
   let p22:=fun hu=>k151 p21 hu
   let p23:=fun hu=>k420 hu p7 p22 a8 a9
   let p24:=nn (fun hu=>k13 a3 hu p7)
   let p25:=fun hu=>k129 p24 hu
   let p26:=nn (fun hu=>k76 p23 p25 hu)
   let p27:=fun hu=>k85 hu p26
   let p28:=nn (fun hu=>k31 hu p0 p27)
   let p29:=fun hu=>k351 p28 hu
   let p30:=fun hu=>k192 hu p26
   let p31:=nn (fun hu=>k59 a0 hu p30)
   let p32:=fun hu=>k300 p31 hu
   let p33:=fun hu=>k104 hu p18
   let p34:=fun hu=>k392 hu
   let p35:=nn (fun hu=>k49 p33 p34 hu)
   let p36:=fun hu=>k198 p35 hu
   k80 p29 p32 p36
  have k476:c 11 ≠ 1 → c 45 ≠ 1 → c 41 ≠ 2 → c 4 ≠ 0 → c 7 ≠ 0 → c 23 ≠ 1 → c 38 ≠ 0 → c 47 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k470 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k357 hu p0
   let p2:=fun hu=>k233 p0 hu
   let p3:=fun hu=>k193 hu p0
   let p4:=nn (fun hu=>k475 hu p1 p2 p3 a0 a1 a3 a4 a5 a6 a7 a8)
   let p5:=fun hu=>k324 p0 hu
   let p6:=fun hu=>k114 hu p0
   let p7:=nn (fun hu=>k467 hu p5 a2 p6)
   k353 p4 p7
  have k477:c 57 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k119 hu a0
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k255 p2 hu
   let p4:=fun hu=>k124 hu a1
   let p5:=nn (fun hu=>k56 hu p3 p4)
   let p6:=fun hu=>k278 hu p5
   let p7:=fun hu=>k127 hu a0
   let p8:=nn (fun hu=>k46 p6 hu p7)
   let p9:=fun hu=>k314 p8 hu
   let p10:=fun hu=>k171 hu p8
   let p11:=fun hu=>k305 p5 hu
   let p12:=fun hu=>k361 hu a1
   let p13:=fun hu=>k468 hu p10 p11 a0 p12
   let p14:=nn (fun hu=>k81 hu p9 p13)
   let p15:=fun hu=>k184 hu p14
   let p16:=fun hu=>k154 hu a0
   let p17:=nn (fun hu=>k27 p15 hu p16)
   let p18:=fun hu=>k282 hu p17
   let p19:=fun hu=>k246 p17 hu
   let p20:=fun hu=>k275 hu p14
   let p21:=fun hu=>k109 hu p14
   let p22:=fun hu=>k158 p2 hu
   let p23:=fun hu=>k298 hu a0
   k476 p18 p19 p12 p20 p21 p10 p11 p22 p23
  have k478:c 29 = 0 → c 23 ≠ 1 → c 38 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a3)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k170 hu a0
   let p4:=nn (fun hu=>k35 p3 a1 hu)
   let p5:=fun hu=>k347 p4 hu
   k57 a2 p2 p5
  have k479:c 4 ≠ 0 → c 56 ≠ 2 → c 23 ≠ 1 → c 38 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k361 hu a8
   let p1:=nn (fun hu=>k476 a5 a4 p0 a0 a7 a2 a3 hu a6)
   let p2:=fun hu=>k226 hu p1
   let p3:=nn (fun hu=>k26 hu p2 a6)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k477 hu a8
   let p6:=nn (fun hu=>k82 p4 hu p5)
   let p7:=fun hu=>k153 hu p6
   let p8:=fun hu=>k205 hu p3
   let p9:=nn (fun hu=>k19 p8 a5 hu)
   let p10:=fun hu=>k283 p9 hu
   let p11:=nn (fun hu=>k27 hu p7 p10)
   let p12:=fun hu=>k389 hu
   let p13:=fun hu=>k148 p1 hu
   let p14:=nn (fun hu=>k77 p12 p13 hu)
   let p15:=fun hu=>k232 hu p14
   let p16:=nn (fun hu=>k9 a0 hu p15)
   let p17:=fun hu=>k276 p16 hu
   let p18:=nn (fun hu=>k81 hu p17 a1)
   k184 p11 p18
  have k480:c 56 ≠ 2 → c 23 ≠ 1 → c 38 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k479 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k275 p0 hu
   let p2:=nn (fun hu=>k81 p1 hu a0)
   let p3:=fun hu=>k185 hu p2
   let p4:=fun hu=>k362 p0 hu
   let p5:=nn (fun hu=>k65 p4 a3 hu)
   let p6:=fun hu=>k247 hu p5
   let p7:=nn (fun hu=>k27 hu p3 p6)
   let p8:=fun hu=>k152 p7 hu
   let p9:=fun hu=>k477 hu a7
   let p10:=nn (fun hu=>k82 p8 hu p9)
   let p11:=fun hu=>k297 hu p10
   let p12:=nn (fun hu=>k26 hu p11 a5)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k96 p0 hu
   let p15:=fun hu=>k110 hu p2
   let p16:=nn (fun hu=>k15 a6 p15 hu)
   let p17:=fun hu=>k367 p16 hu
   let p18:=nn (fun hu=>k32 p14 hu p17)
   let p19:=fun hu=>k319 p18 hu
   let p20:=fun hu=>k388 hu
   let p21:=fun hu=>k118 hu p10
   let p22:=nn (fun hu=>k21 p20 p21 hu)
   let p23:=fun hu=>k159 p22 hu
   k70 p13 p19 p23
  have k481:c 23 ≠ 1 → c 38 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k124 hu a6
   let p1:=fun hu=>k478 hu a0 a1 p0
   let p2:=nn (fun hu=>k480 hu a0 a1 a2 a3 a4 a5 a6)
   let p3:=fun hu=>k315 hu p2
   let p4:=nn (fun hu=>k46 p1 hu p3)
   let p5:=fun hu=>k126 p4 hu
   let p6:=fun hu=>k477 hu a6
   let p7:=nn (fun hu=>k82 hu p5 p6)
   let p8:=fun hu=>k296 hu p7
   let p9:=nn (fun hu=>k26 p8 hu a4)
   let p10:=fun hu=>k223 p9 hu
   let p11:=fun hu=>k361 hu a6
   let p12:=fun hu=>k226 p9 hu
   let p13:=nn (fun hu=>k476 a3 a2 p11 hu a5 a0 a1 p12 a4)
   let p14:=fun hu=>k96 p13 hu
   let p15:=fun hu=>k111 hu p2
   let p16:=nn (fun hu=>k15 a5 hu p15)
   let p17:=fun hu=>k366 p16 hu
   let p18:=nn (fun hu=>k32 p14 p17 hu)
   let p19:=fun hu=>k214 p18 hu
   let p20:=nn (fun hu=>k68 hu p10 p19)
   let p21:=fun hu=>k104 hu p20
   let p22:=fun hu=>k392 hu
   let p23:=nn (fun hu=>k49 p21 p22 hu)
   let p24:=fun hu=>k254 hu p23
   let p25:=nn (fun hu=>k19 hu a3 p24)
   let p26:=fun hu=>k257 hu p25
   let p27:=fun hu=>k277 hu p2
   let p28:=fun hu=>k430 hu a2 p26 p27
   let p29:=fun hu=>k140 hu p20
   let p30:=fun hu=>k386 hu
   let p31:=nn (fun hu=>k5 p29 p30 hu)
   let p32:=fun hu=>k151 p31 hu
   let p33:=fun hu=>k198 p23 hu
   let p34:=fun hu=>k429 hu p26 p32 p33 a0 a1 p11
   let p35:=nn (fun hu=>k36 hu p28 p34)
   let p36:=fun hu=>k193 hu p35
   let p37:=fun hu=>k385 hu
   let p38:=fun hu=>k233 p35 hu
   let p39:=fun hu=>k431 hu a2 p27
   let p40:=nn (fun hu=>k42 p38 hu p39)
   let p41:=fun hu=>k182 p40 hu
   let p42:=nn (fun hu=>k72 p37 p41 hu)
   let p43:=fun hu=>k317 hu p42
   let p44:=nn (fun hu=>k13 p36 hu p43)
   let p45:=fun hu=>k420 hu p43 p32 a0 a1
   let p46:=fun hu=>k362 p13 hu
   let p47:=nn (fun hu=>k65 p46 a2 hu)
   let p48:=fun hu=>k380 hu p47
   let p49:=nn (fun hu=>k7 p26 hu p48)
   let p50:=fun hu=>k243 p49 hu
   let p51:=nn (fun hu=>k80 hu p50 p33)
   let p52:=fun hu=>k351 hu p51
   let p53:=fun hu=>k387 hu
   let p54:=nn (fun hu=>k31 p52 p53 hu)
   let p55:=fun hu=>k85 p54 hu
   let p56:=nn (fun hu=>k76 p45 hu p55)
   k129 p44 p56
  have k482:c 4 = 0 → c 17 ≠ 2 → c 21 ≠ 2 → c 56 ≠ 2 → c 16 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k81 p0 hu a3)
   let p2:=fun hu=>k185 hu p1
   let p3:=nn (fun hu=>k27 hu p2 a1)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k82 p4 hu a5)
   let p6:=fun hu=>k297 hu p5
   let p7:=nn (fun hu=>k26 hu p6 a4)
   let p8:=fun hu=>k225 p7 hu
   let p9:=fun hu=>k96 a0 hu
   let p10:=nn (fun hu=>k32 p9 hu a2)
   let p11:=fun hu=>k319 p10 hu
   let p12:=fun hu=>k388 hu
   let p13:=fun hu=>k118 hu p5
   let p14:=nn (fun hu=>k21 p12 p13 hu)
   let p15:=fun hu=>k159 p14 hu
   k70 p8 p11 p15
  have k483:c 16 = 0 → c 47 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k296 a0 hu
   let p2:=nn (fun hu=>k82 p1 hu a2)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k225 a0 hu
   let p5:=nn (fun hu=>k70 p4 a1 hu)
   let p6:=fun hu=>k159 hu p5
   k21 p0 p3 p6
  have k484:c 4 = 2 → c 3 ≠ 2 → c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k364 a0 hu
   let p1:=nn (fun hu=>k65 hu a2 p0)
   let p2:=fun hu=>k378 hu p1
   let p3:=fun hu=>k99 hu p1
   let p4:=nn (fun hu=>k7 p2 hu a1)
   let p5:=fun hu=>k358 p4 hu
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k232 a0 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k355 hu p8
   let p10:=nn (fun hu=>k42 p3 p9 hu)
   let p11:=fun hu=>k235 hu p10
   let p12:=nn (fun hu=>k36 hu p5 p11)
   let p13:=fun hu=>k193 hu p12
   let p14:=nn (fun hu=>k474 a0 hu p2 p3 p13 a3 a5 a4)
   let p15:=fun hu=>k324 p12 hu
   let p16:=fun hu=>k114 hu p12
   let p17:=nn (fun hu=>k467 hu p15 a6 p16)
   k353 p14 p17
  have k485:c 7 = 2 → c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k367 a0 hu
   let p2:=fun hu=>k471 hu p1 a4
   let p3:=fun hu=>k473 hu p2 a2 a3
   let p4:=nn (fun hu=>k49 hu p0 p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=nn (fun hu=>k19 p5 a2 hu)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k111 a0 hu
   let p9:=fun hu=>k477 hu a5
   let p10:=fun hu=>k482 hu p7 p1 p8 a3 p9
   let p11:=fun hu=>k259 hu p6
   let p12:=fun hu=>k361 hu a5
   let p13:=fun hu=>k484 hu p11 a1 a2 a3 a4 p12
   let p14:=nn (fun hu=>k9 p10 hu p13)
   let p15:=fun hu=>k97 p14 hu
   let p16:=nn (fun hu=>k32 hu p15 p1)
   let p17:=fun hu=>k318 p16 hu
   let p18:=fun hu=>k389 hu
   let p19:=fun hu=>k231 p14 hu
   let p20:=nn (fun hu=>k77 p18 p19 hu)
   let p21:=fun hu=>k149 hu p20
   let p22:=nn (fun hu=>k70 p17 hu p21)
   let p23:=fun hu=>k226 hu p22
   let p24:=nn (fun hu=>k26 hu p23 a3)
   let p25:=fun hu=>k276 p14 hu
   let p26:=nn (fun hu=>k81 hu p25 p8)
   let p27:=fun hu=>k184 hu p26
   let p28:=nn (fun hu=>k27 p27 hu p7)
   let p29:=fun hu=>k153 p28 hu
   let p30:=nn (fun hu=>k82 hu p29 p9)
   k296 p24 p30
  have k486:c 51 = 2 → c 49 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k309 hu a0
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k178 hu a0
   let p5:=nn (fun hu=>k30 a2 hu p4)
   let p6:=fun hu=>k161 p5 hu
   k73 p3 p6 a1
  have k487:c 45 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k485 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k15 a3 hu p1)
   let p3:=fun hu=>k329 p2 hu
   let p4:=nn (fun hu=>k481 p3 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k305 hu p4
   let p6:=fun hu=>k124 hu a4
   let p7:=nn (fun hu=>k56 p5 hu p6)
   let p8:=fun hu=>k279 hu p7
   let p9:=fun hu=>k345 hu p4
   let p10:=nn (fun hu=>k35 p9 p3 hu)
   let p11:=fun hu=>k172 p10 hu
   let p12:=nn (fun hu=>k46 hu p8 p11)
   let p13:=fun hu=>k125 p12 hu
   let p14:=fun hu=>k477 hu a4
   let p15:=nn (fun hu=>k82 p13 hu p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=nn (fun hu=>k26 hu p16 a2)
   let p18:=fun hu=>k222 p17 hu
   let p19:=fun hu=>k473 hu p18 a1 a2
   let p20:=nn (fun hu=>k49 hu p0 p19)
   let p21:=fun hu=>k197 p20 hu
   let p22:=fun hu=>k122 p10 hu
   let p23:=fun hu=>k326 hu p4
   let p24:=fun hu=>k486 hu p22 p23
   let p25:=fun hu=>k266 p4 hu
   let p26:=fun hu=>k390 hu
   let p27:=fun hu=>k116 p7 hu
   let p28:=nn (fun hu=>k79 p26 p27 hu)
   let p29:=fun hu=>k204 hu p28
   let p30:=nn (fun hu=>k64 p25 hu p29)
   let p31:=fun hu=>k337 p30 hu
   let p32:=nn (fun hu=>k76 hu p31 p24)
   let p33:=fun hu=>k190 hu p32
   let p34:=fun hu=>k472 hu p24 p33
   let p35:=nn (fun hu=>k80 p21 hu p34)
   let p36:=fun hu=>k243 hu p35
   let p37:=fun hu=>k205 hu p17
   let p38:=nn (fun hu=>k19 p37 a1 hu)
   let p39:=fun hu=>k259 hu p38
   let p40:=nn (fun hu=>k7 hu p36 p39)
   let p41:=fun hu=>k357 p40 hu
   let p42:=fun hu=>k128 hu p32
   let p43:=fun hu=>k385 hu
   let p44:=fun hu=>k284 hu p32
   let p45:=fun hu=>k295 hu p28
   let p46:=nn (fun hu=>k53 p44 hu p45)
   let p47:=fun hu=>k210 p46 hu
   let p48:=nn (fun hu=>k72 p43 p47 hu)
   let p49:=fun hu=>k317 hu p48
   let p50:=nn (fun hu=>k13 p42 hu p49)
   let p51:=fun hu=>k194 p50 hu
   let p52:=fun hu=>k300 hu p35
   let p53:=nn (fun hu=>k59 p33 p52 hu)
   let p54:=fun hu=>k354 p53 hu
   let p55:=fun hu=>k153 hu p15
   let p56:=fun hu=>k313 p12 hu
   let p57:=fun hu=>k110 p2 hu
   let p58:=nn (fun hu=>k81 p56 p57 hu)
   let p59:=fun hu=>k186 hu p58
   let p60:=nn (fun hu=>k27 hu p55 p59)
   let p61:=fun hu=>k260 hu p60
   let p62:=fun hu=>k332 p2 hu
   let p63:=nn (fun hu=>k22 p61 p62 hu)
   let p64:=fun hu=>k209 hu p63
   let p65:=fun hu=>k361 hu a4
   let p66:=fun hu=>k419 p54 hu p64 p65
   k36 p41 p51 p66
  have k488:c 24 = 2 → c 55 ≠ 2 → c 40 ≠ 0 → c 3 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k7 hu a3 p0)
   let p2:=fun hu=>k242 p1 hu
   let p3:=nn (fun hu=>k80 p2 hu a1)
   let p4:=fun hu=>k300 hu p3
   let p5:=nn (fun hu=>k59 a2 p4 hu)
   let p6:=fun hu=>k354 p5 hu
   let p7:=nn (fun hu=>k419 p6 a0 hu a4)
   let p8:=fun hu=>k377 p7 hu
   let p9:=fun hu=>k325 a0 hu
   let p10:=fun hu=>k341 p7 hu
   k428 p8 p9 a4 p10 p6
  have k489:c 3 = 0 → c 24 ≠ 2 → c 55 ≠ 2 → c 51 ≠ 1 → c 35 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k242 a0 hu
   let p2:=nn (fun hu=>k80 p1 hu a2)
   let p3:=fun hu=>k300 hu p2
   let p4:=nn (fun hu=>k59 a5 p3 hu)
   let p5:=fun hu=>k192 p4 hu
   let p6:=nn (fun hu=>k76 hu a3 p5)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k53 p7 hu a4)
   let p9:=fun hu=>k210 p8 hu
   let p10:=fun hu=>k128 hu p6
   let p11:=fun hu=>k357 a0 hu
   let p12:=nn (fun hu=>k36 p11 hu a1)
   let p13:=fun hu=>k194 hu p12
   let p14:=nn (fun hu=>k13 p10 p13 hu)
   let p15:=fun hu=>k317 p14 hu
   k72 p0 p9 p15
  have k490:c 11 = 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k392 hu
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=nn (fun hu=>k473 p2 hu a3 a4)
   let p4:=fun hu=>k140 hu p3
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k249 p6 hu
   let p8:=nn (fun hu=>k15 a5 hu p7)
   let p9:=fun hu=>k205 a0 hu
   let p10:=nn (fun hu=>k26 p9 hu a4)
   let p11:=fun hu=>k297 p10 hu
   let p12:=nn (fun hu=>k82 hu p11 a6)
   let p13:=fun hu=>k125 hu p12
   let p14:=nn (fun hu=>k46 p13 a1 hu)
   let p15:=fun hu=>k172 hu p14
   let p16:=nn (fun hu=>k35 a2 hu p15)
   k329 p8 p16
  have k491:c 38 = 0 → c 40 ≠ 0 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k487 hu a2 a3 a4 a5)
   let p1:=fun hu=>k379 hu p0
   let p2:=fun hu=>k305 hu a0
   let p3:=fun hu=>k124 hu a5
   let p4:=nn (fun hu=>k56 p2 hu p3)
   let p5:=fun hu=>k279 hu p4
   let p6:=fun hu=>k345 hu a0
   let p7:=fun hu=>k477 hu a5
   let p8:=fun hu=>k490 hu p5 p6 a2 a3 a4 p7
   let p9:=nn (fun hu=>k19 p8 a2 hu)
   let p10:=fun hu=>k259 hu p9
   let p11:=nn (fun hu=>k7 hu p1 p10)
   let p12:=fun hu=>k363 hu p0
   let p13:=fun hu=>k389 hu
   let p14:=fun hu=>k246 hu p0
   let p15:=fun hu=>k283 p9 hu
   let p16:=nn (fun hu=>k27 hu p14 p15)
   let p17:=fun hu=>k152 p16 hu
   let p18:=nn (fun hu=>k82 p17 hu p7)
   let p19:=fun hu=>k297 hu p18
   let p20:=nn (fun hu=>k26 hu p19 a3)
   let p21:=nn (fun hu=>k483 p20 hu p7)
   let p22:=fun hu=>k148 p21 hu
   let p23:=nn (fun hu=>k77 p13 p22 hu)
   let p24:=fun hu=>k232 hu p23
   let p25:=nn (fun hu=>k9 hu p12 p24)
   let p26:=fun hu=>k96 p25 hu
   let p27:=fun hu=>k319 hu p21
   let p28:=nn (fun hu=>k32 p26 p27 hu)
   let p29:=fun hu=>k367 hu p28
   let p30:=nn (fun hu=>k15 a4 hu p29)
   let p31:=fun hu=>k329 p30 hu
   let p32:=nn (fun hu=>k35 p6 p31 hu)
   let p33:=fun hu=>k122 p32 hu
   let p34:=fun hu=>k326 hu a0
   let p35:=fun hu=>k486 hu p33 p34
   let p36:=fun hu=>k472 hu p35 a1
   let p37:=fun hu=>k361 hu a5
   let p38:=fun hu=>k488 hu p36 a1 p1 p37
   let p39:=fun hu=>k266 a0 hu
   let p40:=fun hu=>k390 hu
   let p41:=fun hu=>k116 p4 hu
   let p42:=nn (fun hu=>k79 p40 p41 hu)
   let p43:=fun hu=>k204 hu p42
   let p44:=nn (fun hu=>k64 p39 hu p43)
   let p45:=fun hu=>k337 p44 hu
   let p46:=fun hu=>k295 hu p42
   k489 p11 p38 p36 p45 p46 a1
  have k492:c 17 = 2 → c 4 ≠ 1 → c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k19 hu a2 p0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k392 hu
   let p4:=nn (fun hu=>k49 p2 p3 hu)
   let p5:=nn (fun hu=>k473 p4 hu a2 a3)
   let p6:=nn (fun hu=>k471 p5 hu a4)
   let p7:=fun hu=>k98 hu p6
   let p8:=nn (fun hu=>k9 hu a1 p7)
   let p9:=fun hu=>k275 p8 hu
   let p10:=fun hu=>k140 hu p5
   let p11:=fun hu=>k386 hu
   let p12:=nn (fun hu=>k5 p10 p11 hu)
   let p13:=fun hu=>k249 p12 hu
   let p14:=nn (fun hu=>k15 a4 hu p13)
   let p15:=fun hu=>k110 p14 hu
   let p16:=fun hu=>k186 a0 hu
   k81 p9 p15 p16
  have k493:c 11 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k487 hu a0 a1 a2 a3)
   let p1:=fun hu=>k246 hu p0
   let p2:=fun hu=>k363 hu p0
   let p3:=fun hu=>k492 hu p2 a0 a1 a2
   let p4:=nn (fun hu=>k27 hu p1 p3)
   let p5:=fun hu=>k152 p4 hu
   let p6:=fun hu=>k477 hu a3
   let p7:=nn (fun hu=>k82 p5 hu p6)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k184 p4 hu
   let p10:=fun hu=>k389 hu
   let p11:=fun hu=>k297 hu p7
   let p12:=nn (fun hu=>k26 hu p11 a1)
   let p13:=nn (fun hu=>k483 p12 hu p6)
   let p14:=fun hu=>k148 p13 hu
   let p15:=nn (fun hu=>k77 p10 p14 hu)
   let p16:=fun hu=>k232 hu p15
   let p17:=nn (fun hu=>k9 hu p2 p16)
   let p18:=fun hu=>k96 p17 hu
   let p19:=fun hu=>k319 hu p13
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   let p21:=fun hu=>k367 hu p20
   let p22:=nn (fun hu=>k15 a2 hu p21)
   let p23:=fun hu=>k110 p22 hu
   let p24:=nn (fun hu=>k81 p9 p23 hu)
   let p25:=fun hu=>k315 hu p24
   let p26:=nn (fun hu=>k46 hu p8 p25)
   let p27:=fun hu=>k329 p22 hu
   let p28:=fun hu=>k124 hu a3
   let p29:=nn (fun hu=>k478 p26 p27 hu p28)
   let p30:=fun hu=>k266 p29 hu
   let p31:=nn (fun hu=>k491 p29 hu a0 a1 a2 a3)
   let p32:=fun hu=>k190 p31 hu
   let p33:=fun hu=>k170 hu p26
   let p34:=nn (fun hu=>k35 p33 p27 hu)
   let p35:=fun hu=>k122 p34 hu
   let p36:=fun hu=>k326 hu p29
   let p37:=fun hu=>k486 hu p35 p36
   let p38:=nn (fun hu=>k76 p32 hu p37)
   let p39:=fun hu=>k337 hu p38
   let p40:=fun hu=>k390 hu
   let p41:=fun hu=>k278 p26 hu
   let p42:=nn (fun hu=>k56 p41 hu p28)
   let p43:=fun hu=>k116 p42 hu
   let p44:=nn (fun hu=>k79 p40 p43 hu)
   let p45:=fun hu=>k204 hu p44
   k64 p30 p39 p45
  have k494:c 17 = 0 → c 7 = 1 → c 27 ≠ 2 → c 29 ≠ 1 → c 3 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=fun hu=>k184 a0 hu
   let p2:=fun hu=>k110 a1 hu
   let p3:=nn (fun hu=>k81 p1 p2 hu)
   let p4:=fun hu=>k315 hu p3
   let p5:=nn (fun hu=>k46 hu a3 p4)
   let p6:=fun hu=>k170 hu p5
   let p7:=fun hu=>k329 a1 hu
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k124 hu a5
   let p11:=nn (fun hu=>k478 p5 p7 hu p10)
   let p12:=fun hu=>k326 hu p11
   let p13:=fun hu=>k486 hu p9 p12
   let p14:=fun hu=>k266 p11 hu
   let p15:=fun hu=>k390 hu
   let p16:=fun hu=>k278 p5 hu
   let p17:=nn (fun hu=>k56 p16 hu p10)
   let p18:=fun hu=>k116 p17 hu
   let p19:=nn (fun hu=>k79 p15 p18 hu)
   let p20:=fun hu=>k204 hu p19
   let p21:=nn (fun hu=>k64 p14 hu p20)
   let p22:=fun hu=>k337 p21 hu
   let p23:=nn (fun hu=>k76 hu p22 p13)
   let p24:=fun hu=>k190 hu p23
   let p25:=fun hu=>k472 hu p13 p24
   let p26:=fun hu=>k361 hu a5
   let p27:=fun hu=>k488 hu p25 p24 a4 p26
   let p28:=fun hu=>k295 hu p19
   let p29:=fun hu=>k489 hu p27 p25 p22 p28 p24
   let p30:=nn (fun hu=>k7 p29 a4 hu)
   let p31:=fun hu=>k380 p30 hu
   let p32:=nn (fun hu=>k65 p0 hu p31)
   let p33:=fun hu=>k100 hu p32
   let p34:=nn (fun hu=>k42 hu p33 a2)
   let p35:=fun hu=>k233 hu p34
   let p36:=fun hu=>k128 hu p23
   let p37:=fun hu=>k385 hu
   let p38:=fun hu=>k284 hu p23
   let p39:=nn (fun hu=>k53 p38 hu p28)
   let p40:=fun hu=>k210 p39 hu
   let p41:=nn (fun hu=>k72 p37 p40 hu)
   let p42:=fun hu=>k317 hu p41
   let p43:=nn (fun hu=>k13 p36 hu p42)
   let p44:=fun hu=>k194 p43 hu
   k36 p35 p44 p27
  have k495:c 51 = 0 → c 6 ≠ 2 → c 38 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 hu a0
   let p1:=fun hu=>k391 hu
   let p2:=nn (fun hu=>k45 p0 p1 hu)
   let p3:=nn (fun hu=>k420 a0 a1 hu a3 a2)
   k103 p2 p3
  have k496:c 7 = 1 → c 27 ≠ 2 → c 4 ≠ 2 → c 29 ≠ 1 → c 17 ≠ 1 → c 3 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k385 hu
   let p2:=fun hu=>k110 a0 hu
   let p3:=fun hu=>k494 hu a0 a1 a3 a5 a6
   let p4:=nn (fun hu=>k27 p3 a4 hu)
   let p5:=fun hu=>k186 p4 hu
   let p6:=nn (fun hu=>k81 hu p2 p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=nn (fun hu=>k9 p7 hu a2)
   let p9:=fun hu=>k363 p8 hu
   let p10:=fun hu=>k247 p4 hu
   let p11:=nn (fun hu=>k65 hu p9 p10)
   let p12:=fun hu=>k99 hu p11
   let p13:=nn (fun hu=>k42 p12 hu a1)
   let p14:=fun hu=>k182 p13 hu
   let p15:=nn (fun hu=>k72 p1 p14 hu)
   let p16:=fun hu=>k317 hu p15
   let p17:=fun hu=>k329 a0 hu
   let p18:=fun hu=>k313 hu p6
   let p19:=nn (fun hu=>k46 p18 a3 hu)
   let p20:=fun hu=>k172 hu p19
   let p21:=nn (fun hu=>k35 hu p17 p20)
   let p22:=fun hu=>k345 p21 hu
   let p23:=fun hu=>k495 hu p16 p22 p17
   let p24:=fun hu=>k378 hu p11
   let p25:=fun hu=>k430 hu p9 p24 a2
   let p26:=nn (fun hu=>k7 p24 a5 hu)
   let p27:=fun hu=>k359 p26 hu
   let p28:=nn (fun hu=>k36 hu p25 p27)
   let p29:=fun hu=>k193 hu p28
   let p30:=nn (fun hu=>k13 p29 hu p16)
   let p31:=fun hu=>k129 p30 hu
   let p32:=nn (fun hu=>k76 p23 p31 hu)
   let p33:=fun hu=>k85 hu p32
   let p34:=nn (fun hu=>k31 hu p0 p33)
   let p35:=fun hu=>k351 p34 hu
   let p36:=fun hu=>k324 p28 hu
   let p37:=fun hu=>k361 hu a6
   let p38:=fun hu=>k114 hu p28
   let p39:=nn (fun hu=>k467 hu p36 p37 p38)
   let p40:=fun hu=>k353 hu p39
   let p41:=fun hu=>k192 hu p32
   let p42:=nn (fun hu=>k59 p40 hu p41)
   let p43:=fun hu=>k300 p42 hu
   let p44:=fun hu=>k244 p26 hu
   k80 p35 p43 p44
  have k497:c 51 = 2 → c 40 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k85 hu a0
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k351 p2 hu
   let p4:=fun hu=>k192 hu a0
   let p5:=nn (fun hu=>k59 a1 hu p4)
   let p6:=fun hu=>k300 p5 hu
   k80 p3 p6 a2
  have k498:c 16 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k389 hu
   let p2:=nn (fun hu=>k493 hu a0 a1 a2)
   let p3:=fun hu=>k206 p2 hu
   let p4:=nn (fun hu=>k26 hu p3 a0)
   let p5:=fun hu=>k477 hu a2
   let p6:=nn (fun hu=>k483 p4 hu p5)
   let p7:=fun hu=>k148 p6 hu
   let p8:=nn (fun hu=>k77 p1 p7 hu)
   let p9:=fun hu=>k356 hu p8
   let p10:=fun hu=>k232 hu p8
   let p11:=fun hu=>k296 p4 hu
   let p12:=nn (fun hu=>k82 p11 hu p5)
   let p13:=fun hu=>k126 hu p12
   let p14:=fun hu=>k282 p2 hu
   let p15:=fun hu=>k258 hu p2
   let p16:=fun hu=>k496 hu p9 p10 p13 p14 p15 a2
   let p17:=nn (fun hu=>k15 a1 p16 hu)
   let p18:=fun hu=>k249 hu p17
   let p19:=nn (fun hu=>k5 hu p0 p18)
   let p20:=fun hu=>k150 p19 hu
   let p21:=fun hu=>k319 hu p6
   let p22:=fun hu=>k367 p17 hu
   let p23:=nn (fun hu=>k32 hu p21 p22)
   let p24:=fun hu=>k96 hu p23
   let p25:=nn (fun hu=>k9 p24 hu p10)
   let p26:=fun hu=>k363 p25 hu
   let p27:=fun hu=>k276 p25 hu
   let p28:=fun hu=>k111 p17 hu
   let p29:=nn (fun hu=>k81 hu p27 p28)
   let p30:=fun hu=>k184 hu p29
   let p31:=nn (fun hu=>k27 p30 p14 hu)
   let p32:=fun hu=>k247 p31 hu
   let p33:=nn (fun hu=>k65 hu p26 p32)
   let p34:=fun hu=>k378 hu p33
   let p35:=fun hu=>k430 hu p26 p34 p10
   let p36:=nn (fun hu=>k7 p34 p15 hu)
   let p37:=fun hu=>k359 p36 hu
   let p38:=nn (fun hu=>k36 hu p35 p37)
   let p39:=fun hu=>k193 hu p38
   let p40:=fun hu=>k385 hu
   let p41:=fun hu=>k99 hu p33
   let p42:=nn (fun hu=>k42 p41 hu p9)
   let p43:=fun hu=>k182 p42 hu
   let p44:=nn (fun hu=>k72 p40 p43 hu)
   let p45:=fun hu=>k317 hu p44
   let p46:=nn (fun hu=>k13 p39 hu p45)
   let p47:=fun hu=>k129 p46 hu
   let p48:=fun hu=>k324 p38 hu
   let p49:=fun hu=>k361 hu a2
   let p50:=fun hu=>k114 hu p38
   let p51:=nn (fun hu=>k467 hu p48 p49 p50)
   let p52:=fun hu=>k353 hu p51
   let p53:=fun hu=>k244 p36 hu
   let p54:=fun hu=>k497 hu p52 p53
   let p55:=nn (fun hu=>k76 hu p47 p54)
   let p56:=fun hu=>k308 hu p55
   let p57:=fun hu=>k391 hu
   let p58:=nn (fun hu=>k45 p56 p57 hu)
   let p59:=fun hu=>k103 p58 hu
   let p60:=nn (fun hu=>k73 p20 hu p59)
   let p61:=fun hu=>k121 hu p60
   let p62:=fun hu=>k330 p17 hu
   let p63:=nn (fun hu=>k35 hu p61 p62)
   let p64:=nn (fun hu=>k420 p55 p45 p59 p61 hu)
   k345 p63 p64
  have k499:c 7 = 2 → c 45 ≠ 2 → c 51 = 0 → c 47 ≠ 2 → c 46 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k308 hu a2
   let p2:=fun hu=>k391 hu
   let p3:=nn (fun hu=>k45 p1 p2 hu)
   let p4:=fun hu=>k103 p3 hu
   let p5:=fun hu=>k386 hu
   let p6:=fun hu=>k249 hu a0
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k150 p7 hu
   let p9:=nn (fun hu=>k73 p8 hu p4)
   let p10:=fun hu=>k121 hu p9
   let p11:=fun hu=>k330 a0 hu
   let p12:=nn (fun hu=>k35 hu p10 p11)
   let p13:=fun hu=>k345 p12 hu
   let p14:=nn (fun hu=>k420 a2 hu p4 p10 p13)
   let p15:=fun hu=>k317 p14 hu
   let p16:=nn (fun hu=>k72 p0 hu p15)
   let p17:=fun hu=>k182 hu p16
   let p18:=fun hu=>k389 hu
   let p19:=fun hu=>k367 a0 hu
   let p20:=fun hu=>k471 hu p19 a5
   let p21:=nn (fun hu=>k68 p20 hu a4)
   let p22:=fun hu=>k213 hu p21
   let p23:=nn (fun hu=>k32 hu p22 p19)
   let p24:=fun hu=>k318 p23 hu
   let p25:=nn (fun hu=>k70 p24 hu a3)
   let p26:=fun hu=>k148 p25 hu
   let p27:=nn (fun hu=>k77 p18 p26 hu)
   let p28:=fun hu=>k356 hu p27
   let p29:=nn (fun hu=>k42 hu p17 p28)
   let p30:=fun hu=>k96 hu p23
   let p31:=fun hu=>k232 hu p27
   let p32:=nn (fun hu=>k9 p30 hu p31)
   let p33:=fun hu=>k363 p32 hu
   let p34:=nn (fun hu=>k65 hu p33 a1)
   k99 p29 p34
  have k500:c 45 ≠ 1 → c 27 ≠ 1 → c 21 ≠ 1 → c 45 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k65 hu a0 a3)
   let p1:=fun hu=>k99 hu p0
   let p2:=nn (fun hu=>k42 p1 a1 hu)
   let p3:=nn (fun hu=>k431 p2 a0 hu)
   let p4:=fun hu=>k98 p3 hu
   let p5:=nn (fun hu=>k32 hu a2 p4)
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k356 p2 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k148 hu p8
   let p10:=nn (fun hu=>k70 hu p9 a4)
   k318 p5 p10
  have k501:c 56 = 2 → c 17 ≠ 1 → c 29 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k27 hu a1 p0)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k315 hu a0
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k126 p4 hu
   k82 p2 p5 a3
  have k502:c 4 = 2 → c 21 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=nn (fun hu=>k32 hu a1 p0)
   let p2:=fun hu=>k318 p1 hu
   let p3:=fun hu=>k389 hu
   let p4:=fun hu=>k232 a0 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k148 hu p5
   k70 p2 p6 a2
  have k503:c 52 = 1 → c 7 = 1 → c 45 ≠ 2 → c 3 ≠ 1 → c 35 ≠ 0 → c 47 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k355 hu a0
   let p2:=fun hu=>k366 a1 hu
   let p3:=nn (fun hu=>k500 hu p1 p2 a2 a5)
   let p4:=fun hu=>k246 hu p3
   let p5:=fun hu=>k231 hu a0
   let p6:=fun hu=>k502 hu p2 a5
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k110 a1 hu
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   let p11:=fun hu=>k186 hu p10
   let p12:=nn (fun hu=>k27 hu p4 p11)
   let p13:=fun hu=>k477 hu a6
   let p14:=nn (fun hu=>k501 p10 p4 hu p13)
   let p15:=fun hu=>k47 p14 hu
   let p16:=nn (fun hu=>k494 p12 a1 hu p15 a3 a6)
   let p17:=fun hu=>k183 p16 hu
   let p18:=nn (fun hu=>k72 p0 hu p17)
   let p19:=fun hu=>k210 hu p18
   let p20:=fun hu=>k390 hu
   let p21:=fun hu=>k278 p14 hu
   let p22:=fun hu=>k124 hu a6
   let p23:=nn (fun hu=>k56 p21 hu p22)
   let p24:=fun hu=>k116 p23 hu
   let p25:=nn (fun hu=>k79 p20 p24 hu)
   let p26:=fun hu=>k295 hu p25
   k53 a4 p19 p26
  have k504:c 4 = 0 → c 27 ≠ 2 → c 4 ≠ 2 → c 7 = 1 → c 45 ≠ 2 → c 3 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k110 a3 hu
   let p2:=nn (fun hu=>k81 p0 p1 hu)
   let p3:=fun hu=>k362 a0 hu
   let p4:=nn (fun hu=>k65 p3 hu a4)
   let p5:=fun hu=>k246 hu p4
   let p6:=fun hu=>k477 hu a6
   let p7:=nn (fun hu=>k501 p2 p5 hu p6)
   let p8:=nn (fun hu=>k496 a3 a1 a2 hu p5 a5 a6)
   k47 p7 p8
  have k505:c 38 ≠ 0 → c 24 ≠ 1 → c 3 ≠ 0 → c 27 ≠ 2 → c 23 ≠ 1 → c 55 ≠ 2 → c 51 = 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k495 a6 hu a0 a4)
   let p1:=fun hu=>k195 p0 hu
   let p2:=nn (fun hu=>k36 hu a1 p1)
   let p3:=fun hu=>k233 p2 hu
   let p4:=fun hu=>k385 hu
   let p5:=fun hu=>k317 p0 hu
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k182 hu p6
   k42 p3 p7 a3
  have k506:c 17 = 1 → c 45 ≠ 1 → c 27 ≠ 2 → c 4 ≠ 2 → c 23 ≠ 1 → c 55 ≠ 2 → c 51 = 0 → c 11 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=fun hu=>k477 hu a8
   let p2:=nn (fun hu=>k82 hu p0 p1)
   let p3:=fun hu=>k125 hu p2
   let p4:=fun hu=>k282 hu a0
   let p5:=nn (fun hu=>k19 hu p4 a7)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k430 hu a1 p6 a3
   let p8:=fun hu=>k361 hu a8
   let p9:=nn (fun hu=>k505 hu p7 p6 a2 a4 a5 a6 p8)
   let p10:=fun hu=>k305 hu p9
   let p11:=fun hu=>k124 hu a8
   let p12:=nn (fun hu=>k56 p10 hu p11)
   let p13:=fun hu=>k279 hu p12
   let p14:=fun hu=>k345 hu p9
   let p15:=nn (fun hu=>k35 p14 a4 hu)
   let p16:=fun hu=>k172 p15 hu
   k46 p3 p13 p16
  have k507:c 38 = 0 → c 17 ≠ 1 → c 27 ≠ 2 → c 4 ≠ 2 → c 7 = 1 → c 11 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k124 hu a6
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=nn (fun hu=>k496 a4 a2 a3 p3 a1 hu a6)
   let p5:=fun hu=>k258 p4 hu
   let p6:=nn (fun hu=>k19 hu p5 a5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k345 hu a0
   let p9:=fun hu=>k329 a4 hu
   let p10:=nn (fun hu=>k35 p8 p9 hu)
   let p11:=fun hu=>k172 p10 hu
   let p12:=nn (fun hu=>k46 hu p3 p11)
   let p13:=fun hu=>k313 p12 hu
   let p14:=fun hu=>k110 a4 hu
   let p15:=nn (fun hu=>k81 p13 p14 hu)
   let p16:=fun hu=>k186 hu p15
   k27 p7 a1 p16
  have k508:c 45 ≠ 1 → c 27 ≠ 2 → c 7 = 1 → c 55 ≠ 2 → c 51 = 0 → c 16 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k308 hu a4
   let p2:=fun hu=>k391 hu
   let p3:=nn (fun hu=>k45 p1 p2 hu)
   let p4:=fun hu=>k103 p3 hu
   let p5:=fun hu=>k329 a2 hu
   let p6:=fun hu=>k366 a2 hu
   let p7:=fun hu=>k227 a5 hu
   let p8:=fun hu=>k502 hu p6 p7
   let p9:=fun hu=>k207 hu a5
   let p10:=fun hu=>k506 hu a0 a1 p8 p5 a3 a4 p9 a6
   let p11:=fun hu=>k507 hu p10 a1 p8 a2 p9 a6
   let p12:=nn (fun hu=>k420 a4 hu p4 p5 p11)
   let p13:=fun hu=>k317 p12 hu
   let p14:=nn (fun hu=>k72 p0 hu p13)
   let p15:=fun hu=>k182 hu p14
   let p16:=fun hu=>k110 a2 hu
   let p17:=fun hu=>k124 hu a6
   let p18:=fun hu=>k478 hu p5 p11 p17
   let p19:=fun hu=>k298 a5 hu
   let p20:=fun hu=>k501 hu p10 p18 p19
   let p21:=nn (fun hu=>k81 hu p16 p20)
   let p22:=fun hu=>k184 hu p21
   let p23:=nn (fun hu=>k27 p22 p10 hu)
   let p24:=fun hu=>k247 p23 hu
   k500 a0 p15 p6 p24 p7
  have k509:c 27 ≠ 2 → c 7 = 1 → c 55 ≠ 2 → c 51 = 0 → c 16 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k366 a1 hu
   let p1:=fun hu=>k227 a4 hu
   let p2:=fun hu=>k502 hu p0 p1
   let p3:=nn (fun hu=>k508 hu a0 a1 a2 a3 a4 a5)
   let p4:=fun hu=>k67 p3 hu
   let p5:=fun hu=>k379 hu p3
   let p6:=fun hu=>k504 hu a0 p2 a1 p4 p5 a5
   let p7:=fun hu=>k363 hu p3
   k9 p6 p7 p2
  have k510:c 7 = 1 → c 55 ≠ 2 → c 51 = 0 → c 16 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k509 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k356 p1 hu
   let p3:=nn (fun hu=>k77 p0 hu p2)
   let p4:=fun hu=>k101 p1 hu
   let p5:=fun hu=>k366 a0 hu
   let p6:=fun hu=>k227 a3 hu
   let p7:=fun hu=>k502 hu p5 p6
   let p8:=nn (fun hu=>k431 p1 hu p7)
   let p9:=fun hu=>k379 hu p8
   let p10:=fun hu=>k284 hu a2
   k503 p3 a0 p4 p9 p10 p6 a4
  have k511:c 51 = 0 → c 51 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a0
   let p1:=fun hu=>k472 hu a1 p0
   let p2:=nn (fun hu=>k498 hu a2 a3)
   let p3:=fun hu=>k510 hu p1 a0 p2 a3
   let p4:=nn (fun hu=>k15 a2 p3 hu)
   let p5:=fun hu=>k227 p2 hu
   let p6:=fun hu=>k224 p2 hu
   let p7:=nn (fun hu=>k499 p4 hu a0 p5 p6 a2)
   let p8:=fun hu=>k67 hu p7
   let p9:=fun hu=>k101 hu p7
   let p10:=fun hu=>k364 hu p7
   let p11:=fun hu=>k386 hu
   let p12:=fun hu=>k249 hu p4
   let p13:=nn (fun hu=>k5 hu p11 p12)
   let p14:=fun hu=>k150 p13 hu
   let p15:=fun hu=>k308 hu a0
   let p16:=fun hu=>k391 hu
   let p17:=nn (fun hu=>k45 p15 p16 hu)
   let p18:=fun hu=>k103 p17 hu
   let p19:=nn (fun hu=>k73 p14 hu p18)
   let p20:=fun hu=>k121 hu p19
   let p21:=fun hu=>k207 hu p2
   let p22:=fun hu=>k506 hu p8 p9 p10 p20 p1 a0 p21 a3
   let p23:=fun hu=>k247 hu p7
   let p24:=nn (fun hu=>k27 hu p22 p23)
   let p25:=fun hu=>k184 p24 hu
   let p26:=fun hu=>k367 p4 hu
   let p27:=fun hu=>k471 hu p26 a2
   let p28:=nn (fun hu=>k68 p27 hu p6)
   let p29:=fun hu=>k213 hu p28
   let p30:=nn (fun hu=>k32 hu p29 p26)
   let p31:=fun hu=>k96 hu p30
   let p32:=nn (fun hu=>k9 p31 hu p10)
   let p33:=fun hu=>k276 p32 hu
   let p34:=fun hu=>k111 p4 hu
   k81 p25 p33 p34
  have k512:c 24 = 0 → c 27 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k233 a0 hu
   let p2:=nn (fun hu=>k42 p1 hu a1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k193 hu a0
   let p5:=nn (fun hu=>k13 p4 a2 hu)
   let p6:=fun hu=>k317 p5 hu
   k72 p0 p3 p6
  have k513:c 24 = 2 → c 50 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k419 a1 a0 hu a2)
   let p1:=fun hu=>k377 p0 hu
   let p2:=fun hu=>k325 a0 hu
   let p3:=fun hu=>k341 p0 hu
   k428 p1 p2 a2 p3 a1
  have k514:c 24 = 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k227 a4 hu
   let p1:=fun hu=>k502 hu a3 p0
   let p2:=nn (fun hu=>k430 a0 a2 hu p1)
   let p3:=fun hu=>k257 p2 hu
   let p4:=fun hu=>k234 a0 hu
   let p5:=nn (fun hu=>k500 a2 p4 a3 hu p0)
   let p6:=fun hu=>k247 hu p5
   let p7:=nn (fun hu=>k27 a1 hu p6)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k207 hu a4
   k19 p3 p8 p9
  have k515:c 3 = 0 → c 17 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=nn (fun hu=>k19 p0 hu a3)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k378 a0 hu
   let p4:=nn (fun hu=>k65 p3 a2 hu)
   let p5:=fun hu=>k247 hu p4
   k27 a1 p2 p5
  have k516:c 7 = 2 → c 51 = 1 → c 16 = 2 → c 7 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 a0 hu
   let p1:=fun hu=>k471 hu p0 a3
   let p2:=fun hu=>k224 a2 hu
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=nn (fun hu=>k32 hu p4 p0)
   let p6:=fun hu=>k96 hu p5
   let p7:=fun hu=>k227 a2 hu
   let p8:=fun hu=>k502 hu p4 p7
   let p9:=nn (fun hu=>k9 p6 hu p8)
   let p10:=fun hu=>k276 p9 hu
   let p11:=fun hu=>k111 a0 hu
   let p12:=nn (fun hu=>k81 hu p10 p11)
   let p13:=fun hu=>k184 hu p12
   let p14:=fun hu=>k363 p9 hu
   let p15:=fun hu=>k207 hu a2
   let p16:=fun hu=>k515 hu p13 p14 p15
   let p17:=fun hu=>k431 hu p14 p8
   let p18:=fun hu=>k129 hu a1
   let p19:=fun hu=>k512 hu p17 p18
   let p20:=fun hu=>k514 hu p13 p14 p4 a2
   let p21:=nn (fun hu=>k36 p19 p20 hu)
   let p22:=fun hu=>k359 hu p21
   let p23:=nn (fun hu=>k7 p16 hu p22)
   let p24:=fun hu=>k258 p23 hu
   let p25:=nn (fun hu=>k19 hu p24 p15)
   let p26:=fun hu=>k253 p25 hu
   let p27:=fun hu=>k392 hu
   let p28:=nn (fun hu=>k49 p26 p27 hu)
   let p29:=fun hu=>k191 hu a1
   let p30:=nn (fun hu=>k513 p21 hu a4)
   let p31:=fun hu=>k354 hu p30
   let p32:=nn (fun hu=>k59 hu p29 p31)
   let p33:=fun hu=>k299 p32 hu
   let p34:=fun hu=>k243 p23 hu
   let p35:=nn (fun hu=>k80 p33 p34 hu)
   k198 p28 p35
  have k517:c 17 ≠ 0 → c 24 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 1 → c 40 ≠ 1 → c 16 = 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k207 hu a5
   let p1:=fun hu=>k515 hu a0 a2 p0
   let p2:=fun hu=>k514 hu a0 a2 a3 a5
   let p3:=nn (fun hu=>k36 a1 p2 hu)
   let p4:=fun hu=>k359 hu p3
   let p5:=nn (fun hu=>k7 p1 hu p4)
   let p6:=fun hu=>k258 p5 hu
   let p7:=nn (fun hu=>k19 hu p6 p0)
   let p8:=fun hu=>k253 p7 hu
   let p9:=fun hu=>k392 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=nn (fun hu=>k513 p3 hu a6)
   let p12:=fun hu=>k354 hu p11
   let p13:=nn (fun hu=>k59 hu a4 p12)
   let p14:=fun hu=>k299 p13 hu
   let p15:=fun hu=>k243 p5 hu
   let p16:=nn (fun hu=>k80 p14 p15 hu)
   k198 p10 p16
  have k518:c 45 ≠ 1 → c 7 = 1 → c 40 ≠ 1 → c 6 ≠ 1 → c 16 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k366 a1 hu
   let p1:=fun hu=>k227 a4 hu
   let p2:=fun hu=>k502 hu p0 p1
   let p3:=fun hu=>k431 hu a0 p2
   let p4:=fun hu=>k512 hu p3 a3
   let p5:=fun hu=>k361 hu a5
   let p6:=nn (fun hu=>k517 hu p4 a0 p0 a2 a4 p5)
   let p7:=fun hu=>k152 p6 hu
   let p8:=fun hu=>k298 a4 hu
   let p9:=nn (fun hu=>k82 p7 hu p8)
   let p10:=fun hu=>k126 hu p9
   let p11:=fun hu=>k281 hu p6
   let p12:=fun hu=>k207 hu a4
   let p13:=nn (fun hu=>k19 p11 hu p12)
   let p14:=fun hu=>k258 hu p13
   k494 p6 a1 p3 p10 p14 a5
  have k519:c 51 = 1 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k498 hu a1 a2)
   let p1:=fun hu=>k361 hu a2
   let p2:=fun hu=>k516 hu a0 p0 a1 p1
   let p3:=nn (fun hu=>k15 a1 hu p2)
   let p4:=fun hu=>k191 hu a0
   let p5:=fun hu=>k129 hu a0
   let p6:=nn (fun hu=>k518 hu p3 p4 p5 p0 a2)
   let p7:=fun hu=>k363 hu p6
   let p8:=fun hu=>k366 p3 hu
   let p9:=fun hu=>k227 p0 hu
   let p10:=fun hu=>k502 hu p8 p9
   let p11:=nn (fun hu=>k9 hu p7 p10)
   let p12:=fun hu=>k275 p11 hu
   let p13:=fun hu=>k110 p3 hu
   let p14:=nn (fun hu=>k81 p12 p13 hu)
   let p15:=fun hu=>k246 hu p6
   let p16:=fun hu=>k477 hu a2
   let p17:=nn (fun hu=>k501 p14 p15 hu p16)
   let p18:=fun hu=>k329 p3 hu
   let p19:=fun hu=>k124 hu a2
   let p20:=nn (fun hu=>k478 p17 p18 hu p19)
   let p21:=fun hu=>k266 p20 hu
   let p22:=fun hu=>k337 hu a0
   let p23:=nn (fun hu=>k64 p21 p22 hu)
   let p24:=fun hu=>k390 hu
   let p25:=fun hu=>k278 p17 hu
   let p26:=nn (fun hu=>k56 p25 hu p19)
   let p27:=fun hu=>k116 p26 hu
   let p28:=nn (fun hu=>k79 p24 p27 hu)
   k204 p23 p28
  have k520:c 21 ≠ 1 → c 56 ≠ 0 → c 45 = 1 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k498 hu a3 a4)
   let p3:=fun hu=>k227 p2 hu
   let p4:=fun hu=>k502 hu a0 p3
   let p5:=nn (fun hu=>k9 hu p1 p4)
   let p6:=fun hu=>k96 p5 hu
   let p7:=nn (fun hu=>k32 p6 a0 hu)
   let p8:=fun hu=>k367 hu p7
   let p9:=nn (fun hu=>k15 a3 hu p8)
   let p10:=fun hu=>k67 a2 hu
   let p11:=fun hu=>k379 hu a2
   let p12:=nn (fun hu=>k504 p5 hu p4 p9 p10 p11 a4)
   let p13:=fun hu=>k356 p12 hu
   let p14:=nn (fun hu=>k77 p0 hu p13)
   let p15:=nn (fun hu=>k503 p14 p9 p10 p11 hu p3 a4)
   let p16:=fun hu=>k284 p15 hu
   let p17:=fun hu=>k519 hu a3 a4
   let p18:=fun hu=>k110 p9 hu
   let p19:=nn (fun hu=>k81 a1 p18 hu)
   let p20:=fun hu=>k246 hu a2
   let p21:=fun hu=>k477 hu a4
   let p22:=nn (fun hu=>k501 p19 p20 hu p21)
   let p23:=fun hu=>k170 hu p22
   let p24:=fun hu=>k329 p9 hu
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   let p26:=fun hu=>k122 p25 hu
   let p27:=fun hu=>k124 hu a4
   let p28:=nn (fun hu=>k478 p22 p24 hu p27)
   let p29:=fun hu=>k326 hu p28
   let p30:=fun hu=>k486 hu p26 p29
   k76 p16 p17 p30
  have k521:c 21 = 1 → c 46 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k33 a0 hu
   let p1:=fun hu=>k471 hu p0 a2
   let p2:=fun hu=>k213 a0 hu
   k68 p1 p2 a1
  have k522:c 45 = 1 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu a0
   let p1:=nn (fun hu=>k498 hu a1 a2)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k521 hu p2 a1
   let p4:=fun hu=>k227 p1 hu
   let p5:=fun hu=>k502 hu p3 p4
   let p6:=nn (fun hu=>k9 hu p0 p5)
   let p7:=nn (fun hu=>k520 p3 hu a0 a1 a2)
   k275 p6 p7
  have k523:c 3 = 2 → c 51 = 2 → c 24 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=nn (fun hu=>k497 a1 hu p0)
   let p2:=fun hu=>k353 p1 hu
   let p3:=fun hu=>k359 a0 hu
   let p4:=nn (fun hu=>k36 hu a2 p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k114 hu p4
   k467 p2 p5 a3 p6
  have k524:c 51 = 2 → c 3 ≠ 0 → c 24 ≠ 1 → c 11 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k523 hu a0 a2 a4
   let p1:=nn (fun hu=>k7 a1 hu p0)
   let p2:=fun hu=>k258 p1 hu
   let p3:=nn (fun hu=>k19 hu p2 a3)
   let p4:=fun hu=>k253 p3 hu
   let p5:=fun hu=>k392 hu
   let p6:=fun hu=>k387 hu
   let p7:=fun hu=>k85 hu a0
   let p8:=nn (fun hu=>k31 hu p6 p7)
   let p9:=fun hu=>k351 p8 hu
   let p10:=fun hu=>k243 p1 hu
   let p11:=nn (fun hu=>k80 p9 p10 hu)
   let p12:=fun hu=>k198 hu p11
   k49 p4 p5 p12
  have k525:c 51 ≠ 2 → c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k511 hu a0 a1 a2
   let p1:=fun hu=>k519 hu a1 a2
   k76 p0 p1 a0
  have k526:c 3 ≠ 0 → c 51 = 2 → c 45 ≠ 1 → c 4 ≠ 2 → c 11 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k430 hu a2 a0 a3
   k524 a1 a0 p0 a4 a5
  have k527:c 7 ≠ 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k498 hu a0 a1)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k521 hu p1 a0
   let p3:=nn (fun hu=>k525 hu a0 a1)
   let p4:=fun hu=>k522 hu a0 a1
   let p5:=fun hu=>k227 p0 hu
   let p6:=fun hu=>k502 hu p2 p5
   let p7:=fun hu=>k207 hu p0
   let p8:=fun hu=>k361 hu a1
   let p9:=nn (fun hu=>k526 hu p3 p4 p6 p7 p8)
   let p10:=nn (fun hu=>k515 p9 hu p4 p7)
   let p11:=fun hu=>k431 hu p4 p6
   let p12:=fun hu=>k152 p10 hu
   let p13:=fun hu=>k477 hu a1
   let p14:=nn (fun hu=>k82 p12 hu p13)
   let p15:=fun hu=>k126 hu p14
   let p16:=fun hu=>k8 p9 hu
   let p17:=fun hu=>k494 p10 hu p11 p15 p16 a1
   let p18:=nn (fun hu=>k15 a0 p17 hu)
   let p19:=fun hu=>k367 p18 hu
   let p20:=nn (fun hu=>k32 hu p2 p19)
   let p21:=fun hu=>k96 hu p20
   let p22:=fun hu=>k184 p10 hu
   let p23:=fun hu=>k111 p18 hu
   let p24:=nn (fun hu=>k81 p22 hu p23)
   let p25:=fun hu=>k276 hu p24
   k9 p21 p25 p6
  have k528:c 11 = 2 → c 16 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k254 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k104 p2 hu
   let p4:=fun hu=>k207 a0 hu
   let p5:=nn (fun hu=>k26 a1 hu p4)
   let p6:=fun hu=>k223 p5 hu
   k68 p3 p6 a2
  have k529:c 51 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k309 hu a0
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=nn (fun hu=>k527 hu a1)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k386 hu
   let p7:=nn (fun hu=>k5 p5 p6 hu)
   let p8:=fun hu=>k151 p7 hu
   let p9:=nn (fun hu=>k73 p3 hu p8)
   let p10:=fun hu=>k121 hu p9
   let p11:=nn (fun hu=>k486 a0 p8 hu)
   let p12:=fun hu=>k326 p11 hu
   let p13:=fun hu=>k124 hu a1
   let p14:=fun hu=>k478 hu p10 p12 p13
   let p15:=fun hu=>k328 p4 hu
   let p16:=nn (fun hu=>k35 p15 p10 hu)
   let p17:=fun hu=>k172 p16 hu
   let p18:=nn (fun hu=>k46 p14 hu p17)
   let p19:=fun hu=>k126 p18 hu
   let p20:=fun hu=>k477 hu a1
   let p21:=nn (fun hu=>k82 hu p19 p20)
   let p22:=fun hu=>k152 hu p21
   let p23:=fun hu=>k109 p4 hu
   let p24:=fun hu=>k314 p18 hu
   let p25:=nn (fun hu=>k81 p23 p24 hu)
   let p26:=nn (fun hu=>k501 p25 hu p14 p20)
   let p27:=fun hu=>k246 p26 hu
   let p28:=fun hu=>k296 hu p21
   let p29:=fun hu=>k141 p7 hu
   let p30:=fun hu=>k528 hu p28 p29
   let p31:=fun hu=>k515 hu p22 p27 p30
   let p32:=fun hu=>k277 hu p25
   let p33:=fun hu=>k361 hu a1
   k526 p31 a0 p27 p32 p30 p33
  have k530:c 51 ≠ 1 → c 35 ≠ 2 → c 3 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k529 hu a3
   let p1:=nn (fun hu=>k76 hu a0 p0)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k472 hu p0 p2
   let p4:=fun hu=>k8 a2 hu
   let p5:=fun hu=>k361 hu a3
   let p6:=fun hu=>k488 hu p3 p2 p4 p5
   k489 a2 p6 p3 a0 a1 p2
  have k531:c 29 = 0 → c 3 = 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k278 a0 hu
   let p2:=fun hu=>k124 hu a2
   let p3:=nn (fun hu=>k56 p1 hu p2)
   let p4:=fun hu=>k116 p3 hu
   let p5:=nn (fun hu=>k79 p0 p4 hu)
   let p6:=fun hu=>k295 hu p5
   let p7:=nn (fun hu=>k530 hu p6 a1 a2)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k337 hu p7
   let p10:=fun hu=>k204 hu p5
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k266 hu p11
   let p13:=fun hu=>k306 p3 hu
   let p14:=nn (fun hu=>k57 p12 p13 hu)
   let p15:=fun hu=>k327 hu p14
   let p16:=nn (fun hu=>k30 hu p8 p15)
   let p17:=nn (fun hu=>k478 a0 hu p12 p2)
   let p18:=fun hu=>k121 p17 hu
   let p19:=nn (fun hu=>k527 hu a2)
   let p20:=fun hu=>k248 hu p19
   let p21:=fun hu=>k386 hu
   let p22:=nn (fun hu=>k5 p20 p21 hu)
   let p23:=fun hu=>k151 p22 hu
   let p24:=nn (fun hu=>k73 hu p18 p23)
   k160 p16 p24
  have k532:c 51 = 1 → c 19 ≠ 0 → c 38 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k177 hu a0
   let p2:=nn (fun hu=>k30 a1 p1 hu)
   let p3:=fun hu=>k327 p2 hu
   let p4:=nn (fun hu=>k57 hu a2 p3)
   let p5:=fun hu=>k305 hu p4
   let p6:=nn (fun hu=>k56 p5 hu a3)
   let p7:=fun hu=>k116 p6 hu
   let p8:=fun hu=>k266 p4 hu
   let p9:=fun hu=>k337 hu a0
   let p10:=nn (fun hu=>k64 p8 p9 hu)
   let p11:=fun hu=>k204 p10 hu
   k79 p0 p7 p11
  have k533:c 23 = 1 → c 3 = 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k529 hu a2
   let p2:=fun hu=>k121 a0 hu
   let p3:=nn (fun hu=>k527 hu a2)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k151 p6 hu
   let p8:=nn (fun hu=>k73 hu p2 p7)
   let p9:=fun hu=>k160 hu p8
   let p10:=fun hu=>k346 a0 hu
   let p11:=fun hu=>k124 hu a2
   let p12:=fun hu=>k532 hu p9 p10 p11
   let p13:=nn (fun hu=>k76 hu p12 p1)
   let p14:=fun hu=>k190 hu p13
   let p15:=fun hu=>k472 hu p1 p14
   let p16:=fun hu=>k8 a1 hu
   let p17:=fun hu=>k361 hu a2
   let p18:=fun hu=>k488 hu p15 p14 p16 p17
   let p19:=nn (fun hu=>k489 a1 p18 p15 p12 hu p14)
   let p20:=fun hu=>k295 p19 hu
   let p21:=nn (fun hu=>k79 p0 hu p20)
   let p22:=fun hu=>k116 hu p21
   let p23:=nn (fun hu=>k56 hu p22 p11)
   let p24:=fun hu=>k305 p23 hu
   let p25:=fun hu=>k336 hu p13
   let p26:=fun hu=>k203 hu p21
   let p27:=nn (fun hu=>k64 p25 p26 hu)
   let p28:=fun hu=>k268 hu p27
   k57 p24 p10 p28
  have k534:c 3 = 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=fun hu=>k531 hu a0 a1
   let p2:=nn (fun hu=>k527 hu a1)
   let p3:=fun hu=>k328 p2 hu
   let p4:=fun hu=>k533 hu a0 a1
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k172 p5 hu
   let p7:=nn (fun hu=>k46 p1 hu p6)
   let p8:=fun hu=>k126 p7 hu
   let p9:=fun hu=>k477 hu a1
   let p10:=nn (fun hu=>k82 hu p8 p9)
   let p11:=fun hu=>k296 hu p10
   let p12:=fun hu=>k248 hu p2
   let p13:=fun hu=>k386 hu
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k141 p14 hu
   let p16:=fun hu=>k528 hu p11 p15
   let p17:=nn (fun hu=>k19 p0 hu p16)
   let p18:=fun hu=>k109 p2 hu
   let p19:=fun hu=>k314 p7 hu
   let p20:=nn (fun hu=>k81 p18 p19 hu)
   let p21:=nn (fun hu=>k501 p20 hu p1 p9)
   k282 p17 p21
  have k535:c 17 = 1 → c 4 ≠ 2 → c 23 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k534 hu a3
   let p2:=fun hu=>k430 hu p0 p1 a1
   let p3:=nn (fun hu=>k527 hu a3)
   let p4:=fun hu=>k328 p3 hu
   let p5:=nn (fun hu=>k35 p4 a2 hu)
   let p6:=fun hu=>k122 p5 hu
   let p7:=fun hu=>k282 hu a0
   let p8:=fun hu=>k153 a0 hu
   let p9:=fun hu=>k477 hu a3
   let p10:=nn (fun hu=>k82 hu p8 p9)
   let p11:=fun hu=>k296 hu p10
   let p12:=fun hu=>k248 hu p3
   let p13:=fun hu=>k386 hu
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k141 p14 hu
   let p16:=fun hu=>k528 hu p11 p15
   let p17:=nn (fun hu=>k19 hu p7 p16)
   let p18:=fun hu=>k253 p17 hu
   let p19:=fun hu=>k392 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k198 p20 hu
   let p22:=fun hu=>k125 hu p10
   let p23:=fun hu=>k172 p5 hu
   let p24:=nn (fun hu=>k46 p22 hu p23)
   let p25:=fun hu=>k279 p24 hu
   let p26:=fun hu=>k124 hu a3
   let p27:=nn (fun hu=>k56 hu p25 p26)
   let p28:=fun hu=>k305 p27 hu
   let p29:=fun hu=>k361 hu a3
   let p30:=fun hu=>k429 hu p1 p6 p21 a2 p28 p29
   let p31:=nn (fun hu=>k36 hu p2 p30)
   let p32:=fun hu=>k431 hu p0 a1
   let p33:=fun hu=>k505 p28 p2 p1 p32 a2 p21 hu p29
   let p34:=fun hu=>k529 hu a3
   let p35:=nn (fun hu=>k76 p33 hu p34)
   let p36:=fun hu=>k129 hu p35
   k512 p31 p32 p36
  have k536:c 3 ≠ 1 → c 24 ≠ 1 → c 27 ≠ 2 → c 40 ≠ 0 → c 45 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k534 hu a5
   let p1:=nn (fun hu=>k7 p0 a0 hu)
   let p2:=fun hu=>k359 p1 hu
   let p3:=nn (fun hu=>k36 hu a1 p2)
   let p4:=fun hu=>k233 p3 hu
   let p5:=fun hu=>k380 p1 hu
   let p6:=nn (fun hu=>k65 a4 hu p5)
   let p7:=fun hu=>k100 hu p6
   k42 p4 p7 a2
  have k537:c 56 = 2 → c 23 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu a0
   let p1:=fun hu=>k535 hu p0 a1 a2
   let p2:=fun hu=>k477 hu a2
   let p3:=nn (fun hu=>k501 a0 p1 hu p2)
   let p4:=fun hu=>k124 hu a2
   let p5:=nn (fun hu=>k478 p3 a1 hu p4)
   let p6:=fun hu=>k326 hu p5
   let p7:=fun hu=>k58 p5 hu
   let p8:=fun hu=>k532 hu p6 p7 p4
   let p9:=fun hu=>k529 hu a2
   let p10:=nn (fun hu=>k76 hu p8 p9)
   let p11:=fun hu=>k128 hu p10
   let p12:=fun hu=>k385 hu
   let p13:=fun hu=>k284 hu p10
   let p14:=fun hu=>k390 hu
   let p15:=fun hu=>k278 p3 hu
   let p16:=nn (fun hu=>k56 p15 hu p4)
   let p17:=fun hu=>k116 p16 hu
   let p18:=nn (fun hu=>k79 p14 p17 hu)
   let p19:=fun hu=>k295 hu p18
   let p20:=nn (fun hu=>k53 p13 hu p19)
   let p21:=fun hu=>k210 p20 hu
   let p22:=nn (fun hu=>k72 p12 p21 hu)
   let p23:=fun hu=>k317 hu p22
   let p24:=nn (fun hu=>k13 p11 hu p23)
   let p25:=fun hu=>k194 p24 hu
   let p26:=fun hu=>k183 hu p22
   let p27:=fun hu=>k190 hu p10
   let p28:=fun hu=>k186 hu a0
   let p29:=nn (fun hu=>k27 hu p1 p28)
   let p30:=fun hu=>k245 p29 hu
   let p31:=nn (fun hu=>k536 hu p25 p26 p27 p30 a2)
   let p32:=fun hu=>k243 p31 hu
   let p33:=fun hu=>k472 hu p9 p27
   let p34:=nn (fun hu=>k80 hu p32 p33)
   let p35:=fun hu=>k197 hu p34
   let p36:=fun hu=>k392 hu
   let p37:=fun hu=>k281 hu p29
   let p38:=fun hu=>k258 p31 hu
   let p39:=nn (fun hu=>k19 p37 p38 hu)
   let p40:=fun hu=>k254 p39 hu
   k49 p35 p36 p40
  have k538:c 45 = 0 → c 27 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k99 hu a0
   let p2:=nn (fun hu=>k42 p1 hu a1)
   let p3:=fun hu=>k355 p2 hu
   let p4:=fun hu=>k362 hu a0
   let p5:=nn (fun hu=>k9 p4 a2 hu)
   let p6:=fun hu=>k232 p5 hu
   k77 p0 p3 p6
  have k539:c 23 ≠ 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k527 hu a1)
   let p1:=fun hu=>k109 p0 hu
   let p2:=fun hu=>k537 hu a0 a1
   let p3:=nn (fun hu=>k81 p1 hu p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k385 hu
   let p6:=fun hu=>k314 hu p3
   let p7:=fun hu=>k328 p0 hu
   let p8:=nn (fun hu=>k35 p7 a0 hu)
   let p9:=fun hu=>k172 p8 hu
   let p10:=nn (fun hu=>k46 hu p6 p9)
   let p11:=fun hu=>k124 hu a1
   let p12:=nn (fun hu=>k478 p10 a0 hu p11)
   let p13:=fun hu=>k326 hu p12
   let p14:=fun hu=>k58 p12 hu
   let p15:=fun hu=>k532 hu p13 p14 p11
   let p16:=fun hu=>k529 hu a1
   let p17:=nn (fun hu=>k76 hu p15 p16)
   let p18:=fun hu=>k284 hu p17
   let p19:=fun hu=>k390 hu
   let p20:=fun hu=>k278 p10 hu
   let p21:=nn (fun hu=>k56 p20 hu p11)
   let p22:=fun hu=>k116 p21 hu
   let p23:=nn (fun hu=>k79 p19 p22 hu)
   let p24:=fun hu=>k295 hu p23
   let p25:=nn (fun hu=>k53 p18 hu p24)
   let p26:=fun hu=>k210 p25 hu
   let p27:=nn (fun hu=>k72 p5 p26 hu)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k276 hu p3
   let p30:=fun hu=>k538 hu p28 p29
   let p31:=fun hu=>k128 hu p17
   let p32:=fun hu=>k317 hu p27
   let p33:=nn (fun hu=>k13 p31 hu p32)
   let p34:=fun hu=>k194 p33 hu
   let p35:=fun hu=>k190 hu p17
   let p36:=nn (fun hu=>k536 hu p34 p28 p35 p30 a1)
   let p37:=fun hu=>k379 p36 hu
   let p38:=nn (fun hu=>k65 p30 p37 hu)
   let p39:=fun hu=>k247 hu p38
   let p40:=nn (fun hu=>k27 hu p4 p39)
   let p41:=fun hu=>k281 hu p40
   let p42:=fun hu=>k258 p36 hu
   let p43:=fun hu=>k243 p36 hu
   let p44:=fun hu=>k472 hu p16 p35
   let p45:=nn (fun hu=>k80 hu p43 p44)
   let p46:=fun hu=>k197 hu p45
   let p47:=fun hu=>k392 hu
   let p48:=nn (fun hu=>k49 p46 p47 hu)
   let p49:=fun hu=>k254 hu p48
   k19 p41 p42 p49
  have k540:c 17 = 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=fun hu=>k477 hu a1
   let p2:=nn (fun hu=>k82 hu p0 p1)
   let p3:=fun hu=>k125 hu p2
   let p4:=nn (fun hu=>k539 hu a1)
   let p5:=fun hu=>k171 p4 hu
   let p6:=nn (fun hu=>k46 p3 p5 hu)
   let p7:=nn (fun hu=>k527 hu a1)
   let p8:=fun hu=>k109 p7 hu
   let p9:=fun hu=>k185 a0 hu
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   k315 p6 p10
  have k541:c 3 = 1 → c 11 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k80 hu p0 a2)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k392 hu
   let p4:=fun hu=>k258 a0 hu
   let p5:=nn (fun hu=>k19 a1 p4 hu)
   let p6:=fun hu=>k254 p5 hu
   k49 p2 p3 p6
  have k542:c 54 = 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k203 hu a0
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k124 hu a1
   let p3:=nn (fun hu=>k56 hu p1 p2)
   let p4:=fun hu=>k305 p3 hu
   let p5:=nn (fun hu=>k539 hu a1)
   let p6:=fun hu=>k346 p5 hu
   let p7:=nn (fun hu=>k57 p4 p6 hu)
   let p8:=fun hu=>k268 p7 hu
   let p9:=nn (fun hu=>k64 hu p0 p8)
   let p10:=fun hu=>k336 p9 hu
   let p11:=fun hu=>k121 p5 hu
   let p12:=nn (fun hu=>k527 hu a1)
   let p13:=fun hu=>k248 hu p12
   let p14:=fun hu=>k386 hu
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k151 p15 hu
   let p17:=nn (fun hu=>k73 hu p11 p16)
   let p18:=fun hu=>k160 hu p17
   let p19:=fun hu=>k532 hu p18 p6 p2
   let p20:=fun hu=>k529 hu a1
   k76 p10 p19 p20
  have k543:c 45 ≠ 0 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k539 hu a2)
   let p1:=fun hu=>k121 p0 hu
   let p2:=nn (fun hu=>k527 hu a2)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k386 hu
   let p5:=nn (fun hu=>k5 p3 p4 hu)
   let p6:=fun hu=>k151 p5 hu
   let p7:=nn (fun hu=>k73 hu p1 p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k346 p0 hu
   let p10:=fun hu=>k124 hu a2
   let p11:=fun hu=>k532 hu p8 p9 p10
   let p12:=fun hu=>k529 hu a2
   let p13:=nn (fun hu=>k76 hu p11 p12)
   let p14:=fun hu=>k128 hu p13
   let p15:=fun hu=>k385 hu
   let p16:=fun hu=>k284 hu p13
   let p17:=fun hu=>k390 hu
   let p18:=fun hu=>k542 hu a2
   let p19:=nn (fun hu=>k79 p17 p18 hu)
   let p20:=fun hu=>k295 hu p19
   let p21:=nn (fun hu=>k53 p16 hu p20)
   let p22:=fun hu=>k210 p21 hu
   let p23:=nn (fun hu=>k72 p15 p22 hu)
   let p24:=fun hu=>k317 hu p23
   let p25:=nn (fun hu=>k13 p14 hu p24)
   let p26:=fun hu=>k194 p25 hu
   let p27:=fun hu=>k190 hu p13
   let p28:=nn (fun hu=>k536 hu p26 a1 p27 a0 a2)
   let p29:=fun hu=>k472 hu p12 p27
   let p30:=nn (fun hu=>k541 p28 hu p29)
   let p31:=fun hu=>k281 p30 hu
   let p32:=fun hu=>k540 hu a2
   let p33:=nn (fun hu=>k27 p31 p32 hu)
   let p34:=fun hu=>k379 p28 hu
   let p35:=nn (fun hu=>k65 a0 p34 hu)
   k247 p33 p35
  have k544:c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k527 hu a1)
   let p1:=fun hu=>k109 p0 hu
   let p2:=nn (fun hu=>k543 hu a0 a1)
   let p3:=nn (fun hu=>k538 p2 a0 hu)
   let p4:=fun hu=>k276 p3 hu
   let p5:=fun hu=>k245 hu p2
   let p6:=fun hu=>k540 hu a1
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k186 p7 hu
   k81 p1 p4 p8
  have k545:c 58 = 2 → False :=fun a0=>
   let p0:=fun hu=>k385 hu
   let p1:=nn (fun hu=>k544 hu a0)
   let p2:=fun hu=>k183 p1 hu
   let p3:=nn (fun hu=>k72 p0 hu p2)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k390 hu
   let p6:=fun hu=>k542 hu a0
   let p7:=nn (fun hu=>k79 p5 p6 hu)
   let p8:=fun hu=>k295 hu p7
   let p9:=nn (fun hu=>k53 hu p4 p8)
   let p10:=fun hu=>k284 p9 hu
   let p11:=nn (fun hu=>k539 hu a0)
   let p12:=fun hu=>k121 p11 hu
   let p13:=nn (fun hu=>k527 hu a0)
   let p14:=fun hu=>k248 hu p13
   let p15:=fun hu=>k386 hu
   let p16:=nn (fun hu=>k5 p14 p15 hu)
   let p17:=fun hu=>k151 p16 hu
   let p18:=nn (fun hu=>k73 hu p12 p17)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k346 p11 hu
   let p21:=fun hu=>k124 hu a0
   let p22:=fun hu=>k532 hu p19 p20 p21
   let p23:=fun hu=>k529 hu a0
   k76 p10 p22 p23
  have k546:c 58 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k545 hu
   k83 p0 a0 p1
  have k547:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k123 a0 hu
   k546 p0
  have k548:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k360 a0 hu
   k546 p0
  have k549:c 16 = 2 → c 7 ≠ 0 → c 45 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k44 hu a3
   let p1:=fun hu=>k101 a3 hu
   let p2:=fun hu=>k227 a0 hu
   let p3:=nn (fun hu=>k500 a2 p0 hu p1 p2)
   let p4:=fun hu=>k224 a0 hu
   k521 p3 p4 a1
  have k550:c 7 ≠ 0 → c 17 = 2 → c 45 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k431 a3 a2 hu)
   let p1:=fun hu=>k10 hu p0
   let p2:=fun hu=>k549 hu a0 a2 a3
   let p3:=nn (fun hu=>k492 a1 p1 hu p2 a0)
   let p4:=fun hu=>k389 hu
   let p5:=fun hu=>k356 a3 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k148 hu p6
   let p8:=fun hu=>k154 a1 hu
   let p9:=fun hu=>k483 hu p7 p8
   let p10:=nn (fun hu=>k26 p9 hu p2)
   k206 p3 p10
  have k551:c 37 ≠ 2 → c 51 ≠ 2 → c 49 ≠ 2 → c 29 ≠ 1 → c 23 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k547 hu
   let p2:=nn (fun hu=>k56 hu p1 a0)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k46 p3 a3 hu)
   let p5:=fun hu=>k172 hu p4
   let p6:=nn (fun hu=>k35 a4 hu p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k73 hu p7 a2)
   let p9:=fun hu=>k160 hu p8
   let p10:=fun hu=>k346 p6 hu
   let p11:=fun hu=>k532 hu p9 p10 a0
   let p12:=nn (fun hu=>k76 hu p11 a1)
   let p13:=fun hu=>k336 hu p12
   let p14:=fun hu=>k305 p2 hu
   let p15:=nn (fun hu=>k57 p14 p10 hu)
   let p16:=fun hu=>k268 p15 hu
   let p17:=nn (fun hu=>k64 p13 hu p16)
   let p18:=fun hu=>k203 p17 hu
   let p19:=fun hu=>k284 hu p12
   let p20:=nn (fun hu=>k53 p19 a5 hu)
   let p21:=fun hu=>k295 p20 hu
   k79 p0 p18 p21
  have k552:c 37 = 2 → c 29 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k46 hu a1 p0)
   let p2:=fun hu=>k125 p1 hu
   let p3:=fun hu=>k388 hu
   let p4:=fun hu=>k256 hu a0
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k118 p5 hu
   k82 p2 p6 a2
  have k553:c 17 = 2 → c 45 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k550 hu a0 a1 a2)
   let p2:=fun hu=>k109 p1 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k81 p2 hu p3)
   let p5:=fun hu=>k314 hu p4
   let p6:=fun hu=>k154 a0 hu
   let p7:=fun hu=>k552 hu p5 p6
   let p8:=fun hu=>k248 hu p1
   let p9:=fun hu=>k386 hu
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k151 p10 hu
   let p12:=fun hu=>k328 p1 hu
   let p13:=fun hu=>k385 hu
   let p14:=fun hu=>k183 a2 hu
   let p15:=nn (fun hu=>k72 p13 hu p14)
   let p16:=fun hu=>k210 hu p15
   let p17:=nn (fun hu=>k551 p7 hu p11 p5 p12 p16)
   let p18:=fun hu=>k309 hu p17
   let p19:=nn (fun hu=>k45 hu p0 p18)
   let p20:=fun hu=>k102 p19 hu
   let p21:=fun hu=>k547 hu
   let p22:=nn (fun hu=>k56 hu p21 p7)
   let p23:=fun hu=>k278 hu p22
   let p24:=nn (fun hu=>k46 p23 p5 hu)
   let p25:=fun hu=>k172 hu p24
   let p26:=nn (fun hu=>k35 p12 hu p25)
   let p27:=fun hu=>k121 p26 hu
   k73 p20 p27 p11
  have k554:c 0 ≠ 2 → c 50 = 1 → c 0 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k334 hu a1
   let p1:=fun hu=>k322 hu a1
   let p2:=nn (fun hu=>k2 a2 hu a0)
   let p3:=fun hu=>k289 p2 hu
   let p4:=nn (fun hu=>k6 a4 p3 hu)
   let p5:=fun hu=>k350 p4 hu
   let p6:=nn (fun hu=>k52 hu p1 p5)
   let p7:=fun hu=>k173 hu p6
   let p8:=nn (fun hu=>k11 p7 hu a5)
   let p9:=fun hu=>k138 p8 hu
   let p10:=fun hu=>k263 p6 hu
   let p11:=fun hu=>k340 p2 hu
   let p12:=nn (fun hu=>k61 p10 p11 hu)
   let p13:=fun hu=>k189 hu p12
   let p14:=nn (fun hu=>k51 hu p9 p13)
   let p15:=fun hu=>k272 p14 hu
   let p16:=nn (fun hu=>k63 p15 hu a6)
   let p17:=fun hu=>k90 hu p16
   let p18:=nn (fun hu=>k40 a3 p17 hu)
   let p19:=fun hu=>k383 p18 hu
   let p20:=nn (fun hu=>k55 hu p0 p19)
   let p21:=fun hu=>k112 hu p20
   let p22:=fun hu=>k271 p18 hu
   let p23:=nn (fun hu=>k466 a0 p9 hu a2 p7 p22 a4)
   let p24:=fun hu=>k167 p23 hu
   let p25:=fun hu=>k344 hu p18
   let p26:=nn (fun hu=>k25 p24 hu p25)
   let p27:=fun hu=>k303 p26 hu
   let p28:=fun hu=>k92 p23 hu
   let p29:=fun hu=>k376 p2 hu
   let p30:=nn (fun hu=>k41 p28 p29 hu)
   let p31:=fun hu=>k241 hu p30
   k34 p21 p27 p31
  have k555:c 25 = 2 → c 32 ≠ 1 → c 26 ≠ 2 → c 8 ≠ 2 → c 36 ≠ 1 → c 18 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k50 hu a1 p0)
   let p2:=fun hu=>k134 hu p1
   let p3:=nn (fun hu=>k17 p2 hu a3)
   let p4:=fun hu=>k251 p3 hu
   let p5:=nn (fun hu=>k78 hu p4 a6)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k29 p6 a5 hu)
   let p8:=fun hu=>k383 a0 hu
   let p9:=nn (fun hu=>k55 hu a4 p8)
   let p10:=fun hu=>k112 hu p9
   let p11:=fun hu=>k457 hu p4 p6 a2
   let p12:=nn (fun hu=>k34 p10 p11 hu)
   k202 p7 p12
  have k556:c 50 = 1 → c 0 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k554 hu a0 a1 a2 a3 a6 a7)
   let p1:=fun hu=>k290 p0 hu
   let p2:=nn (fun hu=>k6 a3 hu p1)
   let p3:=fun hu=>k237 p2 hu
   let p4:=fun hu=>k377 p0 hu
   let p5:=fun hu=>k133 p0 hu
   let p6:=fun hu=>k334 hu a0
   let p7:=fun hu=>k107 hu a0
   let p8:=fun hu=>k555 hu p3 p4 p5 p6 p7 a5
   let p9:=nn (fun hu=>k40 a2 hu p8)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k18 hu p10 a4)
   let p12:=fun hu=>k368 hu p11
   let p13:=nn (fun hu=>k17 p12 hu p5)
   let p14:=fun hu=>k251 p13 hu
   let p15:=nn (fun hu=>k78 hu p14 a5)
   let p16:=fun hu=>k179 hu p15
   let p17:=fun hu=>k457 hu p14 p16 p4
   let p18:=nn (fun hu=>k29 p16 p7 hu)
   let p19:=fun hu=>k202 p18 hu
   let p20:=nn (fun hu=>k34 hu p17 p19)
   let p21:=fun hu=>k112 p20 hu
   let p22:=nn (fun hu=>k427 p9 hu p21 p17 p4)
   let p23:=fun hu=>k155 p22 hu
   let p24:=fun hu=>k24 p22 hu
   let p25:=fun hu=>k90 p9 hu
   let p26:=nn (fun hu=>k63 hu p25 a7)
   let p27:=fun hu=>k272 hu p26
   let p28:=fun hu=>k408 hu p24 p27 p25 p8
   let p29:=fun hu=>k341 p0 hu
   k61 p23 p28 p29
  have k557:c 0 = 2 → c 50 = 2 → c 25 ≠ 0 → c 2 ≠ 0 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k6 a3 hu p0)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k323 hu a1
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=nn (fun hu=>k11 p5 hu a6)
   let p7:=fun hu=>k286 p6 hu
   let p8:=fun hu=>k108 hu a1
   let p9:=nn (fun hu=>k29 hu p7 p8)
   let p10:=fun hu=>k179 p9 hu
   let p11:=nn (fun hu=>k78 p10 hu a5)
   let p12:=fun hu=>k251 hu p11
   let p13:=fun hu=>k133 a0 hu
   let p14:=nn (fun hu=>k17 hu p12 p13)
   let p15:=fun hu=>k368 p14 hu
   let p16:=nn (fun hu=>k18 p15 hu a4)
   let p17:=fun hu=>k143 p16 hu
   let p18:=fun hu=>k134 p14 hu
   let p19:=fun hu=>k237 p1 hu
   let p20:=nn (fun hu=>k50 p18 p19 hu)
   let p21:=fun hu=>k147 hu p20
   k40 a2 p17 p21
  have k558:c 5 = 1 → c 33 ≠ 0 → c 42 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a3)
   let p2:=fun hu=>k263 p1 hu
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k51 a1 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k61 p2 a2 p5
  have k559:c 25 = 1 → c 0 = 1 → c 34 ≠ 2 → c 18 ≠ 2 → c 50 ≠ 0 → c 9 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a7)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k340 a1 hu
   let p4:=fun hu=>k558 hu p2 p3 a2
   let p5:=nn (fun hu=>k11 hu p4 a6)
   let p6:=fun hu=>k285 p5 hu
   let p7:=nn (fun hu=>k29 p6 hu a3)
   let p8:=fun hu=>k382 a0 hu
   let p9:=nn (fun hu=>k445 p7 hu p8 a4)
   let p10:=fun hu=>k143 hu a0
   let p11:=nn (fun hu=>k18 hu p10 a5)
   let p12:=fun hu=>k368 hu p11
   let p13:=fun hu=>k180 p7 hu
   let p14:=nn (fun hu=>k459 a1 p12 p13 hu)
   k241 p9 p14
  have k560:c 5 = 0 → c 15 ≠ 2 → c 30 ≠ 2 → c 0 = 1 → c 0 ≠ 2 → c 18 ≠ 2 → c 50 ≠ 0 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k285 a0 hu
   let p2:=nn (fun hu=>k29 p1 hu a5)
   let p3:=fun hu=>k180 p2 hu
   let p4:=nn (fun hu=>k78 hu p3 a8)
   let p5:=fun hu=>k250 hu p4
   let p6:=nn (fun hu=>k459 a3 p5 p3 hu)
   let p7:=fun hu=>k241 hu p6
   let p8:=fun hu=>k453 hu p0 p1 a4 p7 a1 a6 a7
   let p9:=fun hu=>k94 hu p6
   let p10:=nn (fun hu=>k23 hu p8 p9)
   let p11:=fun hu=>k340 a3 hu
   let p12:=fun hu=>k137 a0 hu
   let p13:=fun hu=>k455 hu p8 p12 a2
   let p14:=nn (fun hu=>k61 hu p11 p13)
   k155 p10 p14
  have k561:c 0 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k556 hu a0 a2 a3 a4 a5 a6 a7
   let p1:=nn (fun hu=>k74 a1 p0 hu)
   let p2:=fun hu=>k557 hu p1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k2 a0 hu p2)
   let p4:=fun hu=>k323 hu p1
   let p5:=fun hu=>k108 hu p1
   let p6:=fun hu=>k559 hu p3 p4 p5 a1 a4 a6 a7
   let p7:=nn (fun hu=>k40 a2 p6 hu)
   let p8:=fun hu=>k344 hu p7
   let p9:=fun hu=>k271 p7 hu
   let p10:=fun hu=>k560 hu p8 p9 p3 p2 p5 a1 a3 a5
   let p11:=nn (fun hu=>k11 p10 hu a6)
   let p12:=fun hu=>k286 p11 hu
   let p13:=nn (fun hu=>k29 hu p12 p5)
   let p14:=fun hu=>k200 p13 hu
   let p15:=fun hu=>k138 p11 hu
   let p16:=nn (fun hu=>k466 p2 p15 hu a0 p10 p9 a3)
   let p17:=fun hu=>k167 p16 hu
   let p18:=nn (fun hu=>k25 p17 hu p8)
   let p19:=fun hu=>k303 p18 hu
   let p20:=fun hu=>k92 p16 hu
   let p21:=fun hu=>k376 p3 hu
   let p22:=nn (fun hu=>k41 p20 p21 hu)
   let p23:=fun hu=>k241 hu p22
   k34 p14 p19 p23
  have k562:c 25 = 2 → c 15 ≠ 1 → c 14 ≠ 2 → c 33 ≠ 1 → c 5 ≠ 0 → c 0 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=fun hu=>k450 hu a3 a4 a5 p0 a6
   let p2:=nn (fun hu=>k23 hu p1 a2)
   let p3:=fun hu=>k344 hu a0
   let p4:=nn (fun hu=>k25 hu a1 p3)
   k167 p2 p4
  have k563:c 5 ≠ 0 → c 50 = 2 → c 26 ≠ 0 → c 0 ≠ 2 → c 25 ≠ 0 → c 2 ≠ 0 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k11 a0 hu a7)
   let p1:=fun hu=>k286 p0 hu
   let p2:=fun hu=>k108 hu a1
   let p3:=nn (fun hu=>k29 hu p1 p2)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k179 p3 hu
   let p6:=nn (fun hu=>k78 p5 hu a6)
   let p7:=fun hu=>k311 hu p6
   let p8:=nn (fun hu=>k41 a2 p7 hu)
   let p9:=fun hu=>k241 hu p8
   let p10:=nn (fun hu=>k34 p4 hu p9)
   let p11:=fun hu=>k303 hu p10
   let p12:=fun hu=>k94 hu p8
   let p13:=fun hu=>k138 p0 hu
   let p14:=fun hu=>k562 hu p11 p12 p13 a0 a3 a5
   let p15:=nn (fun hu=>k40 a4 hu p14)
   let p16:=fun hu=>k90 p15 hu
   let p17:=nn (fun hu=>k63 hu p16 a8)
   let p18:=fun hu=>k272 hu p17
   let p19:=fun hu=>k408 hu p12 p18 p16 p14
   let p20:=fun hu=>k323 hu a1
   k558 p0 p18 p19 p20
  have k564:c 25 = 1 → c 14 ≠ 2 → c 18 = 1 → c 26 ≠ 0 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k343 hu a0
   let p1:=fun hu=>k382 a0 hu
   let p2:=nn (fun hu=>k445 a2 hu p1 a4)
   let p3:=fun hu=>k304 hu p2
   let p4:=nn (fun hu=>k25 hu p0 p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k241 p2 hu
   let p7:=nn (fun hu=>k41 a3 hu p6)
   let p8:=fun hu=>k93 hu p7
   k23 p5 p8 a1
  have k565:c 50 = 2 → c 26 ≠ 0 → c 42 ≠ 0 → c 0 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k563 hu a0 a1 a3 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k173 p0 hu
   let p2:=fun hu=>k323 hu a0
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k264 p3 hu
   let p5:=nn (fun hu=>k61 a2 p4 hu)
   let p6:=fun hu=>k137 p0 hu
   let p7:=fun hu=>k157 hu p5
   let p8:=fun hu=>k285 p0 hu
   let p9:=fun hu=>k108 hu a0
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k564 hu p7 p10 a1 a4
   let p12:=nn (fun hu=>k40 a5 p11 hu)
   let p13:=fun hu=>k271 p12 hu
   let p14:=nn (fun hu=>k455 p5 hu p6 p13)
   let p15:=fun hu=>k344 hu p12
   let p16:=nn (fun hu=>k453 p14 p1 p8 a3 hu p15 a4 a6)
   let p17:=fun hu=>k93 p14 hu
   let p18:=nn (fun hu=>k41 a1 p17 hu)
   k241 p16 p18
  have k566:c 14 = 1 → c 30 ≠ 2 → c 34 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k61 a3 p3 hu)
   let p5:=fun hu=>k265 hu p4
   let p6:=fun hu=>k558 hu p2 p3 p5
   let p7:=nn (fun hu=>k11 hu p6 a4)
   let p8:=nn (fun hu=>k52 hu a2 p5)
   k173 p7 p8
  have k567:c 22 = 2 → c 18 ≠ 1 → c 26 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k29 hu a1 p0)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k241 a0 hu
   let p4:=nn (fun hu=>k41 a2 hu p3)
   let p5:=fun hu=>k311 p4 hu
   k78 p2 p5 a3
  have k568:c 26 ≠ 2 → c 22 ≠ 2 → c 36 ≠ 1 → c 18 ≠ 1 → c 26 ≠ 0 → c 0 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k41 a4 hu a0)
   let p1:=fun hu=>k240 hu p0
   let p2:=nn (fun hu=>k34 hu p1 a1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=nn (fun hu=>k55 p3 a2 hu)
   let p5:=fun hu=>k383 hu p4
   let p6:=nn (fun hu=>k40 a7 hu p5)
   let p7:=nn (fun hu=>k427 p6 hu p3 p1 a0)
   let p8:=fun hu=>k24 p7 hu
   let p9:=fun hu=>k90 p6 hu
   let p10:=fun hu=>k446 hu a3 a5 p8 p9 p5 a6 a8
   let p11:=nn (fun hu=>k11 p10 hu a9)
   let p12:=nn (fun hu=>k63 hu p9 a10)
   let p13:=fun hu=>k272 hu p12
   let p14:=fun hu=>k408 hu p8 p13 p9 p5
   let p15:=fun hu=>k376 hu p0
   let p16:=nn (fun hu=>k2 hu p15 a5)
   let p17:=fun hu=>k339 p16 hu
   let p18:=nn (fun hu=>k61 p17 p14 hu)
   let p19:=fun hu=>k265 hu p18
   k558 p11 p13 p14 p19
  have k569:c 25 ≠ 2 → c 14 ≠ 2 → c 18 ≠ 1 → c 42 ≠ 0 → c 0 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 5 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k40 a6 hu a0)
   let p1:=fun hu=>k90 p0 hu
   let p2:=nn (fun hu=>k63 hu p1 a9)
   let p3:=fun hu=>k272 hu p2
   let p4:=fun hu=>k446 hu a2 a4 a1 p1 a0 a5 a7
   let p5:=nn (fun hu=>k11 p4 hu a8)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k51 p3 p6 hu)
   let p8:=fun hu=>k408 hu a1 p3 p1 a0
   let p9:=nn (fun hu=>k61 a3 p8 hu)
   k189 p7 p9
  have k570:c 26 ≠ 0 → c 43 ≠ 2 → c 42 ≠ 0 → c 0 ≠ 2 → c 50 ≠ 0 → c 25 ≠ 0 → c 2 ≠ 0 → c 53 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k565 hu a0 a2 a3 a4 a5 a6 a7 a8 a1
   let p1:=nn (fun hu=>k74 a4 hu p0)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k567 hu p2 a0 a7
   let p4:=fun hu=>k334 hu p1
   let p5:=nn (fun hu=>k568 hu p3 p4 p2 a0 a3 a4 a5 a6 a8 a1)
   let p6:=fun hu=>k94 hu p5
   let p7:=nn (fun hu=>k569 hu p6 p2 a2 a3 a4 a5 a6 a8 a1)
   let p8:=fun hu=>k271 p7 hu
   let p9:=fun hu=>k322 hu p1
   let p10:=fun hu=>k566 hu p8 p9 a2 a8
   let p11:=nn (fun hu=>k23 hu p10 p6)
   let p12:=fun hu=>k167 p11 hu
   let p13:=fun hu=>k344 hu p7
   let p14:=nn (fun hu=>k25 p12 hu p13)
   let p15:=fun hu=>k383 p7 hu
   let p16:=nn (fun hu=>k55 hu p4 p15)
   let p17:=fun hu=>k112 hu p16
   let p18:=nn (fun hu=>k34 p17 hu p3)
   k303 p14 p18
  have k571:c 50 ≠ 0 → c 43 ≠ 2 → c 25 ≠ 0 → c 2 ≠ 0 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k561 hu a0 a2 a3 a4 a5 a6 a1)
   let p1:=fun hu=>k375 p0 hu
   let p2:=fun hu=>k339 p0 hu
   let p3:=fun hu=>k3 p0 hu
   k570 p1 a1 p2 p3 a0 a2 a3 a5 a6
  have k572:c 45 = 0 → c 27 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k66 a0 hu
   let p1:=nn (fun hu=>k431 a1 p0 hu)
   let p2:=fun hu=>k378 hu a0
   let p3:=fun hu=>k43 hu a1
   let p4:=fun hu=>k392 hu
   let p5:=fun hu=>k98 p1 hu
   let p6:=fun hu=>k553 hu p0 a1
   let p7:=nn (fun hu=>k27 a2 hu p6)
   let p8:=fun hu=>k185 p7 hu
   let p9:=fun hu=>k277 p1 hu
   let p10:=nn (fun hu=>k81 hu p8 p9)
   let p11:=fun hu=>k109 hu p10
   let p12:=fun hu=>k471 hu p5 p11
   let p13:=fun hu=>k282 hu p7
   let p14:=fun hu=>k549 hu p11 p0 a1
   let p15:=fun hu=>k473 hu p12 p13 p14
   let p16:=nn (fun hu=>k49 hu p4 p15)
   let p17:=fun hu=>k253 hu p16
   let p18:=nn (fun hu=>k19 p17 p13 hu)
   let p19:=fun hu=>k259 hu p18
   let p20:=nn (fun hu=>k7 p2 hu p19)
   let p21:=fun hu=>k358 p20 hu
   let p22:=fun hu=>k235 hu a1
   let p23:=nn (fun hu=>k36 hu p21 p22)
   let p24:=fun hu=>k193 hu p23
   let p25:=nn (fun hu=>k474 p1 hu p2 p3 p24 p13 p11 p14)
   let p26:=nn (fun hu=>k484 p1 p19 p0 p13 p14 p11 hu)
   let p27:=fun hu=>k88 p26 hu
   let p28:=fun hu=>k324 p23 hu
   let p29:=fun hu=>k114 hu p23
   let p30:=fun hu=>k373 hu p26
   let p31:=fun hu=>k293 p26 hu
   let p32:=fun hu=>k221 hu p26
   let p33:=nn (fun hu=>k571 hu p27 p28 p29 p30 p31 p32)
   k353 p25 p33
  have k573:c 2 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k467 a1 a2 hu a0)
   let p1:=fun hu=>k88 p0 hu
   let p2:=fun hu=>k373 hu p0
   let p3:=fun hu=>k293 p0 hu
   k571 a1 p1 a2 a0 p2 p3 a3
  have k574:c 16 = 2 → c 4 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=nn (fun hu=>k502 a1 hu p0)
   let p2:=fun hu=>k224 a0 hu
   k521 p1 p2 a2
  have k575:c 56 = 0 → c 16 ≠ 0 → c 17 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k9 p0 a3 hu)
   let p2:=fun hu=>k109 hu a0
   let p3:=fun hu=>k574 hu p1 p2
   let p4:=nn (fun hu=>k26 a1 hu p3)
   let p5:=fun hu=>k206 hu p4
   k492 a2 a3 p5 p3 p2
  have k576:c 16 = 2 → c 21 ≠ 2 → c 7 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k521 hu p0 a2
   let p2:=nn (fun hu=>k32 hu p1 a1)
   let p3:=fun hu=>k227 a0 hu
   let p4:=nn (fun hu=>k70 hu a3 p3)
   k318 p2 p4
  have k577:c 7 ≠ 0 → c 17 = 2 → c 4 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 a1 hu
   let p1:=fun hu=>k483 hu a3 p0
   let p2:=fun hu=>k575 hu p1 a1 a2
   let p3:=fun hu=>k186 a1 hu
   let p4:=nn (fun hu=>k81 p2 hu p3)
   let p5:=fun hu=>k110 hu p4
   let p6:=nn (fun hu=>k15 a0 p5 hu)
   let p7:=fun hu=>k367 p6 hu
   let p8:=fun hu=>k576 hu p7 a0 a3
   let p9:=nn (fun hu=>k26 p1 hu p8)
   let p10:=fun hu=>k206 hu p9
   k492 a1 a2 p10 p8 a0
  have k578:c 27 = 2 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k356 a0 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k148 hu p3
   let p5:=fun hu=>k572 hu a0 a1
   let p6:=fun hu=>k101 a0 hu
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=nn (fun hu=>k27 a1 p8 hu)
   let p10:=fun hu=>k154 p9 hu
   let p11:=fun hu=>k483 hu p4 p10
   let p12:=fun hu=>k231 hu p3
   let p13:=fun hu=>k575 hu p11 p9 p12
   let p14:=fun hu=>k186 p9 hu
   let p15:=nn (fun hu=>k81 p13 hu p14)
   let p16:=fun hu=>k314 hu p15
   let p17:=fun hu=>k552 hu p16 p10
   let p18:=nn (fun hu=>k577 hu p9 p12 p4)
   let p19:=fun hu=>k248 hu p18
   let p20:=fun hu=>k386 hu
   let p21:=nn (fun hu=>k5 p19 p20 hu)
   let p22:=fun hu=>k151 p21 hu
   let p23:=fun hu=>k328 p18 hu
   let p24:=fun hu=>k385 hu
   let p25:=fun hu=>k183 a0 hu
   let p26:=nn (fun hu=>k72 p24 hu p25)
   let p27:=fun hu=>k210 hu p26
   let p28:=nn (fun hu=>k551 p17 hu p22 p16 p23 p27)
   let p29:=fun hu=>k309 hu p28
   let p30:=nn (fun hu=>k45 hu p0 p29)
   let p31:=fun hu=>k102 p30 hu
   let p32:=fun hu=>k547 hu
   let p33:=nn (fun hu=>k56 hu p32 p17)
   let p34:=fun hu=>k278 hu p33
   let p35:=nn (fun hu=>k46 p34 p16 hu)
   let p36:=fun hu=>k172 hu p35
   let p37:=nn (fun hu=>k35 p23 hu p36)
   let p38:=fun hu=>k121 p37 hu
   k73 p31 p38 p22
  have k579:c 50 ≠ 0 → c 8 ≠ 0 → c 33 ≠ 0 → c 25 ≠ 0 → c 50 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → c 25 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k40 a3 hu a7)
   let p1:=nn (fun hu=>k573 hu a0 a3 a6)
   let p2:=fun hu=>k288 hu p1
   let p3:=nn (fun hu=>k2 p2 a8 hu)
   let p4:=fun hu=>k133 p3 hu
   let p5:=nn (fun hu=>k17 a1 hu p4)
   let p6:=fun hu=>k251 p5 hu
   let p7:=nn (fun hu=>k78 hu p6 a5)
   let p8:=fun hu=>k179 hu p7
   let p9:=fun hu=>k377 p3 hu
   let p10:=fun hu=>k457 hu p6 p8 p9
   let p11:=nn (fun hu=>k74 a0 hu a4)
   let p12:=fun hu=>k107 hu p11
   let p13:=fun hu=>k310 hu p7
   let p14:=fun hu=>k567 hu p12 p13 a5
   let p15:=nn (fun hu=>k34 hu p10 p14)
   let p16:=fun hu=>k112 p15 hu
   let p17:=nn (fun hu=>k427 p0 hu p16 p10 p9)
   let p18:=fun hu=>k155 p17 hu
   let p19:=fun hu=>k24 p17 hu
   let p20:=fun hu=>k90 p0 hu
   let p21:=fun hu=>k408 hu p19 a2 p20 a7
   let p22:=fun hu=>k348 p1 hu
   let p23:=fun hu=>k322 hu p11
   let p24:=nn (fun hu=>k52 p22 p23 hu)
   let p25:=fun hu=>k265 p24 hu
   k61 p18 p21 p25
  have k580:c 2 = 0 → c 36 ≠ 0 → c 18 ≠ 0 → c 8 ≠ 0 → c 33 ≠ 0 → c 25 = 1 → c 25 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k2 p0 a7 hu)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k17 a3 hu p2)
   let p4:=fun hu=>k251 p3 hu
   let p5:=fun hu=>k377 p1 hu
   let p6:=fun hu=>k457 hu p4 a2 p5
   let p7:=nn (fun hu=>k427 a5 hu a1 p6 p5)
   let p8:=fun hu=>k155 p7 hu
   let p9:=fun hu=>k24 p7 hu
   let p10:=fun hu=>k90 a5 hu
   let p11:=fun hu=>k408 hu p9 a4 p10 a6
   let p12:=fun hu=>k341 p1 hu
   k61 p8 p11 p12
  have k581:c 14 = 0 → c 42 ≠ 2 → c 33 ≠ 0 → c 43 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=fun hu=>k24 a0 hu
   let p2:=fun hu=>k408 hu p1 a2 a3 a4
   k61 p0 p2 a1
  have k582:c 26 ≠ 2 → c 14 ≠ 0 → c 36 ≠ 0 → c 18 ≠ 0 → c 8 ≠ 0 → c 25 = 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k427 a5 a1 a2 hu a0)
   let p1:=fun hu=>k240 p0 hu
   let p2:=nn (fun hu=>k41 hu p1 a0)
   let p3:=fun hu=>k375 hu p2
   let p4:=nn (fun hu=>k457 p0 hu a3 a0)
   let p5:=fun hu=>k251 hu p4
   let p6:=nn (fun hu=>k17 a4 p5 hu)
   let p7:=fun hu=>k133 hu p6
   k2 p3 a6 p7
  have k583:c 25 ≠ 0 → c 50 ≠ 2 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k40 a0 hu a6)
   let p1:=fun hu=>k143 hu p0
   let p2:=nn (fun hu=>k18 hu p1 a2)
   let p3:=fun hu=>k368 hu p2
   let p4:=fun hu=>k90 p0 hu
   let p5:=nn (fun hu=>k63 hu p4 a5)
   let p6:=fun hu=>k272 hu p5
   let p7:=nn (fun hu=>k579 hu p3 p6 a0 a1 a3 a4 a6 a8)
   let p8:=fun hu=>k321 hu p7
   let p9:=fun hu=>k333 hu p7
   let p10:=fun hu=>k106 hu p7
   let p11:=fun hu=>k580 hu p9 p10 p3 p6 p0 a6 a8
   let p12:=nn (fun hu=>k6 p11 hu a7)
   let p13:=fun hu=>k349 p12 hu
   let p14:=nn (fun hu=>k52 p8 p13 hu)
   let p15:=fun hu=>k265 p14 hu
   let p16:=fun hu=>k581 hu p15 p6 p4 a6
   let p17:=nn (fun hu=>k582 hu p16 p9 p10 p3 p0 a8)
   let p18:=fun hu=>k377 hu p17
   let p19:=nn (fun hu=>k2 hu a8 p18)
   let p20:=fun hu=>k94 hu p17
   let p21:=fun hu=>k408 hu p20 p6 p4 a6
   let p22:=nn (fun hu=>k61 hu p21 p15)
   k339 p19 p22
  have k584:c 0 ≠ 2 → c 8 ≠ 1 → c 9 ≠ 0 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k2 hu a5 a0)
   let p1:=fun hu=>k288 p0 hu
   let p2:=fun hu=>k415 hu a1 a2 a3 a0
   k6 p1 p2 a4
  have k585:c 50 ≠ 2 → c 0 ≠ 1 → c 9 ≠ 2 → c 53 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k583 hu a0 a2 a3 a4 a5 a6 a7 a1)
   let p1:=fun hu=>k142 hu p0
   let p2:=nn (fun hu=>k18 p1 hu a2)
   let p3:=fun hu=>k369 hu p2
   let p4:=nn (fun hu=>k584 hu p3 p1 a6 a7 a1)
   let p5:=fun hu=>k133 p4 hu
   let p6:=nn (fun hu=>k17 hu p3 p5)
   let p7:=fun hu=>k250 p6 hu
   let p8:=nn (fun hu=>k78 p7 hu a3)
   let p9:=fun hu=>k311 hu p8
   let p10:=fun hu=>k377 p4 hu
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k92 hu p11
   let p13:=fun hu=>k89 p0 hu
   let p14:=nn (fun hu=>k63 p13 hu a5)
   let p15:=fun hu=>k273 hu p14
   let p16:=fun hu=>k180 hu p8
   let p17:=fun hu=>k413 hu p11 p13 p16 a0 a6
   let p18:=nn (fun hu=>k51 hu p15 p17)
   let p19:=fun hu=>k187 p18 hu
   let p20:=fun hu=>k341 p4 hu
   let p21:=nn (fun hu=>k61 p19 hu p20)
   let p22:=fun hu=>k156 hu p21
   let p23:=fun hu=>k342 hu p0
   let p24:=fun hu=>k239 hu p11
   let p25:=fun hu=>k381 p0 hu
   let p26:=fun hu=>k412 hu p25 p16 a0
   let p27:=nn (fun hu=>k34 p24 hu p26)
   let p28:=fun hu=>k303 hu p27
   let p29:=nn (fun hu=>k25 p23 p28 hu)
   let p30:=fun hu=>k169 hu p29
   k23 p12 p22 p30
  have k586:c 17 = 2 → c 24 ≠ 0 → c 45 ≠ 0 → c 7 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k328 a3 hu
   let p1:=fun hu=>k547 hu
   let p2:=fun hu=>k109 a3 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k81 p2 hu p3)
   let p5:=fun hu=>k314 hu p4
   let p6:=fun hu=>k154 a0 hu
   let p7:=fun hu=>k552 hu p5 p6
   let p8:=nn (fun hu=>k56 hu p1 p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=nn (fun hu=>k46 p9 p5 hu)
   let p11:=fun hu=>k172 hu p10
   let p12:=nn (fun hu=>k35 p0 hu p11)
   let p13:=fun hu=>k121 p12 hu
   let p14:=fun hu=>k248 hu a3
   let p15:=fun hu=>k386 hu
   let p16:=nn (fun hu=>k5 p14 p15 hu)
   let p17:=fun hu=>k151 p16 hu
   let p18:=nn (fun hu=>k73 hu p13 p17)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k346 p12 hu
   let p21:=fun hu=>k532 hu p19 p20 p7
   let p22:=fun hu=>k486 hu p17 p19
   let p23:=nn (fun hu=>k76 hu p21 p22)
   let p24:=fun hu=>k190 hu p23
   let p25:=fun hu=>k247 a0 hu
   let p26:=nn (fun hu=>k65 a2 hu p25)
   let p27:=fun hu=>k379 hu p26
   let p28:=fun hu=>k128 hu p23
   let p29:=fun hu=>k385 hu
   let p30:=nn (fun hu=>k551 p7 p22 p17 p5 p0 hu)
   let p31:=fun hu=>k210 p30 hu
   let p32:=nn (fun hu=>k72 p29 p31 hu)
   let p33:=fun hu=>k317 hu p32
   let p34:=nn (fun hu=>k13 p28 hu p33)
   let p35:=fun hu=>k194 p34 hu
   let p36:=nn (fun hu=>k36 a1 p35 hu)
   let p37:=fun hu=>k359 hu p36
   let p38:=nn (fun hu=>k7 hu p27 p37)
   let p39:=fun hu=>k242 p38 hu
   let p40:=fun hu=>k472 hu p22 p24
   let p41:=nn (fun hu=>k80 p39 hu p40)
   let p42:=fun hu=>k300 hu p41
   let p43:=fun hu=>k331 a3 hu
   let p44:=fun hu=>k262 hu a0
   let p45:=nn (fun hu=>k22 p43 hu p44)
   let p46:=fun hu=>k208 hu p45
   let p47:=nn (fun hu=>k488 p36 p40 p24 p27 hu)
   let p48:=fun hu=>k373 hu p47
   let p49:=fun hu=>k293 p47 hu
   let p50:=fun hu=>k221 hu p47
   let p51:=fun hu=>k88 p47 hu
   let p52:=fun hu=>k325 p36 hu
   let p53:=fun hu=>k115 hu p36
   let p54:=nn (fun hu=>k585 hu p46 p48 p49 p50 p51 p52 p53)
   let p55:=fun hu=>k354 hu p54
   k59 p24 p42 p55
  have k587:c 53 ≠ 2 → c 5 ≠ 2 → c 0 ≠ 1 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k2 hu a2 a5)
   let p1:=fun hu=>k288 p0 hu
   let p2:=nn (fun hu=>k6 p1 hu a4)
   let p3:=fun hu=>k447 hu p2 a5 a0 a3
   let p4:=fun hu=>k548 hu
   let p5:=nn (fun hu=>k60 p3 p4 hu)
   let p6:=fun hu=>k373 hu p5
   let p7:=fun hu=>k88 p5 hu
   let p8:=nn (fun hu=>k585 hu a2 p6 a0 a1 p7 a3 a4)
   let p9:=fun hu=>k75 hu p8
   let p10:=nn (fun hu=>k573 p1 p9 hu a1)
   let p11:=fun hu=>k142 hu p10
   let p12:=nn (fun hu=>k415 p2 hu p11 a3 a5)
   let p13:=nn (fun hu=>k18 p11 hu p6)
   k369 p12 p13
  have k588:c 53 = 2 → c 40 ≠ 0 → c 25 ≠ 2 → c 6 ≠ 2 → c 2 ≠ 2 → c 55 ≠ 2 → c 24 ≠ 1 → c 0 ≠ 2 → c 29 ≠ 2 → c 3 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k405 a0 hu a2 a4 a7 p0)
   let p2:=fun hu=>k354 hu p1
   let p3:=nn (fun hu=>k59 a1 hu p2)
   let p4:=fun hu=>k191 p3 hu
   let p5:=fun hu=>k497 hu a1 a5
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k308 hu p6
   let p8:=fun hu=>k391 hu
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k547 hu
   let p12:=fun hu=>k390 hu
   let p13:=fun hu=>k284 hu p6
   let p14:=fun hu=>k385 hu
   let p15:=fun hu=>k128 hu p6
   let p16:=nn (fun hu=>k13 p15 hu a3)
   let p17:=fun hu=>k316 p16 hu
   let p18:=nn (fun hu=>k72 p14 p17 hu)
   let p19:=fun hu=>k211 hu p18
   let p20:=nn (fun hu=>k53 p13 hu p19)
   let p21:=fun hu=>k294 p20 hu
   let p22:=nn (fun hu=>k79 p12 p21 hu)
   let p23:=fun hu=>k117 hu p22
   let p24:=nn (fun hu=>k56 hu p11 p23)
   let p25:=fun hu=>k305 p24 hu
   let p26:=nn (fun hu=>k420 p6 a3 p10 hu p25)
   let p27:=fun hu=>k278 hu p24
   let p28:=nn (fun hu=>k46 p27 hu a8)
   k171 p26 p28
  have k589:c 0 ≠ 1 → c 53 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k2 hu a0 a4)
   let p1:=fun hu=>k288 p0 hu
   let p2:=nn (fun hu=>k6 p1 hu a3)
   let p3:=fun hu=>k447 hu p2 a4 a1 a2
   let p4:=fun hu=>k548 hu
   let p5:=nn (fun hu=>k587 a1 hu a0 a2 a3 a4)
   let p6:=fun hu=>k221 p5 hu
   k60 p3 p4 p6
  have k590:c 41 ≠ 2 → c 40 ≠ 0 → c 55 ≠ 2 → c 24 = 2 → c 24 ≠ 1 → c 29 ≠ 2 → c 3 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k513 a3 hu a0)
   let p1:=fun hu=>k354 hu p0
   let p2:=nn (fun hu=>k59 a1 hu p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=fun hu=>k497 hu a1 a2
   let p5:=nn (fun hu=>k76 hu p3 p4)
   let p6:=fun hu=>k195 hu a3
   let p7:=fun hu=>k308 hu p5
   let p8:=fun hu=>k391 hu
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k547 hu
   let p12:=fun hu=>k390 hu
   let p13:=fun hu=>k284 hu p5
   let p14:=fun hu=>k385 hu
   let p15:=fun hu=>k128 hu p5
   let p16:=nn (fun hu=>k13 p15 hu p6)
   let p17:=fun hu=>k316 p16 hu
   let p18:=nn (fun hu=>k72 p14 p17 hu)
   let p19:=fun hu=>k211 hu p18
   let p20:=nn (fun hu=>k53 p13 hu p19)
   let p21:=fun hu=>k294 p20 hu
   let p22:=nn (fun hu=>k79 p12 p21 hu)
   let p23:=fun hu=>k117 hu p22
   let p24:=nn (fun hu=>k56 hu p11 p23)
   let p25:=fun hu=>k305 p24 hu
   let p26:=nn (fun hu=>k420 p5 p6 p10 hu p25)
   let p27:=fun hu=>k278 hu p24
   let p28:=nn (fun hu=>k46 p27 hu a5)
   k171 p26 p28
  have k591:c 50 = 2 → c 9 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → c 34 ≠ 0 → c 0 = 1 → c 53 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k340 a5 hu
   let p1:=fun hu=>k323 hu a0
   let p2:=nn (fun hu=>k52 a4 hu p1)
   let p3:=fun hu=>k174 hu p2
   let p4:=nn (fun hu=>k11 hu p3 a2)
   let p5:=fun hu=>k137 p4 hu
   let p6:=fun hu=>k108 hu a0
   let p7:=fun hu=>k75 hu a0
   let p8:=fun hu=>k559 hu a5 p1 p6 p7 a1 a2 a3
   let p9:=nn (fun hu=>k40 hu p8 a7)
   let p10:=fun hu=>k89 p9 hu
   let p11:=nn (fun hu=>k63 p10 hu a3)
   let p12:=fun hu=>k273 hu p11
   let p13:=nn (fun hu=>k51 p5 p12 hu)
   let p14:=fun hu=>k189 p13 hu
   let p15:=nn (fun hu=>k61 hu p0 p14)
   let p16:=fun hu=>k155 hu p15
   let p17:=fun hu=>k269 p9 hu
   let p18:=fun hu=>k217 hu p13
   let p19:=nn (fun hu=>k48 p17 hu p18)
   let p20:=fun hu=>k165 hu p19
   let p21:=nn (fun hu=>k23 p16 p20 hu)
   let p22:=fun hu=>k285 p4 hu
   let p23:=nn (fun hu=>k29 p22 hu p6)
   let p24:=fun hu=>k180 p23 hu
   let p25:=nn (fun hu=>k78 hu p24 a6)
   let p26:=fun hu=>k250 hu p25
   let p27:=nn (fun hu=>k459 a5 p26 p24 hu)
   k94 p21 p27
  have k592:c 5 ≠ 0 → c 43 ≠ 0 → c 50 ≠ 2 → c 5 ≠ 2 → c 34 ≠ 0 → c 26 ≠ 1 → c 42 ≠ 1 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k11 a0 hu a3)
   let p1:=fun hu=>k286 p0 hu
   k418 a6 a4 a9 a5 a0 a1 p1 a2 a7 a8
  have k593:c 25 = 0 → c 50 ≠ 2 → c 5 ≠ 2 → c 43 ≠ 2 → c 53 ≠ 2 → c 25 ≠ 2 → c 2 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k89 a0 hu
   let p1:=nn (fun hu=>k589 hu a4 a5 a6 a7)
   let p2:=fun hu=>k289 p1 hu
   let p3:=nn (fun hu=>k6 hu p2 a6)
   let p4:=fun hu=>k348 p3 hu
   let p5:=fun hu=>k376 p1 hu
   let p6:=fun hu=>k340 p1 hu
   let p7:=nn (fun hu=>k592 hu p0 a1 a2 p4 p5 p6 a5 a6 a7)
   let p8:=fun hu=>k137 p7 hu
   let p9:=nn (fun hu=>k63 p0 hu a3)
   let p10:=fun hu=>k273 hu p9
   let p11:=nn (fun hu=>k51 p8 p10 hu)
   let p12:=fun hu=>k189 p11 hu
   let p13:=nn (fun hu=>k61 hu p6 p12)
   let p14:=fun hu=>k155 hu p13
   let p15:=fun hu=>k269 a0 hu
   let p16:=fun hu=>k217 hu p11
   let p17:=nn (fun hu=>k48 p15 hu p16)
   let p18:=fun hu=>k165 hu p17
   let p19:=nn (fun hu=>k23 p14 p18 hu)
   let p20:=fun hu=>k94 p19 hu
   let p21:=nn (fun hu=>k41 hu p5 p20)
   let p22:=nn (fun hu=>k413 p11 p21 p0 hu a1 a5)
   let p23:=fun hu=>k310 p21 hu
   let p24:=nn (fun hu=>k78 p23 hu a4)
   k180 p22 p24
  have k594:c 52 = 1 → c 11 ≠ 2 → c 7 = 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu a0
   let p1:=fun hu=>k578 hu a3
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k233 hu p2
   let p4:=fun hu=>k99 p2 hu
   let p5:=fun hu=>k586 hu p3 p4 a2
   let p6:=nn (fun hu=>k27 a3 hu p5)
   let p7:=fun hu=>k246 p6 hu
   let p8:=fun hu=>k515 hu a3 p7 a1
   let p9:=nn (fun hu=>k65 p4 p7 hu)
   let p10:=fun hu=>k380 hu p9
   let p11:=nn (fun hu=>k7 p8 hu p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k282 hu p6
   let p14:=nn (fun hu=>k19 hu p13 a1)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k392 hu
   let p17:=nn (fun hu=>k49 p15 p16 hu)
   let p18:=fun hu=>k198 p17 hu
   let p19:=nn (fun hu=>k80 hu p12 p18)
   let p20:=fun hu=>k299 hu p19
   let p21:=fun hu=>k109 a2 hu
   let p22:=fun hu=>k185 p6 hu
   let p23:=nn (fun hu=>k81 p21 p22 hu)
   let p24:=fun hu=>k277 hu p23
   let p25:=fun hu=>k430 hu p7 p8 p24
   let p26:=nn (fun hu=>k36 p3 p25 hu)
   let p27:=fun hu=>k325 p26 hu
   let p28:=fun hu=>k195 hu p26
   let p29:=fun hu=>k115 hu p26
   let p30:=fun hu=>k331 a2 hu
   let p31:=fun hu=>k261 hu p6
   let p32:=nn (fun hu=>k22 p30 p31 hu)
   let p33:=fun hu=>k209 hu p32
   let p34:=fun hu=>k315 hu p23
   let p35:=fun hu=>k588 hu p20 p27 p28 p29 p18 p25 p33 p34 p8 p1
   let p36:=nn (fun hu=>k589 hu p35 p27 p29 p33)
   let p37:=nn (fun hu=>k590 hu p20 p18 p26 p25 p34 p8 p1)
   let p38:=fun hu=>k373 hu p37
   let p39:=fun hu=>k221 hu p37
   let p40:=fun hu=>k88 p37 hu
   let p41:=fun hu=>k289 p36 hu
   let p42:=nn (fun hu=>k6 hu p41 p29)
   let p43:=fun hu=>k348 p42 hu
   let p44:=fun hu=>k591 hu p38 p39 p40 p43 p36 p35 p27
   let p45:=fun hu=>k593 hu p44 p39 p40 p35 p27 p29 p33
   let p46:=nn (fun hu=>k40 p45 hu p27)
   let p47:=fun hu=>k143 hu p46
   let p48:=nn (fun hu=>k407 p36 p47 hu p26)
   let p49:=nn (fun hu=>k18 hu p47 p38)
   k368 p48 p49
  have k595:c 50 ≠ 2 → c 24 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k513 a1 a0 hu)
   let p1:=fun hu=>k373 hu p0
   let p2:=fun hu=>k293 p0 hu
   let p3:=fun hu=>k88 p0 hu
   let p4:=fun hu=>k325 a1 hu
   let p5:=fun hu=>k115 hu a1
   let p6:=nn (fun hu=>k585 a0 hu p1 p2 a2 p3 p4 p5)
   let p7:=fun hu=>k4 p6 hu
   let p8:=fun hu=>k593 hu a0 a2 p3 p2 p4 p5 p7
   let p9:=nn (fun hu=>k40 p8 hu p4)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k407 p6 p10 hu a1)
   let p12:=nn (fun hu=>k18 hu p10 p1)
   k368 p11 p12
  have k596:c 0 = 1 → c 24 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k595 hu a1 a2)
   let p1:=fun hu=>k289 a0 hu
   let p2:=fun hu=>k115 hu a1
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k348 p3 hu
   let p5:=fun hu=>k323 hu p0
   let p6:=nn (fun hu=>k52 p4 hu p5)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k11 hu p7 a2)
   let p9:=fun hu=>k219 p8 hu
   let p10:=fun hu=>k548 hu
   let p11:=nn (fun hu=>k60 p9 p10 hu)
   let p12:=fun hu=>k373 hu p11
   let p13:=fun hu=>k88 p11 hu
   let p14:=fun hu=>k293 p11 hu
   let p15:=fun hu=>k325 a1 hu
   k591 p0 p12 a2 p13 p4 a0 p14 p15
  have k597:c 17 = 2 → c 24 ≠ 0 → c 7 = 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k586 a0 a1 hu a2)
   let p1:=fun hu=>k109 a2 hu
   let p2:=fun hu=>k186 a0 hu
   let p3:=nn (fun hu=>k81 p1 hu p2)
   let p4:=fun hu=>k276 hu p3
   k538 p0 a3 p4
  have k598:c 24 = 2 → c 5 ≠ 2 → c 11 ≠ 2 → c 7 = 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k596 hu a0 a1
   let p1:=fun hu=>k325 a0 hu
   let p2:=fun hu=>k115 hu a0
   let p3:=fun hu=>k331 a3 hu
   let p4:=fun hu=>k38 hu a0
   let p5:=fun hu=>k235 a0 hu
   let p6:=fun hu=>k597 hu p4 a3 p5
   let p7:=nn (fun hu=>k27 a4 hu p6)
   let p8:=fun hu=>k261 hu p7
   let p9:=nn (fun hu=>k22 p3 p8 hu)
   let p10:=fun hu=>k209 hu p9
   let p11:=nn (fun hu=>k589 p0 hu p1 p2 p10)
   let p12:=fun hu=>k195 hu a0
   let p13:=fun hu=>k282 hu p7
   let p14:=nn (fun hu=>k19 hu p13 a2)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k392 hu
   let p17:=nn (fun hu=>k49 p15 p16 hu)
   let p18:=fun hu=>k198 p17 hu
   let p19:=fun hu=>k39 hu a0
   let p20:=fun hu=>k109 a3 hu
   let p21:=fun hu=>k185 p7 hu
   let p22:=nn (fun hu=>k81 p20 p21 hu)
   let p23:=fun hu=>k315 hu p22
   let p24:=fun hu=>k246 p7 hu
   let p25:=fun hu=>k515 hu a4 p24 a2
   let p26:=nn (fun hu=>k588 p11 hu p1 p12 p2 p18 p19 p10 p23 p25 p5)
   let p27:=fun hu=>k359 hu a0
   let p28:=nn (fun hu=>k7 p25 hu p27)
   let p29:=fun hu=>k243 p28 hu
   let p30:=nn (fun hu=>k80 hu p29 p18)
   k299 p26 p30
  have k599:c 56 = 2 → c 24 ≠ 2 → c 5 ≠ 2 → c 4 ≠ 2 → c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k27 a5 hu p0)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k515 hu a5 p2 a4
   let p4:=fun hu=>k430 hu p2 p3 a3
   let p5:=nn (fun hu=>k36 hu p4 a1)
   let p6:=fun hu=>k578 hu a5
   let p7:=nn (fun hu=>k512 p5 p6 hu)
   let p8:=fun hu=>k129 p7 hu
   let p9:=fun hu=>k114 hu p5
   let p10:=fun hu=>k324 p5 hu
   let p11:=nn (fun hu=>k573 p9 hu p10 a2)
   let p12:=fun hu=>k353 hu p11
   let p13:=fun hu=>k282 hu p1
   let p14:=nn (fun hu=>k19 hu p13 a4)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k392 hu
   let p17:=nn (fun hu=>k49 p15 p16 hu)
   let p18:=fun hu=>k198 p17 hu
   let p19:=fun hu=>k497 hu p12 p18
   let p20:=nn (fun hu=>k76 hu p8 p19)
   let p21:=fun hu=>k14 p7 hu
   let p22:=fun hu=>k308 hu p20
   let p23:=fun hu=>k391 hu
   let p24:=nn (fun hu=>k45 p22 p23 hu)
   let p25:=fun hu=>k103 p24 hu
   let p26:=fun hu=>k547 hu
   let p27:=fun hu=>k390 hu
   let p28:=fun hu=>k284 hu p20
   let p29:=fun hu=>k385 hu
   let p30:=fun hu=>k233 p5 hu
   let p31:=nn (fun hu=>k42 p30 hu p6)
   let p32:=fun hu=>k182 p31 hu
   let p33:=nn (fun hu=>k72 p29 p32 hu)
   let p34:=fun hu=>k211 hu p33
   let p35:=nn (fun hu=>k53 p28 hu p34)
   let p36:=fun hu=>k294 p35 hu
   let p37:=nn (fun hu=>k79 p27 p36 hu)
   let p38:=fun hu=>k117 hu p37
   let p39:=nn (fun hu=>k56 hu p26 p38)
   let p40:=fun hu=>k305 p39 hu
   let p41:=nn (fun hu=>k420 p20 p21 p25 hu p40)
   let p42:=fun hu=>k278 hu p39
   let p43:=fun hu=>k315 hu a0
   let p44:=nn (fun hu=>k46 p42 hu p43)
   k171 p41 p44
  have k600:c 56 = 1 → c 7 = 0 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k27 a2 p0 hu)
   let p2:=fun hu=>k578 hu a2
   let p3:=fun hu=>k276 hu a0
   let p4:=fun hu=>k538 hu p2 p3
   let p5:=nn (fun hu=>k586 p1 hu p4 a1)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k247 p1 hu
   let p8:=nn (fun hu=>k65 p4 hu p7)
   let p9:=fun hu=>k100 hu p8
   k42 p6 p9 p2
  have k601:c 24 = 0 → c 4 ≠ 2 → c 11 ≠ 2 → c 56 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k578 hu a4
   let p1:=nn (fun hu=>k512 a0 p0 hu)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k357 hu a0
   let p4:=fun hu=>k37 a0 hu
   let p5:=fun hu=>k38 a0 hu
   let p6:=nn (fun hu=>k599 a3 p5 hu a1 a2 a4)
   let p7:=fun hu=>k221 p6 hu
   let p8:=fun hu=>k524 hu p3 p4 a2 p7
   let p9:=nn (fun hu=>k76 hu p2 p8)
   let p10:=fun hu=>k14 p1 hu
   let p11:=fun hu=>k308 hu p9
   let p12:=fun hu=>k391 hu
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k103 p13 hu
   let p15:=fun hu=>k547 hu
   let p16:=fun hu=>k390 hu
   let p17:=fun hu=>k284 hu p9
   let p18:=fun hu=>k385 hu
   let p19:=fun hu=>k233 a0 hu
   let p20:=nn (fun hu=>k42 p19 hu p0)
   let p21:=fun hu=>k182 p20 hu
   let p22:=nn (fun hu=>k72 p18 p21 hu)
   let p23:=fun hu=>k211 hu p22
   let p24:=nn (fun hu=>k53 p17 hu p23)
   let p25:=fun hu=>k294 p24 hu
   let p26:=nn (fun hu=>k79 p16 p25 hu)
   let p27:=fun hu=>k117 hu p26
   let p28:=nn (fun hu=>k56 hu p15 p27)
   let p29:=fun hu=>k305 p28 hu
   let p30:=nn (fun hu=>k420 p9 p10 p14 hu p29)
   let p31:=fun hu=>k278 hu p28
   let p32:=fun hu=>k315 hu a3
   let p33:=nn (fun hu=>k46 p31 hu p32)
   k171 p30 p33
  have k602:c 11 ≠ 2 → c 7 = 0 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k594 hu a0 a1 a2
   let p2:=nn (fun hu=>k77 p0 p1 hu)
   let p3:=fun hu=>k232 hu p2
   let p4:=fun hu=>k109 a1 hu
   let p5:=fun hu=>k600 hu a1 a2
   let p6:=nn (fun hu=>k81 p4 p5 hu)
   let p7:=fun hu=>k601 hu p3 a0 p6 a2
   let p8:=fun hu=>k186 hu p6
   let p9:=nn (fun hu=>k27 a2 hu p8)
   let p10:=fun hu=>k246 p9 hu
   let p11:=fun hu=>k515 hu a2 p10 a0
   let p12:=fun hu=>k430 hu p10 p11 p3
   let p13:=nn (fun hu=>k36 p7 p12 hu)
   let p14:=nn (fun hu=>k598 p13 hu a0 a1 a2)
   let p15:=fun hu=>k221 p14 hu
   let p16:=fun hu=>k282 hu p9
   let p17:=nn (fun hu=>k19 hu p16 a0)
   let p18:=fun hu=>k253 p17 hu
   let p19:=fun hu=>k392 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k198 p20 hu
   let p22:=fun hu=>k315 hu p6
   let p23:=fun hu=>k578 hu a2
   let p24:=nn (fun hu=>k590 p15 hu p21 p13 p12 p22 p11 p23)
   let p25:=fun hu=>k359 hu p13
   let p26:=nn (fun hu=>k7 p11 hu p25)
   let p27:=fun hu=>k243 p26 hu
   let p28:=nn (fun hu=>k80 hu p27 p21)
   k299 p24 p28
  have k603:c 7 = 0 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k602 hu a0 a1)
   let p1:=fun hu=>k248 hu a0
   let p2:=fun hu=>k386 hu
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k141 p3 hu
   let p5:=nn (fun hu=>k528 p0 hu p4)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k109 a0 hu
   let p8:=fun hu=>k600 hu a0 a1
   let p9:=nn (fun hu=>k81 p7 p8 hu)
   let p10:=fun hu=>k186 hu p9
   let p11:=nn (fun hu=>k27 a1 hu p10)
   let p12:=fun hu=>k153 p11 hu
   let p13:=fun hu=>k392 hu
   let p14:=fun hu=>k254 p0 hu
   let p15:=nn (fun hu=>k49 hu p13 p14)
   let p16:=fun hu=>k104 p15 hu
   let p17:=fun hu=>k394 p16 p9 hu
   k82 p6 p12 p17
  have k604:c 11 = 2 → c 57 ≠ 1 → c 21 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k254 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k104 p2 hu
   let p4:=fun hu=>k394 p3 a3 hu
   let p5:=nn (fun hu=>k82 hu a1 p4)
   let p6:=fun hu=>k296 hu p5
   let p7:=nn (fun hu=>k528 a0 p6 hu)
   let p8:=fun hu=>k214 hu p7
   let p9:=nn (fun hu=>k32 hu a2 p8)
   let p10:=fun hu=>k96 hu p9
   let p11:=fun hu=>k277 hu a3
   let p12:=nn (fun hu=>k9 p10 hu p11)
   let p13:=fun hu=>k389 hu
   let p14:=fun hu=>k111 hu a3
   let p15:=fun hu=>k207 a0 hu
   let p16:=fun hu=>k393 hu p3 p14 p15
   let p17:=nn (fun hu=>k26 p6 hu p15)
   let p18:=fun hu=>k226 p17 hu
   let p19:=nn (fun hu=>k70 p16 p18 hu)
   let p20:=fun hu=>k149 p19 hu
   let p21:=nn (fun hu=>k77 p13 hu p20)
   k231 p12 p21
  have k605:c 56 = 2 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k27 a1 hu p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k153 p1 hu
   let p4:=fun hu=>k603 hu a1
   let p5:=fun hu=>k111 hu a0
   let p6:=nn (fun hu=>k15 p4 hu p5)
   let p7:=fun hu=>k366 p6 hu
   let p8:=fun hu=>k604 hu p3 p7 a0
   let p9:=nn (fun hu=>k19 hu p2 p8)
   let p10:=fun hu=>k257 hu p9
   let p11:=fun hu=>k277 hu a0
   let p12:=fun hu=>k601 hu p11 p8 a0 a1
   let p13:=fun hu=>k246 p1 hu
   let p14:=fun hu=>k430 hu p13 p10 p11
   let p15:=nn (fun hu=>k36 p12 p14 hu)
   let p16:=fun hu=>k359 hu p15
   let p17:=nn (fun hu=>k7 p10 hu p16)
   let p18:=fun hu=>k243 p17 hu
   let p19:=fun hu=>k253 p9 hu
   let p20:=fun hu=>k392 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k198 p21 hu
   let p23:=nn (fun hu=>k80 hu p18 p22)
   let p24:=fun hu=>k299 hu p23
   let p25:=fun hu=>k315 hu a0
   let p26:=fun hu=>k578 hu a1
   let p27:=nn (fun hu=>k590 hu p24 p22 p15 p14 p25 p10 p26)
   let p28:=fun hu=>k221 hu p27
   let p29:=nn (fun hu=>k595 hu p15 p28)
   let p30:=fun hu=>k354 hu p29
   let p31:=nn (fun hu=>k59 p24 hu p30)
   let p32:=fun hu=>k191 p31 hu
   let p33:=fun hu=>k497 hu p24 p22
   let p34:=nn (fun hu=>k76 hu p32 p33)
   let p35:=fun hu=>k284 hu p34
   let p36:=fun hu=>k385 hu
   let p37:=fun hu=>k128 hu p34
   let p38:=fun hu=>k195 hu p15
   let p39:=nn (fun hu=>k13 p37 hu p38)
   let p40:=fun hu=>k316 p39 hu
   let p41:=nn (fun hu=>k72 p36 p40 hu)
   let p42:=fun hu=>k211 hu p41
   let p43:=nn (fun hu=>k53 p35 hu p42)
   let p44:=fun hu=>k390 hu
   let p45:=fun hu=>k329 p6 hu
   let p46:=nn (fun hu=>k495 p34 p38 hu p45)
   let p47:=fun hu=>k305 hu p46
   let p48:=fun hu=>k547 hu
   let p49:=nn (fun hu=>k56 p47 p48 hu)
   let p50:=fun hu=>k117 p49 hu
   let p51:=nn (fun hu=>k79 p44 hu p50)
   k294 p43 p51
  have k606:c 51 = 0 → c 6 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu a0
   let p1:=fun hu=>k385 hu
   let p2:=fun hu=>k128 hu a0
   let p3:=nn (fun hu=>k13 p2 hu a1)
   let p4:=fun hu=>k316 p3 hu
   let p5:=nn (fun hu=>k72 p1 p4 hu)
   let p6:=fun hu=>k211 hu p5
   let p7:=nn (fun hu=>k53 p0 hu p6)
   let p8:=fun hu=>k390 hu
   let p9:=nn (fun hu=>k495 a0 a1 hu a2)
   let p10:=fun hu=>k305 hu p9
   let p11:=fun hu=>k547 hu
   let p12:=nn (fun hu=>k56 p10 p11 hu)
   let p13:=fun hu=>k117 p12 hu
   let p14:=nn (fun hu=>k79 p8 hu p13)
   k294 p7 p14
  have k607:c 50 ≠ 2 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k595 a0 a1 hu)
   let p1:=nn (fun hu=>k513 a1 a0 hu)
   k221 p0 p1
  have k608:c 24 = 2 → c 23 ≠ 1 → c 55 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k7 a3 hu p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=nn (fun hu=>k80 hu p2 a2)
   let p4:=fun hu=>k299 hu p3
   let p5:=nn (fun hu=>k607 hu a0)
   let p6:=fun hu=>k354 hu p5
   let p7:=nn (fun hu=>k59 p4 hu p6)
   let p8:=fun hu=>k195 hu a0
   let p9:=fun hu=>k606 hu p8 a1
   let p10:=fun hu=>k497 hu p4 a2
   let p11:=nn (fun hu=>k76 p9 hu p10)
   k191 p7 p11
  have k609:c 23 ≠ 1 → c 4 ≠ 2 → c 55 ≠ 2 → c 3 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k430 hu a4 a3 a1
   let p1:=fun hu=>k608 hu a0 a2 a3
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=nn (fun hu=>k512 p2 a6 hu)
   let p5:=fun hu=>k14 p4 hu
   let p6:=fun hu=>k606 hu p5 a0
   let p7:=fun hu=>k129 p4 hu
   let p8:=nn (fun hu=>k76 p6 p7 hu)
   let p9:=nn (fun hu=>k497 p8 hu a2)
   let p10:=fun hu=>k353 p9 hu
   let p11:=fun hu=>k324 p2 hu
   let p12:=nn (fun hu=>k524 p8 a3 p0 a5 hu)
   let p13:=fun hu=>k221 hu p12
   k573 p3 p10 p11 p13
  have k610:c 24 = 0 → c 51 ≠ 0 → c 4 ≠ 2 → c 55 ≠ 2 → c 3 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k512 a0 a7 hu)
   let p2:=fun hu=>k129 p1 hu
   let p3:=nn (fun hu=>k76 a1 p2 hu)
   let p4:=nn (fun hu=>k497 p3 hu a3)
   let p5:=fun hu=>k353 p4 hu
   let p6:=fun hu=>k324 a0 hu
   let p7:=fun hu=>k37 a0 hu
   let p8:=nn (fun hu=>k524 p3 a4 p7 a6 hu)
   let p9:=fun hu=>k221 hu p8
   k573 p0 p5 p6 p9
  have k611:c 4 ≠ 2 → c 17 = 1 → c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a1 hu
   let p1:=fun hu=>k515 hu a3 p0 a2
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k603 hu a3
   let p5:=fun hu=>k282 hu a1
   let p6:=nn (fun hu=>k19 hu p5 a2)
   let p7:=fun hu=>k253 p6 hu
   let p8:=fun hu=>k392 hu
   let p9:=nn (fun hu=>k49 p7 p8 hu)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k431 hu p0 a0
   let p12:=nn (fun hu=>k609 hu a0 p10 p1 p0 a2 p11)
   let p13:=fun hu=>k329 hu p12
   let p14:=nn (fun hu=>k15 p4 p13 hu)
   let p15:=fun hu=>k249 hu p14
   let p16:=nn (fun hu=>k5 hu p3 p15)
   let p17:=fun hu=>k150 p16 hu
   let p18:=fun hu=>k121 p12 hu
   let p19:=nn (fun hu=>k73 p17 p18 hu)
   let p20:=fun hu=>k103 hu p19
   let p21:=nn (fun hu=>k45 hu p2 p20)
   let p22:=fun hu=>k308 p21 hu
   let p23:=fun hu=>k610 hu p22 a0 p10 p1 p0 a2 p11
   let p24:=fun hu=>k430 hu p0 p1 a0
   let p25:=nn (fun hu=>k36 p23 p24 hu)
   let p26:=fun hu=>k359 hu p25
   let p27:=nn (fun hu=>k7 p1 hu p26)
   let p28:=fun hu=>k243 p27 hu
   let p29:=nn (fun hu=>k80 hu p28 p10)
   let p30:=fun hu=>k299 hu p29
   let p31:=nn (fun hu=>k607 hu p25)
   let p32:=fun hu=>k354 hu p31
   let p33:=nn (fun hu=>k59 p30 hu p32)
   let p34:=fun hu=>k497 hu p30 p10
   let p35:=nn (fun hu=>k76 p22 hu p34)
   k191 p33 p35
  have k612:c 17 = 1 → c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k578 hu a2
   let p1:=nn (fun hu=>k611 hu a0 a1 a2)
   let p2:=fun hu=>k10 hu p1
   let p3:=fun hu=>k538 hu p0 p2
   let p4:=fun hu=>k246 a0 hu
   let p5:=fun hu=>k364 p1 hu
   k65 p3 p4 p5
  have k613:c 24 = 2 → c 45 ≠ 1 → c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k603 hu a3
   let p1:=fun hu=>k515 hu a3 a1 a2
   let p2:=fun hu=>k359 hu a0
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=nn (fun hu=>k19 hu p4 a2)
   let p6:=fun hu=>k253 p5 hu
   let p7:=fun hu=>k392 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k198 p8 hu
   let p10:=nn (fun hu=>k608 a0 hu p9 p1)
   let p11:=fun hu=>k329 hu p10
   let p12:=nn (fun hu=>k15 p0 p11 hu)
   let p13:=fun hu=>k612 hu a2 a3
   let p14:=nn (fun hu=>k27 a3 p13 hu)
   let p15:=fun hu=>k247 p14 hu
   let p16:=fun hu=>k389 hu
   let p17:=nn (fun hu=>k65 hu a1 p15)
   let p18:=fun hu=>k235 a0 hu
   let p19:=nn (fun hu=>k538 p17 p18 hu)
   let p20:=fun hu=>k231 p19 hu
   let p21:=nn (fun hu=>k77 p16 p20 hu)
   let p22:=fun hu=>k149 hu p21
   let p23:=fun hu=>k105 p8 hu
   let p24:=fun hu=>k499 p12 p15 hu p22 p23 p0
   let p25:=fun hu=>k243 p3 hu
   let p26:=nn (fun hu=>k80 hu p25 p9)
   let p27:=fun hu=>k299 hu p26
   let p28:=nn (fun hu=>k607 hu a0)
   let p29:=fun hu=>k354 hu p28
   let p30:=nn (fun hu=>k59 p27 hu p29)
   let p31:=fun hu=>k191 p30 hu
   let p32:=fun hu=>k497 hu p27 p9
   k76 p24 p31 p32
  have k614:c 51 = 0 → c 6 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k606 a0 a1 hu)
   let p1:=fun hu=>k121 p0 hu
   let p2:=fun hu=>k308 hu a0
   let p3:=fun hu=>k391 hu
   let p4:=nn (fun hu=>k45 p2 p3 hu)
   let p5:=fun hu=>k103 p4 hu
   let p6:=nn (fun hu=>k73 hu p1 p5)
   let p7:=fun hu=>k150 hu p6
   let p8:=fun hu=>k386 hu
   let p9:=fun hu=>k329 hu p0
   let p10:=nn (fun hu=>k15 a2 p9 hu)
   let p11:=fun hu=>k249 hu p10
   k5 p7 p8 p11
  have k615:c 51 ≠ 0 → c 4 ≠ 2 → c 27 ≠ 2 → c 24 = 0 → c 3 ≠ 0 → c 45 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k392 hu
   let p1:=nn (fun hu=>k610 a3 a0 a1 hu a4 a5 a6 a2)
   let p2:=fun hu=>k198 hu p1
   let p3:=nn (fun hu=>k49 hu p0 p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k244 hu p1
   let p6:=nn (fun hu=>k7 a4 hu p5)
   let p7:=fun hu=>k258 p6 hu
   k19 p4 p7 a6
  have k616:c 45 ≠ 1 → c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k612 hu a1 a2
   let p2:=nn (fun hu=>k27 a2 p1 hu)
   let p3:=fun hu=>k247 p2 hu
   let p4:=nn (fun hu=>k65 hu a0 p3)
   let p5:=fun hu=>k99 hu p4
   let p6:=fun hu=>k578 hu a2
   let p7:=nn (fun hu=>k42 p5 hu p6)
   let p8:=fun hu=>k182 p7 hu
   let p9:=nn (fun hu=>k72 p0 p8 hu)
   let p10:=fun hu=>k317 hu p9
   let p11:=fun hu=>k603 hu a2
   let p12:=fun hu=>k614 hu p10 p11
   let p13:=nn (fun hu=>k538 p4 p6 hu)
   let p14:=fun hu=>k10 p13 hu
   let p15:=fun hu=>k234 hu p7
   let p16:=fun hu=>k613 hu a0 a1 a2
   let p17:=nn (fun hu=>k36 hu p15 p16)
   let p18:=fun hu=>k515 hu a2 a0 a1
   k615 p12 p14 p6 p17 p18 a0 a1
  have k617:c 11 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k603 hu a1
   let p1:=nn (fun hu=>k616 hu a0 a1)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k612 hu a0 a1
   let p4:=nn (fun hu=>k27 a1 p3 hu)
   let p5:=nn (fun hu=>k577 p0 p4 p2 hu)
   let p6:=fun hu=>k319 hu p5
   let p7:=fun hu=>k71 p5 hu
   let p8:=fun hu=>k502 hu p6 p7
   let p9:=nn (fun hu=>k9 hu p2 p8)
   let p10:=fun hu=>k275 p9 hu
   let p11:=fun hu=>k605 hu a1
   let p12:=nn (fun hu=>k81 p10 hu p11)
   let p13:=fun hu=>k110 hu p12
   let p14:=fun hu=>k96 p9 hu
   let p15:=nn (fun hu=>k32 p14 p6 hu)
   let p16:=fun hu=>k367 hu p15
   k15 p0 p13 p16
  have k618:c 47 = 1 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k226 hu a0
   let p1:=nn (fun hu=>k617 hu a1)
   let p2:=fun hu=>k207 p1 hu
   let p3:=nn (fun hu=>k26 hu p0 p2)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k283 p1 hu
   let p6:=nn (fun hu=>k27 a1 hu p5)
   let p7:=fun hu=>k153 p6 hu
   let p8:=fun hu=>k388 hu
   let p9:=fun hu=>k158 hu a0
   let p10:=nn (fun hu=>k21 p8 p9 hu)
   let p11:=fun hu=>k119 p10 hu
   k82 p4 p7 p11
  have k619:c 4 = 1 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k618 hu a1
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k231 a0 hu
   let p3:=nn (fun hu=>k77 p1 p2 hu)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k70 hu p0 p4)
   let p6:=fun hu=>k318 hu p5
   let p7:=fun hu=>k97 a0 hu
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=nn (fun hu=>k617 hu a1)
   let p10:=fun hu=>k225 hu p5
   let p11:=nn (fun hu=>k528 p9 p10 hu)
   k214 p8 p11
  have k620:c 17 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k617 hu a0)
   let p1:=fun hu=>k283 p0 hu
   let p2:=nn (fun hu=>k27 a0 hu p1)
   let p3:=fun hu=>k185 p2 hu
   let p4:=fun hu=>k605 hu a0
   let p5:=nn (fun hu=>k81 hu p3 p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=fun hu=>k619 hu a0
   let p8:=fun hu=>k578 hu a0
   let p9:=fun hu=>k538 hu p8 p7
   let p10:=fun hu=>k246 p2 hu
   let p11:=nn (fun hu=>k65 p9 p10 hu)
   let p12:=fun hu=>k364 hu p11
   k9 p6 p7 p12
  have k621:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k28 hu a0
   k620 p0
  have k622:c 57 = 0 → False :=fun a0=>
   let p0:=fun hu=>k152 hu a0
   k620 p0
  have k623:c 56 = 0 → False :=fun a0=>
   let p0:=fun hu=>k184 hu a0
   k620 p0
  have k624:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k245 hu a0
   k620 p0
  have k625:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k20 a0 hu
   let p1:=fun hu=>k281 a0 hu
   k617 p0 p1
  have k626:c 16 ≠ 2 → c 47 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k386 hu
   let p2:=fun hu=>k625 hu
   let p3:=fun hu=>k225 hu a1
   let p4:=nn (fun hu=>k26 p3 hu a0)
   let p5:=fun hu=>k206 hu p4
   let p6:=nn (fun hu=>k19 p2 p5 hu)
   let p7:=nn (fun hu=>k528 p6 p3 hu)
   let p8:=fun hu=>k141 hu p7
   let p9:=nn (fun hu=>k5 hu p1 p8)
   let p10:=fun hu=>k150 p9 hu
   let p11:=fun hu=>k623 hu
   let p12:=fun hu=>k69 hu p7
   let p13:=fun hu=>k622 hu
   let p14:=fun hu=>k297 p4 hu
   let p15:=nn (fun hu=>k82 p13 p14 hu)
   let p16:=fun hu=>k394 p12 hu p15
   let p17:=nn (fun hu=>k81 p11 hu p16)
   let p18:=fun hu=>k314 hu p17
   let p19:=fun hu=>k127 hu p15
   let p20:=nn (fun hu=>k46 hu p18 p19)
   let p21:=fun hu=>k170 hu p20
   let p22:=nn (fun hu=>k393 a1 p12 hu a0)
   let p23:=fun hu=>k330 p22 hu
   let p24:=nn (fun hu=>k35 p21 hu p23)
   let p25:=fun hu=>k121 p24 hu
   let p26:=nn (fun hu=>k73 p10 p25 hu)
   let p27:=fun hu=>k103 hu p26
   let p28:=nn (fun hu=>k45 hu p0 p27)
   let p29:=fun hu=>k308 p28 hu
   let p30:=fun hu=>k346 p24 hu
   let p31:=fun hu=>k278 p20 hu
   let p32:=fun hu=>k547 hu
   let p33:=nn (fun hu=>k56 p31 p32 hu)
   let p34:=fun hu=>k307 p33 hu
   let p35:=nn (fun hu=>k57 hu p30 p34)
   let p36:=fun hu=>k326 hu p35
   let p37:=fun hu=>k162 hu p26
   let p38:=nn (fun hu=>k30 p36 hu p37)
   let p39:=fun hu=>k177 p38 hu
   let p40:=fun hu=>k266 p35 hu
   let p41:=fun hu=>k390 hu
   let p42:=fun hu=>k117 p33 hu
   let p43:=nn (fun hu=>k79 p41 hu p42)
   let p44:=fun hu=>k203 hu p43
   let p45:=nn (fun hu=>k64 p40 p44 hu)
   let p46:=fun hu=>k338 p45 hu
   k76 p29 p39 p46
  have k627:c 7 = 2 → c 16 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k367 a0 hu
   let p1:=fun hu=>k16 hu a0
   k576 a1 p0 p1 a2
  have k628:c 24 = 2 → c 55 ≠ 2 → c 40 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k607 hu a0)
   let p1:=fun hu=>k354 hu p0
   let p2:=nn (fun hu=>k59 a2 hu p1)
   let p3:=fun hu=>k359 hu a0
   let p4:=nn (fun hu=>k7 hu a3 p3)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k80 p5 hu a1)
   k300 p2 p6
  have k629:c 47 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k623 hu
   let p1:=fun hu=>k621 hu
   let p2:=fun hu=>k547 hu
   let p3:=fun hu=>k622 hu
   let p4:=nn (fun hu=>k70 hu a0 a1)
   let p5:=nn (fun hu=>k626 hu p4)
   let p6:=fun hu=>k298 p5 hu
   let p7:=nn (fun hu=>k82 p3 hu p6)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k552 hu p8 p6
   let p10:=nn (fun hu=>k56 hu p2 p9)
   let p11:=fun hu=>k278 hu p10
   let p12:=fun hu=>k501 hu p1 p11 p6
   let p13:=nn (fun hu=>k81 p0 hu p12)
   let p14:=fun hu=>k110 hu p13
   let p15:=fun hu=>k627 hu p5 a0
   let p16:=nn (fun hu=>k15 hu p14 p15)
   let p17:=fun hu=>k328 p16 hu
   let p18:=nn (fun hu=>k46 p11 p8 hu)
   let p19:=fun hu=>k172 hu p18
   let p20:=nn (fun hu=>k35 p17 hu p19)
   let p21:=fun hu=>k121 p20 hu
   let p22:=fun hu=>k248 hu p16
   let p23:=fun hu=>k386 hu
   let p24:=nn (fun hu=>k5 p22 p23 hu)
   let p25:=fun hu=>k151 p24 hu
   let p26:=nn (fun hu=>k73 hu p21 p25)
   let p27:=fun hu=>k160 hu p26
   let p28:=fun hu=>k346 p20 hu
   let p29:=fun hu=>k532 hu p27 p28 p9
   let p30:=fun hu=>k486 hu p25 p27
   let p31:=nn (fun hu=>k76 hu p29 p30)
   let p32:=fun hu=>k128 hu p31
   let p33:=fun hu=>k385 hu
   let p34:=nn (fun hu=>k551 p9 p30 p25 p8 p17 hu)
   let p35:=fun hu=>k210 p34 hu
   let p36:=nn (fun hu=>k72 p33 p35 hu)
   let p37:=fun hu=>k317 hu p36
   let p38:=nn (fun hu=>k13 p32 hu p37)
   let p39:=fun hu=>k194 p38 hu
   let p40:=fun hu=>k190 hu p31
   let p41:=fun hu=>k472 hu p30 p40
   let p42:=fun hu=>k625 hu
   let p43:=fun hu=>k207 hu p5
   let p44:=nn (fun hu=>k19 p42 hu p43)
   let p45:=fun hu=>k258 hu p44
   let p46:=fun hu=>k628 hu p41 p40 p45
   let p47:=nn (fun hu=>k36 hu p39 p46)
   let p48:=fun hu=>k233 p47 hu
   let p49:=fun hu=>k624 hu
   let p50:=fun hu=>k54 p34 hu
   let p51:=fun hu=>k489 hu p46 p41 p29 p50 p40
   let p52:=nn (fun hu=>k7 p51 p45 hu)
   let p53:=fun hu=>k380 p52 hu
   let p54:=nn (fun hu=>k65 p49 hu p53)
   let p55:=fun hu=>k100 hu p54
   let p56:=fun hu=>k183 hu p36
   k42 p48 p55 p56
  have k630:c 47 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k623 hu
   let p1:=fun hu=>k621 hu
   let p2:=fun hu=>k547 hu
   let p3:=fun hu=>k388 hu
   let p4:=nn (fun hu=>k629 hu a0)
   let p5:=fun hu=>k158 hu p4
   let p6:=nn (fun hu=>k21 p3 p5 hu)
   let p7:=fun hu=>k256 p6 hu
   let p8:=nn (fun hu=>k56 hu p2 p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=fun hu=>k119 p6 hu
   let p11:=fun hu=>k501 hu p1 p9 p10
   let p12:=nn (fun hu=>k81 p0 hu p11)
   let p13:=fun hu=>k110 hu p12
   let p14:=fun hu=>k276 hu p12
   let p15:=fun hu=>k319 hu p4
   let p16:=fun hu=>k502 hu p15 a0
   let p17:=nn (fun hu=>k9 hu p14 p16)
   let p18:=fun hu=>k96 p17 hu
   let p19:=nn (fun hu=>k32 p18 p15 hu)
   let p20:=fun hu=>k367 hu p19
   let p21:=nn (fun hu=>k15 hu p13 p20)
   let p22:=fun hu=>k328 p21 hu
   let p23:=fun hu=>k622 hu
   let p24:=nn (fun hu=>k82 p23 hu p10)
   let p25:=fun hu=>k126 hu p24
   let p26:=nn (fun hu=>k46 p9 p25 hu)
   let p27:=fun hu=>k172 hu p26
   let p28:=nn (fun hu=>k35 p22 hu p27)
   let p29:=fun hu=>k121 p28 hu
   let p30:=fun hu=>k248 hu p21
   let p31:=fun hu=>k386 hu
   let p32:=nn (fun hu=>k5 p30 p31 hu)
   let p33:=fun hu=>k151 p32 hu
   let p34:=nn (fun hu=>k73 hu p29 p33)
   let p35:=fun hu=>k160 hu p34
   let p36:=fun hu=>k346 p28 hu
   let p37:=fun hu=>k532 hu p35 p36 p7
   let p38:=fun hu=>k486 hu p33 p35
   let p39:=nn (fun hu=>k76 hu p37 p38)
   let p40:=fun hu=>k128 hu p39
   let p41:=fun hu=>k385 hu
   let p42:=nn (fun hu=>k551 p7 p38 p33 p25 p22 hu)
   let p43:=fun hu=>k210 p42 hu
   let p44:=nn (fun hu=>k72 p41 p43 hu)
   let p45:=fun hu=>k317 hu p44
   let p46:=nn (fun hu=>k13 p40 hu p45)
   let p47:=fun hu=>k194 p46 hu
   let p48:=fun hu=>k190 hu p39
   let p49:=fun hu=>k472 hu p38 p48
   let p50:=fun hu=>k625 hu
   let p51:=fun hu=>k541 hu p50 p49
   let p52:=fun hu=>k628 hu p49 p48 p51
   let p53:=nn (fun hu=>k36 hu p47 p52)
   let p54:=fun hu=>k233 p53 hu
   let p55:=fun hu=>k624 hu
   let p56:=fun hu=>k54 p42 hu
   let p57:=fun hu=>k489 hu p52 p49 p37 p56 p48
   let p58:=nn (fun hu=>k7 p57 p51 hu)
   let p59:=fun hu=>k380 p58 hu
   let p60:=nn (fun hu=>k65 p55 hu p59)
   let p61:=fun hu=>k100 hu p60
   let p62:=fun hu=>k389 hu
   let p63:=fun hu=>k148 p4 hu
   let p64:=nn (fun hu=>k77 p62 p63 hu)
   let p65:=fun hu=>k356 hu p64
   k42 p54 p61 p65
  have k631:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k159 a0 hu
   k630 p0
  have k632:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k227 a0 hu
   k630 p0
  have k633:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k320 a0 hu
   k630 p0
  have k634:c 12 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k631 hu
   k21 p0 a0 p1
  have k635:c 57 = 1 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k634 p0
  have k636:c 57 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k622 hu
   let p1:=fun hu=>k635 hu
   k82 p0 p1 a0
  have k637:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k127 a0 hu
   k636 p0
  have k638:c 7 = 0 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k365 a0 hu
   let p1:=fun hu=>k633 hu
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k248 hu a0
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k141 p6 hu
   k68 a1 p3 p7
  have k639:c 46 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k638 hu a0
   let p2:=fun hu=>k623 hu
   let p3:=nn (fun hu=>k636 hu)
   let p4:=fun hu=>k394 a0 hu p3
   let p5:=nn (fun hu=>k81 p2 hu p4)
   let p6:=fun hu=>k110 hu p5
   let p7:=nn (fun hu=>k15 p1 p6 hu)
   let p8:=fun hu=>k249 hu p7
   let p9:=nn (fun hu=>k5 hu p0 p8)
   let p10:=fun hu=>k150 p9 hu
   let p11:=fun hu=>k314 hu p5
   let p12:=fun hu=>k637 hu
   let p13:=nn (fun hu=>k46 hu p11 p12)
   let p14:=fun hu=>k170 hu p13
   let p15:=fun hu=>k330 p7 hu
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k121 p16 hu
   k73 p10 p17 a1
  have k640:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k625 hu
   let p1:=fun hu=>k222 hu a0
   let p2:=fun hu=>k69 a0 hu
   let p3:=fun hu=>k528 hu p1 p2
   let p4:=nn (fun hu=>k19 p0 hu p3)
   let p5:=fun hu=>k632 hu
   let p6:=nn (fun hu=>k26 p1 hu p5)
   k206 p4 p6
  have k641:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k640 hu
   let p1:=nn (fun hu=>k636 hu)
   k394 p0 a0 p1
  have k642:c 56 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k623 hu
   let p1:=fun hu=>k641 hu
   k81 p0 a0 p1
  have k643:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k103 a0 hu
   let p1:=nn (fun hu=>k639 hu p0)
   k640 p1
  have k644:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=nn (fun hu=>k639 hu p0)
   k640 p1
  have k645:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k639 hu p0)
   k640 p1
  have k646:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k314 a0 hu
   k642 p0
  have k647:c 28 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k643 hu
   k45 a0 p0 p1
  have k648:c 29 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k646 hu
   let p1:=fun hu=>k637 hu
   k46 a0 p0 p1
  have k649:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k308 hu a0
   k647 p0
  have k650:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   k648 p0
  have k651:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k278 hu a0
   k648 p0
  have k652:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k650 hu
   let p1:=fun hu=>k644 hu
   k35 p0 a0 p1
  have k653:c 37 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k651 hu
   let p1:=fun hu=>k547 hu
   k56 p0 p1 a0
  have k654:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k346 hu a0
   k652 p0
  have k655:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k117 hu a0
   k653 p0
  have k656:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k307 hu a0
   k653 p0
  have k657:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k654 hu
   let p1:=fun hu=>k656 hu
   k57 a0 p0 p1
  have k658:c 54 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k655 hu
   k79 p0 a0 p1
  have k659:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k266 hu a0
   k657 p0
  have k660:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k326 a0 hu
   k657 p0
  have k661:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k203 a0 hu
   k658 p0
  have k662:c 19 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k660 hu
   let p1:=fun hu=>k645 hu
   k30 p0 a0 p1
  have k663:c 44 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k659 hu
   let p1:=fun hu=>k661 hu
   k64 p0 p1 a0
  have k664:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k177 hu a0
   k662 p0
  have k665:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k338 hu a0
   k663 p0
  have k666:False :=
   let p0:=fun hu=>k649 hu
   let p1:=fun hu=>k664 hu
   let p2:=fun hu=>k665 hu
   k76 p0 p1 p2
  exact k666
