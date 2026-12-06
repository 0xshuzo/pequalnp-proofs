import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27675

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

end PEqualNP.Outside.L_lib_27675

open PEqualNP.Outside.L_lib_27675 in
theorem PEqualNP.Outside.L_lib_27675 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 5), (0, 29), (0, 45), (1, 17), (1, 34), (1, 41), (2, 10), (2, 22), (2, 25), (2, 37), (3, 18), (3, 21), (3, 36), (3, 39), (3, 50), (4, 15), (4, 39), (4, 50), (5, 15), (5, 22), (5, 37), (6, 17), (6, 41), (6, 55), (7, 11), (7, 30), (7, 31), (7, 40), (8, 14), (8, 38), (8, 44), (8, 46), (9, 26), (9, 33), (9, 51), (9, 53), (10, 18), (10, 20), (10, 21), (11, 16), (11, 17), (12, 17), (12, 23), (12, 55), (13, 17), (13, 24), (13, 52), (14, 23), (14, 32), (14, 43), (15, 35), (15, 49), (16, 28), (16, 40), (16, 42), (17, 28), (17, 31), (17, 47), (17, 54), (18, 29), (19, 33), (19, 34), (19, 41), (19, 51), (20, 29), (20, 37), (20, 45), (21, 25), (22, 44), (22, 45), (23, 38), (23, 54), (24, 26), (24, 47), (24, 53), (25, 36), (25, 56), (26, 32), (26, 43), (27, 30), (27, 51), (27, 53), (27, 56), (28, 34), (29, 39), (30, 44), (30, 52), (31, 52), (32, 47), (32, 54), (33, 42), (33, 43), (34, 42), (35, 37), (35, 45), (35, 56), (36, 49), (38, 55), (38, 56), (40, 44), (40, 46), (41, 48), (42, 46), (43, 46), (48, 51), (48, 55), (48, 56), (49, 50), (49, 56), (52, 53)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 17) (col0 47) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 5), (0, 29), (0, 45), (1, 17), (1, 34), (1, 41), (2, 10), (2, 22), (2, 25), (2, 37), (3, 18), (3, 21), (3, 36), (3, 39), (3, 50), (4, 15), (4, 39), (4, 50), (5, 15), (5, 22), (5, 37), (6, 17), (6, 41), (6, 55), (7, 11), (7, 30), (7, 31), (7, 40), (8, 14), (8, 38), (8, 44), (8, 46), (9, 26), (9, 33), (9, 51), (9, 53), (10, 18), (10, 20), (10, 21), (11, 16), (11, 17), (12, 17), (12, 23), (12, 55), (13, 17), (13, 24), (13, 52), (14, 23), (14, 32), (14, 43), (15, 35), (15, 49), (16, 28), (16, 40), (16, 42), (17, 28), (17, 31), (17, 47), (17, 54), (18, 29), (19, 33), (19, 34), (19, 41), (19, 51), (20, 29), (20, 37), (20, 45), (21, 25), (22, 44), (22, 45), (23, 38), (23, 54), (24, 26), (24, 47), (24, 53), (25, 36), (25, 56), (26, 32), (26, 43), (27, 30), (27, 51), (27, 53), (27, 56), (28, 34), (29, 39), (30, 44), (30, 52), (31, 52), (32, 47), (32, 54), (33, 42), (33, 43), (34, 42), (35, 37), (35, 45), (35, 56), (36, 49), (38, 55), (38, 56), (40, 44), (40, 46), (41, 48), (42, 46), (43, 46), (48, 51), (48, 55), (48, 56), (49, 50), (49, 56), (52, 53)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 17) (col0 47) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 17 = 0 := perm_left (col0 17) (col0 47)
  have cv0 : c 47 = 1 := perm_right (col0 17) (col0 47) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k1 : c 47 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k15 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k21 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k31 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k32 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k37 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k38 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k42 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k43 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k44 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k46 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k48 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k49 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k51 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k52 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k53 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k54 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k55 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k56 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k57 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k59 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k62 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k63 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k64 : c 40 = 0 → c 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k67 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k69 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k70 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k71 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k73 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k75 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k77 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k78 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k79 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k80 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k81 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k82 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k83 : c 53 = 1 → c 53 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k85 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k86 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k87 : c 33 = 0 → c 43 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k88 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k89 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k90 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k91 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k92 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k93 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k94 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k95 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k96 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k97 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k98 : c 32 = 1 → c 47 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k99 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k100 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k101 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k102 : c 30 = 0 → c 44 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k103 : c 30 = 1 → c 44 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k104 : c 30 = 2 → c 44 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k105 : c 8 = 0 → c 44 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k106 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k107 : c 8 = 2 → c 44 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k108 : c 9 = 0 → c 51 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k109 : c 9 = 1 → c 51 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k110 : c 9 = 2 → c 51 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k111 : c 32 = 2 → c 54 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k112 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k113 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k114 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k115 : c 4 = 0 → c 50 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k116 : c 4 = 1 → c 50 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k117 : c 4 = 2 → c 50 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k118 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k119 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k120 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k121 : c 27 = 0 → c 30 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k122 : c 27 = 1 → c 30 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k123 : c 27 = 2 → c 30 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k124 : c 42 = 0 → c 46 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k125 : c 42 = 1 → c 46 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k126 : c 42 = 2 → c 46 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k127 : c 41 = 0 → c 48 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k128 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k129 : c 41 = 2 → c 48 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k130 : c 48 = 0 → c 51 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k131 : c 48 = 1 → c 51 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k132 : c 48 = 2 → c 51 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k133 : c 48 = 0 → c 55 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k134 : c 48 = 1 → c 55 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k135 : c 48 = 2 → c 55 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k136 : c 9 = 0 → c 53 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k137 : c 9 = 1 → c 53 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k138 : c 9 = 2 → c 53 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k139 : c 7 = 1 → c 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k140 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k141 : c 30 = 0 → c 52 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k142 : c 30 = 1 → c 52 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k143 : c 30 = 2 → c 52 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k144 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k145 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k146 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k147 : c 19 = 0 → c 51 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k148 : c 19 = 1 → c 51 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k149 : c 19 = 2 → c 51 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k150 : c 5 = 0 → c 15 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k151 : c 5 = 1 → c 15 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k152 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k153 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k154 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k155 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k156 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k157 : c 3 = 1 → c 18 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k158 : c 3 = 2 → c 18 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k159 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k160 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k161 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k162 : c 22 = 0 → c 45 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k163 : c 22 = 1 → c 45 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k164 : c 22 = 2 → c 45 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k165 : c 13 = 2 → c 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k166 : c 43 = 0 → c 46 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k167 : c 43 = 1 → c 46 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k168 : c 43 = 2 → c 46 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k169 : c 3 = 0 → c 36 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k170 : c 3 = 1 → c 36 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k171 : c 3 = 2 → c 36 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k172 : c 2 = 0 → c 10 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k173 : c 2 = 1 → c 10 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k174 : c 2 = 2 → c 10 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k175 : c 28 = 1 → c 34 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k176 : c 28 = 2 → c 34 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k177 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k178 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k179 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k180 : c 10 = 0 → c 21 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k181 : c 10 = 1 → c 21 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k182 : c 10 = 2 → c 21 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k183 : c 2 = 0 → c 25 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k184 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k185 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k186 : c 11 = 1 → c 16 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k187 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k188 : c 3 = 0 → c 21 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k189 : c 3 = 1 → c 21 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k190 : c 3 = 2 → c 21 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k191 : c 3 = 0 → c 50 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k192 : c 3 = 1 → c 50 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k193 : c 3 = 2 → c 50 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k194 : c 38 = 0 → c 55 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k195 : c 38 = 1 → c 55 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k196 : c 38 = 2 → c 55 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k197 : c 0 = 0 → c 29 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k198 : c 0 = 1 → c 29 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k199 : c 0 = 2 → c 29 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k200 : c 12 = 1 → c 55 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k201 : c 12 = 2 → c 55 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k202 : c 1 = 0 → c 17 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k203 : c 20 = 0 → c 29 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k204 : c 20 = 1 → c 29 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k205 : c 20 = 2 → c 29 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k206 : c 3 = 0 → c 39 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k207 : c 3 = 1 → c 39 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k208 : c 3 = 2 → c 39 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k209 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k210 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k211 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k212 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k213 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k214 : c 13 = 1 → c 52 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k215 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k216 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k217 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k218 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k219 : c 8 = 1 → c 38 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k220 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k221 : c 1 = 1 → c 34 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k222 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k223 : c 27 = 0 → c 51 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k224 : c 27 = 1 → c 51 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k225 : c 27 = 2 → c 51 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k226 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k227 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k228 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k229 : c 40 = 0 → c 44 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k230 : c 40 = 1 → c 44 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k231 : c 40 = 2 → c 44 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k232 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k233 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k234 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k235 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k236 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k237 : c 6 = 1 → c 55 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k238 : c 6 = 2 → c 55 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k239 : c 17 = 0 → c 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k240 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k241 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k242 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k243 : c 27 = 0 → c 56 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k244 : c 27 = 1 → c 56 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k245 : c 27 = 2 → c 56 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k246 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k247 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k248 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k249 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k250 : c 7 = 2 → c 31 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k251 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k252 : c 48 = 0 → c 56 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k253 : c 48 = 1 → c 56 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k254 : c 48 = 2 → c 56 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k255 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k256 : c 9 = 1 → c 26 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k257 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k258 : c 1 = 1 → c 41 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k259 : c 1 = 2 → c 41 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k260 : c 6 = 1 → c 41 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k261 : c 6 = 2 → c 41 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k262 : c 27 = 0 → c 53 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k263 : c 27 = 1 → c 53 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k264 : c 27 = 2 → c 53 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k265 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k266 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k267 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k268 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k269 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k270 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k271 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k272 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k273 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k274 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k275 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k276 : c 23 = 1 → c 54 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k277 : c 23 = 2 → c 54 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k278 : c 24 = 0 → c 53 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k279 : c 24 = 2 → c 53 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k280 : c 14 = 0 → c 43 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k281 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k282 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k283 : c 31 = 1 → c 52 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 31 = 2 → c 52 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k285 : c 38 = 0 → c 56 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k286 : c 38 = 1 → c 56 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k287 : c 38 = 2 → c 56 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k288 : c 26 = 0 → c 43 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k289 : c 26 = 1 → c 43 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k290 : c 26 = 2 → c 43 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k291 : c 4 = 0 → c 15 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k292 : c 4 = 1 → c 15 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k293 : c 4 = 2 → c 15 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k294 : c 17 = 0 → c 54 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k295 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k296 : c 5 = 1 → c 37 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k297 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k298 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k299 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k300 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k301 : c 29 = 0 → c 39 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k302 : c 29 = 1 → c 39 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k303 : c 29 = 2 → c 39 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k304 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k305 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k306 : c 40 = 0 → c 46 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k307 : c 40 = 1 → c 46 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k308 : c 40 = 2 → c 46 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k309 : c 0 = 0 → c 45 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k310 : c 0 = 1 → c 45 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k311 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k312 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k313 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k314 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k315 : c 16 = 0 → c 42 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k316 : c 16 = 1 → c 42 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k317 : c 16 = 2 → c 42 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k318 : c 9 = 0 → c 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k319 : c 9 = 1 → c 33 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k320 : c 9 = 2 → c 33 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k321 : c 52 = 0 → c 53 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k322 : c 52 = 1 → c 53 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k323 : c 52 = 2 → c 53 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k324 : c 19 = 0 → c 34 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k325 : c 19 = 1 → c 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k326 : c 19 = 2 → c 34 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k327 : c 7 = 0 → c 40 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k328 : c 7 = 1 → c 40 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k329 : c 7 = 2 → c 40 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k330 : c 25 = 0 → c 56 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k331 : c 25 = 1 → c 56 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k332 : c 25 = 2 → c 56 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k333 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k334 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k335 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k336 : c 35 = 0 → c 37 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k337 : c 35 = 1 → c 37 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k338 : c 35 = 2 → c 37 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k339 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k340 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k341 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k342 : c 21 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k343 : c 21 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k344 : c 21 = 2 → c 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k345 : c 16 = 1 → c 28 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k346 : c 16 = 2 → c 28 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k347 : c 14 = 0 → c 32 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k348 : c 14 = 2 → c 32 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k349 : c 35 = 0 → c 56 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k350 : c 35 = 1 → c 56 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k351 : c 35 = 2 → c 56 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k352 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k353 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k354 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k355 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k356 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k357 : c 0 = 1 → c 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k358 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k359 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k360 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k361 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k362 : c 14 = 0 → c 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k363 : c 14 = 1 → c 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k364 : c 14 = 2 → c 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k365 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k366 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k367 : c 36 = 0 → c 49 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k368 : c 36 = 1 → c 49 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k369 : c 36 = 2 → c 49 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k370 : c 49 = 0 → c 56 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k371 : c 49 = 1 → c 56 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k372 : c 49 = 2 → c 56 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k373:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k93 a0 p0
  have k374:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k94 p0 a0
  have k375:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k98 a0 p0
  have k376:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k202 a0 p0
  have k377:c 6 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k209 a0 p0
  have k378:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k210 a0 p0
  have k379:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k239 p0 a0
  have k380:c 11 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k251 a0 p0
  have k381:c 54 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k294 p0 a0
  have k382:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k355 a0 p0
  have k383:c 34 = 1 → c 19 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu a0
   let p1:=nn (fun hu=>k31 hu p0 a1)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k376 hu
   let p4:=fun hu=>k221 hu a0
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k259 p5 hu
   k66 p2 a2 p6
  have k384:c 7 = 1 → c 16 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a2)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k380 hu
   let p4:=fun hu=>k139 a0 hu
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k187 p5 hu
   k28 p2 a1 p6
  have k385:c 7 = 0 → c 44 ≠ 0 → c 40 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a2)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k226 a0 hu
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k104 p4 hu
   k72 a1 p2 p5
  have k386:c 46 = 2 → c 34 ≠ 1 → c 52 = 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 hu a0
   let p1:=nn (fun hu=>k16 hu a3 p0)
   let p2:=fun hu=>k105 p1 hu
   let p3:=fun hu=>k308 hu a0
   let p4:=fun hu=>k142 hu a2
   let p5:=fun hu=>k385 hu p2 p3 p4
   let p6:=fun hu=>k374 hu
   let p7:=fun hu=>k283 hu a2
   let p8:=nn (fun hu=>k51 p6 p7 hu)
   let p9:=fun hu=>k250 hu p8
   let p10:=nn (fun hu=>k15 p5 hu p9)
   let p11:=nn (fun hu=>k384 p10 hu p3)
   let p12:=fun hu=>k316 p11 hu
   let p13:=fun hu=>k126 hu a0
   let p14:=nn (fun hu=>k68 hu p12 p13)
   let p15:=fun hu=>k312 hu p14
   let p16:=fun hu=>k379 hu
   let p17:=fun hu=>k345 p11 hu
   let p18:=nn (fun hu=>k47 p16 p17 hu)
   let p19:=fun hu=>k176 p18 hu
   k54 p15 a1 p19
  have k387:c 7 = 1 → c 40 ≠ 2 → c 46 ≠ 2 → c 34 ≠ 1 → c 19 ≠ 2 → c 9 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k384 a0 hu a1)
   let p2:=fun hu=>k345 p1 hu
   let p3:=nn (fun hu=>k47 p0 p2 hu)
   let p4:=fun hu=>k176 p3 hu
   let p5:=nn (fun hu=>k54 hu a3 p4)
   let p6:=fun hu=>k324 hu p5
   let p7:=nn (fun hu=>k31 p6 hu a4)
   let p8:=fun hu=>k360 p7 hu
   let p9:=fun hu=>k312 p5 hu
   let p10:=fun hu=>k316 p1 hu
   let p11:=nn (fun hu=>k68 p9 p10 hu)
   let p12:=fun hu=>k213 hu p11
   let p13:=nn (fun hu=>k53 hu p8 p12)
   let p14:=fun hu=>k318 hu p13
   let p15:=nn (fun hu=>k18 p14 hu a5)
   let p16:=fun hu=>k256 p15 hu
   let p17:=fun hu=>k87 p13 hu
   let p18:=fun hu=>k328 a0 hu
   let p19:=nn (fun hu=>k63 hu p18 a1)
   let p20:=fun hu=>k306 p19 hu
   let p21:=nn (fun hu=>k76 p20 hu a2)
   let p22:=fun hu=>k167 hu p21
   let p23:=nn (fun hu=>k70 p17 p22 hu)
   let p24:=fun hu=>k290 hu p23
   k42 a6 p16 p24
  have k388:c 40 ≠ 2 → c 34 ≠ 1 → c 19 ≠ 2 → c 52 = 1 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k386 hu a1 a3 a5
   let p1:=fun hu=>k387 hu a0 p0 a1 a2 a4 a7
   let p2:=fun hu=>k374 hu
   let p3:=fun hu=>k283 hu a3
   let p4:=nn (fun hu=>k51 p2 p3 hu)
   let p5:=fun hu=>k250 hu p4
   let p6:=nn (fun hu=>k15 hu p1 p5)
   let p7:=fun hu=>k327 p6 hu
   let p8:=nn (fun hu=>k63 p7 hu a0)
   let p9:=fun hu=>k307 p8 hu
   let p10:=nn (fun hu=>k76 hu p9 p0)
   let p11:=fun hu=>k166 hu p10
   let p12:=fun hu=>k142 hu a3
   let p13:=nn (fun hu=>k385 p6 hu a0 p12)
   let p14:=fun hu=>k105 hu p13
   let p15:=nn (fun hu=>k16 p14 a5 hu)
   let p16:=fun hu=>k146 p15 hu
   let p17:=nn (fun hu=>k23 a6 hu p16)
   let p18:=fun hu=>k281 p17 hu
   let p19:=nn (fun hu=>k70 p11 p18 hu)
   let p20:=fun hu=>k290 hu p19
   let p21:=nn (fun hu=>k42 a7 hu p20)
   let p22:=fun hu=>k256 hu p21
   let p23:=nn (fun hu=>k18 hu p22 a4)
   let p24:=fun hu=>k318 p23 hu
   let p25:=fun hu=>k89 hu p19
   let p26:=nn (fun hu=>k53 p24 hu p25)
   let p27:=fun hu=>k360 hu p26
   let p28:=nn (fun hu=>k31 hu p27 a2)
   let p29:=fun hu=>k324 p28 hu
   let p30:=fun hu=>k124 hu p10
   let p31:=fun hu=>k212 p26 hu
   let p32:=nn (fun hu=>k68 p30 p31 hu)
   let p33:=fun hu=>k314 hu p32
   k54 p29 a1 p33
  have k389:c 43 = 1 → c 46 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k76 hu p0 a1)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k281 hu a0
   let p4:=nn (fun hu=>k23 a3 p3 hu)
   let p5:=fun hu=>k146 hu p4
   k16 p2 a2 p5
  have k390:c 46 = 0 → c 43 ≠ 1 → c 34 ≠ 1 → c 19 ≠ 2 → c 9 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k70 p0 a1 hu)
   let p2:=fun hu=>k290 hu p1
   let p3:=nn (fun hu=>k42 a5 hu p2)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k18 hu p4 a4)
   let p6:=fun hu=>k318 p5 hu
   let p7:=fun hu=>k89 hu p1
   let p8:=nn (fun hu=>k53 p6 hu p7)
   let p9:=fun hu=>k360 hu p8
   let p10:=nn (fun hu=>k31 hu p9 a3)
   let p11:=fun hu=>k324 p10 hu
   let p12:=fun hu=>k124 hu a0
   let p13:=fun hu=>k212 p8 hu
   let p14:=nn (fun hu=>k68 p12 p13 hu)
   let p15:=fun hu=>k314 hu p14
   k54 p11 a2 p15
  have k391:c 34 = 2 → c 42 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k379 hu
   let p4:=fun hu=>k176 hu a0
   let p5:=nn (fun hu=>k47 p3 hu p4)
   let p6:=fun hu=>k345 hu p5
   k28 p2 p6 a2
  have k392:c 19 ≠ 2 → c 52 = 1 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k383 hu a0 a6
   let p1:=fun hu=>k386 hu p0 a1 a3
   let p2:=fun hu=>k389 hu p1 a3 a4
   let p3:=fun hu=>k390 hu p2 p0 a0 a2 a5
   let p4:=nn (fun hu=>k76 p3 hu p1)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k388 hu p0 a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k391 hu p5 p7
   let p9:=nn (fun hu=>k54 hu p0 p8)
   let p10:=fun hu=>k324 hu p9
   let p11:=nn (fun hu=>k31 p10 hu a0)
   let p12:=fun hu=>k360 p11 hu
   let p13:=fun hu=>k312 p9 hu
   let p14:=nn (fun hu=>k68 p13 p5 hu)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k53 hu p12 p15)
   let p17:=fun hu=>k318 hu p16
   let p18:=nn (fun hu=>k18 p17 hu a2)
   let p19:=fun hu=>k256 p18 hu
   let p20:=fun hu=>k87 p16 hu
   let p21:=nn (fun hu=>k70 p20 p2 hu)
   let p22:=fun hu=>k290 hu p21
   k42 a5 p19 p22
  have k393:c 52 = 1 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k392 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k161 p0 hu
   let p2:=nn (fun hu=>k66 hu a5 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=nn (fun hu=>k77 p3 hu a6)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k149 p0 hu
   let p7:=nn (fun hu=>k80 hu p5 p6)
   let p8:=fun hu=>k108 hu p7
   let p9:=nn (fun hu=>k18 p8 hu a1)
   let p10:=fun hu=>k319 p9 hu
   let p11:=fun hu=>k361 p0 hu
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k87 p12 hu
   let p14:=fun hu=>k256 p9 hu
   let p15:=nn (fun hu=>k42 a4 p14 hu)
   let p16:=fun hu=>k290 p15 hu
   let p17:=nn (fun hu=>k70 p13 hu p16)
   let p18:=nn (fun hu=>k389 p17 hu a2 a3)
   let p19:=nn (fun hu=>k386 p18 hu a0 a2)
   let p20:=fun hu=>k211 p12 hu
   let p21:=fun hu=>k126 hu p18
   let p22:=nn (fun hu=>k68 p20 hu p21)
   k313 p19 p22
  have k394:c 34 = 1 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k383 a0 hu a5)
   let p1:=fun hu=>k161 p0 hu
   let p2:=nn (fun hu=>k66 hu a5 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=nn (fun hu=>k77 p3 hu a6)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k149 p0 hu
   let p7:=nn (fun hu=>k80 hu p5 p6)
   let p8:=fun hu=>k108 hu p7
   let p9:=nn (fun hu=>k18 p8 hu a1)
   let p10:=fun hu=>k319 p9 hu
   let p11:=fun hu=>k361 p0 hu
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k87 p12 hu
   let p14:=fun hu=>k256 p9 hu
   let p15:=nn (fun hu=>k42 a4 p14 hu)
   let p16:=fun hu=>k290 p15 hu
   let p17:=nn (fun hu=>k70 p13 hu p16)
   let p18:=fun hu=>k211 p12 hu
   let p19:=fun hu=>k313 a0 hu
   let p20:=nn (fun hu=>k68 p18 p19 hu)
   let p21:=fun hu=>k126 p20 hu
   k389 p17 p21 a2 a3
  have k395:c 33 = 1 → c 19 ≠ 0 → c 9 ≠ 2 → c 41 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k360 hu a0
   let p1:=nn (fun hu=>k31 a1 p0 hu)
   let p2:=fun hu=>k161 p1 hu
   let p3:=nn (fun hu=>k66 hu a3 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k319 hu a0
   let p6:=nn (fun hu=>k18 hu p5 a2)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k149 p1 hu
   let p9:=nn (fun hu=>k80 p7 hu p8)
   let p10:=fun hu=>k131 hu p9
   k77 p4 p10 a4
  have k396:c 42 = 2 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k394 hu a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k314 hu a0
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k395 hu p3 a1 a5 a6
   let p5:=fun hu=>k213 hu a0
   let p6:=nn (fun hu=>k53 hu p4 p5)
   let p7:=fun hu=>k318 hu p6
   let p8:=nn (fun hu=>k18 p7 hu a1)
   let p9:=fun hu=>k256 p8 hu
   let p10:=fun hu=>k87 p6 hu
   let p11:=fun hu=>k126 a0 hu
   let p12:=fun hu=>k389 hu p11 a2 a3
   let p13:=nn (fun hu=>k70 p10 p12 hu)
   let p14:=fun hu=>k290 hu p13
   k42 a4 p9 p14
  have k397:c 29 = 1 → c 37 = 2 → c 45 = 2 → c 3 ≠ 2 → c 22 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 hu a0
   let p1:=fun hu=>k204 hu a0
   let p2:=fun hu=>k101 hu a2
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k352 hu p3
   let p5:=fun hu=>k198 hu a0
   let p6:=fun hu=>k311 hu a2
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=fun hu=>k297 hu a1
   let p10:=nn (fun hu=>k12 p8 hu p9)
   let p11:=fun hu=>k247 p10 hu
   let p12:=nn (fun hu=>k37 hu p11 a4)
   let p13:=fun hu=>k177 hu p12
   let p14:=fun hu=>k273 hu a1
   let p15:=nn (fun hu=>k5 p13 hu p14)
   let p16:=fun hu=>k173 p15 hu
   let p17:=nn (fun hu=>k19 p4 p16 hu)
   let p18:=fun hu=>k114 p17 hu
   let p19:=nn (fun hu=>k30 hu p0 p18)
   let p20:=fun hu=>k156 hu p19
   let p21:=fun hu=>k184 p15 hu
   let p22:=nn (fun hu=>k41 hu p21 a5)
   let p23:=fun hu=>k342 hu p22
   let p24:=fun hu=>k182 p17 hu
   let p25:=nn (fun hu=>k36 p23 hu p24)
   let p26:=fun hu=>k189 hu p25
   k8 p20 p26 a3
  have k398:c 37 = 2 → c 29 ≠ 2 → c 45 = 2 → c 3 ≠ 2 → c 22 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k397 hu a0 a2 a3 a4 a5
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k311 hu a2
   let p4:=nn (fun hu=>k2 p2 hu p3)
   let p5:=fun hu=>k216 p4 hu
   let p6:=fun hu=>k297 hu a0
   let p7:=nn (fun hu=>k12 hu p5 p6)
   let p8:=fun hu=>k246 p7 hu
   let p9:=nn (fun hu=>k37 p8 hu a4)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k273 hu a0
   let p12:=nn (fun hu=>k5 hu p10 p11)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k41 p13 hu a5)
   let p15:=fun hu=>k343 hu p14
   let p16:=fun hu=>k172 p12 hu
   let p17:=fun hu=>k203 hu p1
   let p18:=fun hu=>k101 hu a2
   let p19:=nn (fun hu=>k33 p17 hu p18)
   let p20:=fun hu=>k353 hu p19
   let p21:=nn (fun hu=>k19 p16 p20 hu)
   let p22:=fun hu=>k182 p21 hu
   let p23:=nn (fun hu=>k36 hu p15 p22)
   let p24:=fun hu=>k188 hu p23
   let p25:=fun hu=>k232 hu p1
   let p26:=fun hu=>k114 p21 hu
   let p27:=nn (fun hu=>k30 p25 hu p26)
   let p28:=fun hu=>k157 hu p27
   k8 p24 p28 a3
  have k399:c 29 = 0 → c 37 ≠ 2 → c 45 = 2 → c 15 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k203 hu a0
   let p1:=fun hu=>k101 hu a2
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=nn (fun hu=>k58 hu p3 a1)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k197 hu a0
   let p7:=fun hu=>k311 hu a2
   let p8:=nn (fun hu=>k2 p6 hu p7)
   let p9:=fun hu=>k216 p8 hu
   let p10:=nn (fun hu=>k12 p5 p9 hu)
   let p11:=fun hu=>k357 p8 hu
   let p12:=nn (fun hu=>k10 hu p11 a4)
   let p13:=fun hu=>k291 p12 hu
   let p14:=nn (fun hu=>k25 p13 a3 hu)
   k152 p10 p14
  have k400:c 29 ≠ 2 → c 45 = 2 → c 15 ≠ 1 → c 50 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 hu a3
   let p1:=fun hu=>k332 hu a5
   let p2:=fun hu=>k398 hu a0 a1 p0 a4 p1
   let p3:=fun hu=>k117 hu a3
   let p4:=fun hu=>k399 hu p2 a1 a2 p3
   let p5:=nn (fun hu=>k48 p4 hu a0)
   let p6:=fun hu=>k204 hu p5
   let p7:=fun hu=>k101 hu a1
   let p8:=nn (fun hu=>k33 hu p6 p7)
   let p9:=fun hu=>k240 p8 hu
   let p10:=nn (fun hu=>k58 p9 hu p2)
   let p11:=fun hu=>k337 hu p10
   let p12:=fun hu=>k341 hu a1
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=fun hu=>k198 hu p5
   let p16:=fun hu=>k311 hu a1
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k215 p17 hu
   let p19:=fun hu=>k296 hu p10
   let p20:=nn (fun hu=>k12 p18 p19 hu)
   let p21:=fun hu=>k152 p20 hu
   k25 p14 a2 p21
  have k401:c 20 = 0 → c 37 ≠ 2 → c 39 ≠ 2 → c 18 ≠ 2 → c 0 ≠ 2 → c 15 ≠ 1 → c 50 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k58 p0 hu a1)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k352 hu a0
   let p4:=fun hu=>k296 hu p1
   let p5:=fun hu=>k337 hu p1
   let p6:=fun hu=>k351 hu a7
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k25 p8 a5 hu)
   let p10:=fun hu=>k152 hu p9
   let p11:=nn (fun hu=>k12 hu p4 p10)
   let p12:=fun hu=>k215 hu p11
   let p13:=nn (fun hu=>k2 p12 hu a4)
   let p14:=fun hu=>k357 p13 hu
   let p15:=fun hu=>k117 hu a6
   let p16:=nn (fun hu=>k10 hu p14 p15)
   let p17:=fun hu=>k265 p16 hu
   let p18:=nn (fun hu=>k62 p17 hu a2)
   let p19:=fun hu=>k207 hu p18
   let p20:=fun hu=>k193 hu a6
   let p21:=nn (fun hu=>k8 hu p19 p20)
   let p22:=fun hu=>k156 p21 hu
   let p23:=nn (fun hu=>k30 p22 hu a3)
   let p24:=fun hu=>k113 hu p23
   let p25:=nn (fun hu=>k19 p3 p24 hu)
   let p26:=fun hu=>k174 hu p25
   let p27:=nn (fun hu=>k5 hu p2 p26)
   let p28:=fun hu=>k183 p27 hu
   let p29:=fun hu=>k188 p21 hu
   let p30:=fun hu=>k182 p25 hu
   let p31:=nn (fun hu=>k36 p29 hu p30)
   let p32:=fun hu=>k343 p31 hu
   let p33:=fun hu=>k332 hu a7
   k41 p28 p32 p33
  have k402:c 3 = 1 → c 2 ≠ 0 → c 10 ≠ 1 → c 18 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=fun hu=>k157 a0 hu
   let p2:=nn (fun hu=>k30 hu p1 a3)
   let p3:=fun hu=>k112 hu p2
   let p4:=nn (fun hu=>k19 p3 a2 hu)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k36 hu p0 p5)
   let p7:=fun hu=>k342 p6 hu
   let p8:=fun hu=>k174 hu p4
   let p9:=nn (fun hu=>k5 a1 hu p8)
   let p10:=fun hu=>k184 p9 hu
   k41 p7 p10 a4
  have k403:c 37 ≠ 2 → c 39 ≠ 2 → c 18 ≠ 2 → c 0 ≠ 2 → c 20 ≠ 2 → c 15 ≠ 1 → c 50 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k401 hu a0 a1 a2 a3 a5 a6 a7
   let p1:=nn (fun hu=>k33 p0 hu a4)
   let p2:=fun hu=>k241 p1 hu
   let p3:=nn (fun hu=>k58 hu p2 a0)
   let p4:=fun hu=>k295 hu p3
   let p5:=fun hu=>k271 hu p3
   let p6:=fun hu=>k353 hu p1
   let p7:=fun hu=>k332 hu a7
   let p8:=fun hu=>k402 hu p5 p6 a2 p7
   let p9:=fun hu=>k193 hu a6
   let p10:=nn (fun hu=>k8 hu p8 p9)
   let p11:=fun hu=>k206 p10 hu
   let p12:=nn (fun hu=>k62 p11 hu a1)
   let p13:=fun hu=>k266 hu p12
   let p14:=fun hu=>k117 hu a6
   let p15:=nn (fun hu=>k10 hu p13 p14)
   let p16:=fun hu=>k356 hu p15
   let p17:=nn (fun hu=>k2 p16 hu a3)
   let p18:=fun hu=>k216 p17 hu
   let p19:=fun hu=>k291 p15 hu
   let p20:=nn (fun hu=>k25 p19 a5 hu)
   let p21:=fun hu=>k152 hu p20
   k12 p4 p18 p21
  have k404:c 3 = 0 → c 10 ≠ 1 → c 5 ≠ 2 → c 2 ≠ 2 → c 39 ≠ 2 → c 0 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=fun hu=>k206 a0 hu
   let p2:=nn (fun hu=>k62 p1 hu a4)
   let p3:=fun hu=>k266 hu p2
   let p4:=nn (fun hu=>k10 hu p3 a6)
   let p5:=fun hu=>k356 hu p4
   let p6:=nn (fun hu=>k2 p5 hu a5)
   let p7:=fun hu=>k216 p6 hu
   let p8:=nn (fun hu=>k12 hu p7 a2)
   let p9:=fun hu=>k246 p8 hu
   let p10:=nn (fun hu=>k37 p9 hu a7)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k5 hu p11 a3)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k41 p13 hu a8)
   let p15:=fun hu=>k343 hu p14
   let p16:=fun hu=>k172 p12 hu
   let p17:=nn (fun hu=>k19 p16 a1 hu)
   let p18:=fun hu=>k182 p17 hu
   k36 p0 p15 p18
  have k405:c 10 ≠ 1 → c 5 ≠ 2 → c 2 ≠ 2 → c 39 ≠ 2 → c 18 ≠ 2 → c 0 ≠ 2 → c 50 = 2 → c 22 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k117 hu a6
   let p1:=fun hu=>k404 hu a0 a1 a2 a3 a5 p0 a7 a8
   let p2:=fun hu=>k193 hu a6
   let p3:=nn (fun hu=>k8 p1 hu p2)
   let p4:=fun hu=>k207 p3 hu
   let p5:=nn (fun hu=>k62 hu p4 a3)
   let p6:=fun hu=>k265 hu p5
   let p7:=nn (fun hu=>k10 p6 hu p0)
   let p8:=fun hu=>k357 hu p7
   let p9:=nn (fun hu=>k2 hu p8 a5)
   let p10:=nn (fun hu=>k402 p3 hu a0 a4 a8)
   let p11:=fun hu=>k177 p10 hu
   let p12:=nn (fun hu=>k37 p11 hu a7)
   let p13:=fun hu=>k247 hu p12
   let p14:=nn (fun hu=>k12 hu p13 a1)
   k215 p9 p14
  have k406:c 45 = 2 → c 15 ≠ 1 → c 50 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k400 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k234 hu p0
   let p3:=fun hu=>k311 hu a0
   let p4:=fun hu=>k101 hu a0
   let p5:=nn (fun hu=>k403 hu p1 p2 p3 p4 a1 a2 a4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k273 hu p5
   let p8:=fun hu=>k332 hu a4
   let p9:=nn (fun hu=>k405 hu p6 p7 p1 p2 p3 a2 a3 p8)
   let p10:=fun hu=>k173 hu p9
   let p11:=nn (fun hu=>k5 hu p10 p7)
   let p12:=fun hu=>k177 p11 hu
   let p13:=nn (fun hu=>k37 p12 hu a3)
   let p14:=fun hu=>k247 hu p13
   let p15:=nn (fun hu=>k12 hu p14 p6)
   let p16:=fun hu=>k215 hu p15
   let p17:=nn (fun hu=>k2 p16 hu p3)
   let p18:=fun hu=>k113 p9 hu
   let p19:=nn (fun hu=>k30 hu p18 p2)
   let p20:=fun hu=>k156 hu p19
   let p21:=fun hu=>k193 hu a2
   let p22:=nn (fun hu=>k8 p20 hu p21)
   let p23:=fun hu=>k207 p22 hu
   let p24:=nn (fun hu=>k62 hu p23 p1)
   let p25:=fun hu=>k265 hu p24
   let p26:=fun hu=>k117 hu a2
   let p27:=nn (fun hu=>k10 p25 hu p26)
   k357 p17 p27
  have k407:c 29 = 2 → c 15 ≠ 1 → c 50 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=fun hu=>k234 hu a0
   let p2:=fun hu=>k199 hu a0
   let p3:=fun hu=>k205 hu a0
   let p4:=nn (fun hu=>k403 hu p0 p1 p2 p3 a1 a2 a4)
   let p5:=fun hu=>k297 hu p4
   let p6:=fun hu=>k273 hu p4
   let p7:=fun hu=>k332 hu a4
   let p8:=nn (fun hu=>k405 hu p5 p6 p0 p1 p2 a2 a3 p7)
   let p9:=fun hu=>k173 hu p8
   let p10:=nn (fun hu=>k5 hu p9 p6)
   let p11:=fun hu=>k177 p10 hu
   let p12:=nn (fun hu=>k37 p11 hu a3)
   let p13:=fun hu=>k353 p8 hu
   let p14:=nn (fun hu=>k33 hu p13 p3)
   let p15:=fun hu=>k99 p14 hu
   let p16:=fun hu=>k406 hu a1 a2 a3 a4
   let p17:=nn (fun hu=>k74 p15 hu p16)
   k163 p12 p17
  have k408:c 2 = 0 → c 20 ≠ 1 → c 45 ≠ 2 → c 22 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=fun hu=>k177 a0 hu
   let p2:=nn (fun hu=>k37 p1 hu a3)
   let p3:=fun hu=>k163 p2 hu
   let p4:=nn (fun hu=>k74 hu p3 a2)
   let p5:=fun hu=>k339 hu p4
   let p6:=nn (fun hu=>k55 p5 hu a4)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k99 hu p4
   let p9:=nn (fun hu=>k33 p8 a1 hu)
   let p10:=fun hu=>k242 p9 hu
   k58 p0 p7 p10
  have k409:c 22 = 1 → c 37 ≠ 2 → c 45 ≠ 2 → c 15 ≠ 1 → c 4 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a2)
   let p2:=fun hu=>k339 hu p1
   let p3:=nn (fun hu=>k55 p2 hu a5)
   let p4:=fun hu=>k337 p3 hu
   let p5:=nn (fun hu=>k58 hu p4 a1)
   let p6:=fun hu=>k295 hu p5
   let p7:=fun hu=>k247 hu a0
   let p8:=nn (fun hu=>k12 p6 p7 hu)
   let p9:=fun hu=>k152 p8 hu
   let p10:=nn (fun hu=>k25 hu a3 p9)
   let p11:=fun hu=>k291 hu p10
   let p12:=fun hu=>k309 hu p1
   let p13:=fun hu=>k217 hu p8
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k357 p14 hu
   k10 p11 p15 a4
  have k410:c 37 ≠ 2 → c 45 ≠ 2 → c 15 ≠ 1 → c 4 ≠ 2 → c 22 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k37 hu p0 a4)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k162 p1 hu
   let p4:=nn (fun hu=>k74 p3 hu a1)
   let p5:=fun hu=>k340 hu p4
   let p6:=nn (fun hu=>k55 hu p5 a5)
   let p7:=fun hu=>k336 p6 hu
   let p8:=nn (fun hu=>k58 p7 hu a0)
   let p9:=fun hu=>k296 hu p8
   let p10:=fun hu=>k298 hu p6
   let p11:=nn (fun hu=>k25 p10 a2 hu)
   let p12:=fun hu=>k152 hu p11
   k12 p2 p9 p12
  have k411:c 22 = 0 → c 2 ≠ 2 → c 20 ≠ 2 → c 29 ≠ 2 → c 45 ≠ 2 → c 3 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a1)
   let p2:=fun hu=>k173 p1 hu
   let p3:=fun hu=>k162 a0 hu
   let p4:=nn (fun hu=>k74 p3 hu a4)
   let p5:=fun hu=>k100 hu p4
   let p6:=nn (fun hu=>k33 hu p5 a2)
   let p7:=fun hu=>k352 hu p6
   let p8:=nn (fun hu=>k19 p7 p2 hu)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k402 hu p0 p2 p9 a6
   let p11:=nn (fun hu=>k8 hu p10 a5)
   let p12:=fun hu=>k203 p6 hu
   let p13:=nn (fun hu=>k48 p12 hu a3)
   let p14:=fun hu=>k233 hu p13
   let p15:=nn (fun hu=>k30 hu p14 p9)
   k156 p11 p15
  have k412:c 15 ≠ 1 → c 50 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k406 hu a0 a1 a2 a3
   let p1:=fun hu=>k117 hu a1
   let p2:=fun hu=>k351 hu a3
   let p3:=nn (fun hu=>k410 hu p0 a0 p1 a2 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k242 hu p3
   let p6:=fun hu=>k407 hu a0 a1 a2 a3
   let p7:=fun hu=>k193 hu a1
   let p8:=fun hu=>k332 hu a3
   let p9:=fun hu=>k411 hu p4 p5 p6 p0 p7 p8
   let p10:=nn (fun hu=>k37 p9 hu a2)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k5 hu p11 p4)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k41 p13 hu p8)
   let p15:=fun hu=>k343 hu p14
   let p16:=fun hu=>k172 p12 hu
   let p17:=nn (fun hu=>k408 p12 hu p0 a2 p2)
   let p18:=fun hu=>k353 hu p17
   let p19:=nn (fun hu=>k19 p16 p18 hu)
   let p20:=fun hu=>k182 p19 hu
   let p21:=nn (fun hu=>k36 hu p15 p20)
   let p22:=fun hu=>k188 hu p21
   let p23:=fun hu=>k204 p17 hu
   let p24:=nn (fun hu=>k48 hu p23 p6)
   let p25:=fun hu=>k232 hu p24
   let p26:=fun hu=>k114 p19 hu
   let p27:=nn (fun hu=>k30 p25 hu p26)
   let p28:=fun hu=>k157 hu p27
   k8 p22 p28 p7
  have k413:c 45 = 1 → c 0 ≠ 0 → c 5 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a3)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k310 hu a0
   let p4:=nn (fun hu=>k2 a1 p3 hu)
   let p5:=fun hu=>k217 p4 hu
   k12 p2 a2 p5
  have k414:c 22 = 0 → c 29 ≠ 1 → c 20 ≠ 2 → c 37 ≠ 0 → c 39 ≠ 0 → c 5 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k246 hu a0
   let p1:=nn (fun hu=>k12 p0 a5 hu)
   let p2:=fun hu=>k297 p1 hu
   let p3:=nn (fun hu=>k58 a3 hu p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=nn (fun hu=>k33 hu p4 a2)
   let p6:=fun hu=>k352 hu p5
   let p7:=fun hu=>k177 hu a0
   let p8:=fun hu=>k272 hu p3
   let p9:=nn (fun hu=>k5 p7 p8 hu)
   let p10:=fun hu=>k174 p9 hu
   let p11:=nn (fun hu=>k19 p6 hu p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=fun hu=>k203 p5 hu
   let p14:=nn (fun hu=>k48 p13 a1 hu)
   let p15:=fun hu=>k234 hu p14
   let p16:=nn (fun hu=>k30 hu p12 p15)
   let p17:=fun hu=>k156 hu p16
   let p18:=fun hu=>k303 p14 hu
   let p19:=nn (fun hu=>k62 a4 hu p18)
   let p20:=fun hu=>k207 hu p19
   k8 p17 p20 a6
  have k415:c 20 = 0 → c 2 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 0 → c 3 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k352 hu a0
   let p1:=fun hu=>k203 a0 hu
   let p2:=nn (fun hu=>k48 p1 a2 hu)
   let p3:=fun hu=>k303 p2 hu
   let p4:=nn (fun hu=>k62 a3 hu p3)
   let p5:=fun hu=>k207 hu p4
   let p6:=nn (fun hu=>k8 hu p5 a4)
   let p7:=fun hu=>k156 p6 hu
   let p8:=fun hu=>k234 hu p2
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k113 hu p9
   let p11:=nn (fun hu=>k19 p0 p10 hu)
   let p12:=fun hu=>k174 hu p11
   let p13:=nn (fun hu=>k5 hu a1 p12)
   let p14:=fun hu=>k183 p13 hu
   let p15:=fun hu=>k188 p6 hu
   let p16:=fun hu=>k182 p11 hu
   let p17:=nn (fun hu=>k36 p15 hu p16)
   let p18:=fun hu=>k343 p17 hu
   k41 p14 p18 a5
  have k416:c 50 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k412 hu a0 a1 a2)
   let p1:=fun hu=>k292 hu p0
   let p2:=fun hu=>k117 hu a0
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k356 hu p3
   let p5:=fun hu=>k299 p0 hu
   let p6:=fun hu=>k351 hu a2
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k339 p7 hu
   let p9:=fun hu=>k151 hu p0
   let p10:=fun hu=>k413 hu p4 p9 a1
   let p11:=nn (fun hu=>k74 p8 p10 hu)
   let p12:=fun hu=>k311 hu p11
   let p13:=nn (fun hu=>k2 p4 hu p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k101 hu p11
   let p16:=fun hu=>k336 p7 hu
   let p17:=fun hu=>k265 p3 hu
   let p18:=fun hu=>k193 hu a0
   let p19:=fun hu=>k414 hu p14 p15 p16 p17 p9 p18
   let p20:=nn (fun hu=>k37 p19 hu a1)
   let p21:=fun hu=>k178 hu p20
   let p22:=fun hu=>k332 hu a2
   let p23:=fun hu=>k415 hu p21 p14 p17 p18 p22
   let p24:=nn (fun hu=>k33 p23 hu p15)
   let p25:=fun hu=>k353 hu p24
   let p26:=fun hu=>k241 p24 hu
   let p27:=nn (fun hu=>k58 p16 p26 hu)
   let p28:=fun hu=>k297 hu p27
   let p29:=fun hu=>k273 hu p27
   let p30:=nn (fun hu=>k398 p27 hu p11 p18 a1 p22)
   let p31:=fun hu=>k303 p30 hu
   let p32:=fun hu=>k234 hu p30
   k405 p25 p28 p29 p31 p32 p12 a0 a1 p22
  have k417:c 2 = 0 → c 4 = 0 → c 29 ≠ 1 → c 2 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=fun hu=>k115 a1 hu
   let p2:=fun hu=>k416 hu a4 a5
   let p3:=nn (fun hu=>k79 p1 hu p2)
   let p4:=fun hu=>k91 hu p3
   let p5:=fun hu=>k372 hu a5
   let p6:=nn (fun hu=>k78 hu p4 p5)
   let p7:=fun hu=>k367 hu p6
   let p8:=fun hu=>k183 a0 hu
   let p9:=fun hu=>k332 hu a5
   let p10:=nn (fun hu=>k41 p8 hu p9)
   let p11:=fun hu=>k119 p10 hu
   let p12:=nn (fun hu=>k56 p7 p11 hu)
   let p13:=fun hu=>k171 hu p12
   let p14:=fun hu=>k415 hu a3 a2 p0 p13 p9
   let p15:=fun hu=>k172 a0 hu
   let p16:=fun hu=>k192 hu p3
   let p17:=nn (fun hu=>k8 hu p16 p13)
   let p18:=fun hu=>k188 p17 hu
   let p19:=fun hu=>k343 hu p10
   let p20:=nn (fun hu=>k36 p18 p19 hu)
   let p21:=fun hu=>k182 hu p20
   let p22:=nn (fun hu=>k19 p15 hu p21)
   let p23:=fun hu=>k353 p22 hu
   let p24:=nn (fun hu=>k33 p14 p23 hu)
   let p25:=fun hu=>k351 hu a5
   let p26:=nn (fun hu=>k408 a0 p23 hu a4 p25)
   k101 p24 p26
  have k418:c 45 ≠ 2 → c 37 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 1 → c 22 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k410 a1 a0 hu a2 a4 a5)
   let p1:=nn (fun hu=>k74 hu a3 a0)
   let p2:=fun hu=>k339 hu p1
   let p3:=nn (fun hu=>k55 p2 hu a5)
   k299 p0 p3
  have k419:c 10 = 1 → c 20 ≠ 2 → c 36 ≠ 0 → c 39 ≠ 0 → c 29 ≠ 1 → c 2 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=fun hu=>k353 a0 hu
   let p2:=nn (fun hu=>k33 hu p1 a1)
   let p3:=nn (fun hu=>k415 p2 a5 a4 a3 hu a6)
   let p4:=fun hu=>k190 p3 hu
   let p5:=nn (fun hu=>k36 hu p0 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k171 p3 hu
   let p8:=nn (fun hu=>k56 a2 hu p7)
   let p9:=fun hu=>k119 hu p8
   k41 p6 p9 a6
  have k420:c 4 = 0 → c 29 ≠ 1 → c 22 = 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=fun hu=>k178 hu a2
   let p2:=fun hu=>k417 hu a0 a1 p1 a3 a4
   let p3:=nn (fun hu=>k5 p2 p1 hu)
   let p4:=fun hu=>k273 p3 hu
   let p5:=fun hu=>k11 a0 hu
   let p6:=fun hu=>k163 a2 hu
   let p7:=fun hu=>k351 hu a4
   let p8:=nn (fun hu=>k418 hu p4 p5 p6 a3 p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=fun hu=>k115 a0 hu
   let p11:=fun hu=>k416 hu a3 a4
   let p12:=nn (fun hu=>k79 p10 hu p11)
   let p13:=fun hu=>k91 hu p12
   let p14:=fun hu=>k372 hu a4
   let p15:=nn (fun hu=>k78 hu p13 p14)
   let p16:=fun hu=>k367 hu p15
   let p17:=fun hu=>k265 a0 hu
   let p18:=fun hu=>k332 hu a4
   let p19:=fun hu=>k419 hu p9 p16 p17 a1 p1 p18
   let p20:=fun hu=>k174 p3 hu
   let p21:=nn (fun hu=>k19 hu p19 p20)
   let p22:=fun hu=>k352 p21 hu
   let p23:=nn (fun hu=>k33 p22 hu p9)
   let p24:=fun hu=>k241 p23 hu
   let p25:=nn (fun hu=>k58 hu p24 p4)
   let p26:=fun hu=>k336 hu p25
   let p27:=nn (fun hu=>k55 p26 hu p7)
   let p28:=fun hu=>k299 hu p27
   let p29:=fun hu=>k295 hu p25
   let p30:=fun hu=>k247 hu a2
   let p31:=nn (fun hu=>k12 p29 p30 hu)
   let p32:=fun hu=>k152 p31 hu
   k25 p0 p28 p32
  have k421:c 2 = 0 → c 36 ≠ 0 → c 3 ≠ 1 → c 10 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a4)
   let p2:=fun hu=>k343 hu p1
   let p3:=fun hu=>k172 a0 hu
   let p4:=nn (fun hu=>k19 p3 a3 hu)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k36 hu p2 p5)
   let p7:=fun hu=>k188 hu p6
   let p8:=fun hu=>k119 p1 hu
   let p9:=nn (fun hu=>k56 a1 p8 hu)
   let p10:=fun hu=>k171 hu p9
   k8 p7 a2 p10
  have k422:c 36 ≠ 0 → c 3 ≠ 1 → c 37 ≠ 1 → c 10 ≠ 1 → c 15 ≠ 2 → c 2 ≠ 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k332 hu a7
   let p1:=fun hu=>k421 hu a0 a1 a3 p0
   let p2:=nn (fun hu=>k5 p1 a5 hu)
   let p3:=fun hu=>k273 p2 hu
   let p4:=nn (fun hu=>k58 hu a2 p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k351 hu a7
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k299 hu p7
   let p9:=nn (fun hu=>k25 hu p8 a4)
   let p10:=fun hu=>k153 p9 hu
   let p11:=fun hu=>k372 hu a7
   let p12:=nn (fun hu=>k78 p10 hu p11)
   let p13:=fun hu=>k91 p12 hu
   let p14:=nn (fun hu=>k79 hu p13 a6)
   let p15:=fun hu=>k191 hu p14
   let p16:=fun hu=>k368 hu p12
   let p17:=nn (fun hu=>k56 a0 p16 hu)
   let p18:=fun hu=>k171 hu p17
   k8 p15 a1 p18
  have k423:c 3 ≠ 1 → c 37 ≠ 1 → c 10 ≠ 1 → c 15 ≠ 2 → c 22 = 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k178 hu a4
   let p1:=nn (fun hu=>k422 hu a0 a1 a2 a3 p0 a5 a6)
   let p2:=fun hu=>k118 hu p1
   let p3:=fun hu=>k332 hu a6
   let p4:=nn (fun hu=>k41 p2 hu p3)
   let p5:=fun hu=>k343 hu p4
   let p6:=fun hu=>k169 hu p1
   let p7:=nn (fun hu=>k8 p6 a0 hu)
   let p8:=fun hu=>k190 p7 hu
   let p9:=nn (fun hu=>k36 hu p5 p8)
   let p10:=fun hu=>k180 hu p9
   let p11:=nn (fun hu=>k19 p10 a2 hu)
   let p12:=fun hu=>k174 hu p11
   let p13:=nn (fun hu=>k5 hu p0 p12)
   let p14:=fun hu=>k367 p1 hu
   let p15:=fun hu=>k372 hu a6
   let p16:=nn (fun hu=>k78 p14 hu p15)
   let p17:=fun hu=>k154 hu p16
   let p18:=nn (fun hu=>k25 hu p17 a3)
   let p19:=fun hu=>k150 hu p18
   let p20:=fun hu=>k247 hu a4
   let p21:=nn (fun hu=>k12 p19 p20 hu)
   let p22:=fun hu=>k297 p21 hu
   let p23:=nn (fun hu=>k58 hu a1 p22)
   k271 p13 p23
  have k424:c 37 ≠ 1 → c 10 ≠ 1 → c 15 ≠ 2 → c 39 ≠ 2 → c 29 ≠ 1 → c 22 = 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k423 hu a0 a1 a2 a5 a6 a7)
   let p1:=fun hu=>k192 p0 hu
   let p2:=nn (fun hu=>k79 hu p1 a6)
   let p3:=fun hu=>k90 hu p2
   let p4:=fun hu=>k372 hu a7
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k154 hu p5
   let p7:=nn (fun hu=>k25 hu p6 a2)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k247 hu a5
   let p10:=nn (fun hu=>k12 p8 p9 hu)
   let p11:=fun hu=>k207 p0 hu
   let p12:=nn (fun hu=>k62 hu p11 a3)
   let p13:=fun hu=>k301 hu p12
   let p14:=nn (fun hu=>k48 p13 a4 hu)
   let p15:=fun hu=>k234 hu p14
   let p16:=fun hu=>k332 hu a7
   let p17:=nn (fun hu=>k402 p0 hu a1 p15 p16)
   let p18:=fun hu=>k271 p17 hu
   let p19:=nn (fun hu=>k58 p18 a0 hu)
   k297 p10 p19
  have k425:c 10 ≠ 1 → c 20 ≠ 2 → c 15 ≠ 2 → c 39 ≠ 2 → c 29 ≠ 1 → c 22 = 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k178 hu a5
   let p1:=nn (fun hu=>k424 hu a0 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k241 hu p1
   let p3:=nn (fun hu=>k33 hu p2 a1)
   let p4:=fun hu=>k352 hu p3
   let p5:=nn (fun hu=>k19 p4 a0 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k5 hu p0 p6)
   let p8:=fun hu=>k337 hu p1
   let p9:=fun hu=>k351 hu a7
   let p10:=nn (fun hu=>k55 hu p8 p9)
   let p11:=fun hu=>k298 hu p10
   let p12:=nn (fun hu=>k25 p11 hu a2)
   let p13:=fun hu=>k154 p12 hu
   let p14:=fun hu=>k372 hu a7
   let p15:=nn (fun hu=>k78 hu p13 p14)
   let p16:=fun hu=>k367 hu p15
   let p17:=fun hu=>k332 hu a7
   let p18:=nn (fun hu=>k421 p7 p16 hu a0 p17)
   let p19:=fun hu=>k90 p15 hu
   let p20:=nn (fun hu=>k79 p19 hu a6)
   k192 p18 p20
  have k426:c 15 = 0 → c 37 ≠ 0 → c 5 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a3)
   let p2:=fun hu=>k337 p1 hu
   let p3:=fun hu=>k150 hu a0
   let p4:=nn (fun hu=>k12 p3 a2 hu)
   let p5:=fun hu=>k297 p4 hu
   k58 a1 p2 p5
  have k427:c 20 ≠ 2 → c 15 ≠ 2 → c 39 ≠ 2 → c 29 ≠ 1 → c 22 = 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k425 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k181 p0 hu
   let p2:=fun hu=>k113 p0 hu
   let p3:=fun hu=>k353 p0 hu
   let p4:=nn (fun hu=>k33 hu p3 a0)
   let p5:=fun hu=>k203 p4 hu
   let p6:=nn (fun hu=>k48 p5 a3 hu)
   let p7:=fun hu=>k234 hu p6
   let p8:=nn (fun hu=>k30 hu p2 p7)
   let p9:=fun hu=>k156 hu p8
   let p10:=fun hu=>k240 p4 hu
   let p11:=fun hu=>k247 hu a4
   let p12:=fun hu=>k351 hu a6
   let p13:=fun hu=>k426 hu p10 p11 p12
   let p14:=nn (fun hu=>k25 p13 hu a1)
   let p15:=fun hu=>k154 p14 hu
   let p16:=fun hu=>k372 hu a6
   let p17:=nn (fun hu=>k78 hu p15 p16)
   let p18:=fun hu=>k90 p17 hu
   let p19:=nn (fun hu=>k79 p18 hu a5)
   let p20:=fun hu=>k192 hu p19
   let p21:=nn (fun hu=>k8 p9 p20 hu)
   let p22:=fun hu=>k190 p21 hu
   let p23:=nn (fun hu=>k36 hu p1 p22)
   let p24:=fun hu=>k342 p23 hu
   let p25:=fun hu=>k367 hu p17
   let p26:=fun hu=>k171 p21 hu
   let p27:=nn (fun hu=>k56 p25 hu p26)
   let p28:=fun hu=>k119 hu p27
   let p29:=fun hu=>k332 hu a6
   k41 p24 p28 p29
  have k428:c 0 = 1 → c 22 = 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k420 hu p0 a1 a2 a3
   let p2:=fun hu=>k357 a0 hu
   let p3:=nn (fun hu=>k10 p1 p2 hu)
   let p4:=fun hu=>k293 p3 hu
   let p5:=fun hu=>k267 p3 hu
   let p6:=fun hu=>k416 hu a2 a3
   let p7:=nn (fun hu=>k427 hu p4 p5 p0 a1 p6 a3)
   let p8:=fun hu=>k205 p7 hu
   let p9:=nn (fun hu=>k48 hu p0 p8)
   let p10:=fun hu=>k301 p9 hu
   let p11:=nn (fun hu=>k62 p10 hu p5)
   let p12:=fun hu=>k207 hu p11
   let p13:=fun hu=>k232 hu p9
   let p14:=fun hu=>k163 a1 hu
   let p15:=fun hu=>k101 p7 hu
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k339 hu p16
   let p18:=fun hu=>k351 hu a3
   let p19:=nn (fun hu=>k55 p17 hu p18)
   let p20:=fun hu=>k337 p19 hu
   let p21:=nn (fun hu=>k423 p12 p20 hu p4 a1 p6 a3)
   let p22:=fun hu=>k113 p21 hu
   let p23:=nn (fun hu=>k30 p13 p22 hu)
   let p24:=fun hu=>k158 hu p23
   let p25:=nn (fun hu=>k8 hu p12 p24)
   let p26:=fun hu=>k299 hu p19
   let p27:=nn (fun hu=>k25 hu p26 p4)
   let p28:=fun hu=>k153 p27 hu
   let p29:=fun hu=>k372 hu a3
   let p30:=nn (fun hu=>k78 p28 hu p29)
   let p31:=fun hu=>k91 p30 hu
   let p32:=nn (fun hu=>k79 hu p31 p6)
   k191 p25 p32
  have k429:c 15 ≠ 2 → c 15 ≠ 1 → c 0 ≠ 1 → c 22 = 1 → c 50 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k25 hu a1 a0)
   let p1:=fun hu=>k150 hu p0
   let p2:=fun hu=>k247 hu a3
   let p3:=nn (fun hu=>k12 p1 p2 hu)
   let p4:=fun hu=>k217 hu p3
   let p5:=nn (fun hu=>k2 hu a2 p4)
   let p6:=fun hu=>k197 p5 hu
   let p7:=fun hu=>k351 hu a5
   let p8:=nn (fun hu=>k426 p0 hu p2 p7)
   let p9:=fun hu=>k240 hu p8
   let p10:=fun hu=>k309 p5 hu
   let p11:=fun hu=>k163 a3 hu
   let p12:=nn (fun hu=>k74 p10 p11 hu)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k33 p9 hu p13)
   let p15:=fun hu=>k204 p14 hu
   let p16:=nn (fun hu=>k48 p6 p15 hu)
   let p17:=fun hu=>k59 p8 hu
   let p18:=fun hu=>k353 hu p14
   let p19:=nn (fun hu=>k424 p17 p18 a0 hu p15 a3 a4 a5)
   k303 p16 p19
  have k430:c 15 ≠ 1 → c 22 = 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a1
   let p1:=fun hu=>k247 hu a1
   let p2:=fun hu=>k428 hu a1 a2 a3
   let p3:=fun hu=>k416 hu a2 a3
   let p4:=nn (fun hu=>k429 hu a0 p2 a1 p3 a3)
   let p5:=fun hu=>k152 hu p4
   let p6:=nn (fun hu=>k12 hu p1 p5)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k2 p7 p2 hu)
   let p9:=fun hu=>k311 p8 hu
   let p10:=fun hu=>k293 hu p4
   let p11:=fun hu=>k351 hu a3
   let p12:=nn (fun hu=>k409 a1 hu p9 a0 p10 p11)
   let p13:=fun hu=>k273 hu p12
   let p14:=nn (fun hu=>k5 hu p0 p13)
   let p15:=fun hu=>k183 p14 hu
   let p16:=fun hu=>k332 hu a3
   let p17:=nn (fun hu=>k41 p15 hu p16)
   let p18:=fun hu=>k343 hu p17
   let p19:=fun hu=>k172 p14 hu
   let p20:=fun hu=>k163 a1 hu
   let p21:=nn (fun hu=>k74 hu p20 p9)
   let p22:=fun hu=>k99 hu p21
   let p23:=fun hu=>k242 hu p12
   let p24:=nn (fun hu=>k33 p22 hu p23)
   let p25:=fun hu=>k353 hu p24
   let p26:=nn (fun hu=>k19 p19 p25 hu)
   let p27:=fun hu=>k182 p26 hu
   let p28:=nn (fun hu=>k36 hu p18 p27)
   let p29:=fun hu=>k188 hu p28
   let p30:=fun hu=>k204 p24 hu
   let p31:=fun hu=>k199 p8 hu
   let p32:=nn (fun hu=>k48 hu p30 p31)
   let p33:=fun hu=>k232 hu p32
   let p34:=fun hu=>k114 p26 hu
   let p35:=nn (fun hu=>k30 p33 hu p34)
   let p36:=fun hu=>k157 hu p35
   let p37:=fun hu=>k301 p32 hu
   let p38:=fun hu=>k417 p14 hu p30 p0 a2 a3
   let p39:=nn (fun hu=>k10 p38 hu p10)
   let p40:=fun hu=>k266 p39 hu
   let p41:=nn (fun hu=>k62 p37 p40 hu)
   let p42:=fun hu=>k208 hu p41
   k8 p29 p36 p42
  have k431:c 22 = 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k430 hu a0 a1 a2)
   let p1:=fun hu=>k299 p0 hu
   let p2:=fun hu=>k351 hu a2
   let p3:=nn (fun hu=>k55 hu p1 p2)
   let p4:=fun hu=>k339 p3 hu
   let p5:=fun hu=>k163 a0 hu
   let p6:=nn (fun hu=>k74 p4 p5 hu)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k27 p0 hu
   let p9:=fun hu=>k428 hu a0 a1 a2
   let p10:=fun hu=>k311 hu p6
   let p11:=nn (fun hu=>k2 hu p9 p10)
   let p12:=fun hu=>k356 p11 hu
   let p13:=fun hu=>k292 hu p0
   let p14:=nn (fun hu=>k10 p12 p13 hu)
   let p15:=fun hu=>k267 p14 hu
   let p16:=fun hu=>k416 hu a1 a2
   let p17:=nn (fun hu=>k427 p7 p8 p15 hu a0 p16 a2)
   let p18:=fun hu=>k204 hu p17
   let p19:=nn (fun hu=>k33 hu p18 p7)
   let p20:=fun hu=>k352 hu p19
   let p21:=fun hu=>k154 p0 hu
   let p22:=fun hu=>k372 hu a2
   let p23:=nn (fun hu=>k78 hu p21 p22)
   let p24:=fun hu=>k367 hu p23
   let p25:=fun hu=>k302 p17 hu
   let p26:=nn (fun hu=>k62 hu p25 p15)
   let p27:=fun hu=>k206 hu p26
   let p28:=fun hu=>k90 p23 hu
   let p29:=nn (fun hu=>k79 p28 hu p16)
   let p30:=fun hu=>k192 hu p29
   let p31:=nn (fun hu=>k8 p27 p30 hu)
   let p32:=fun hu=>k171 p31 hu
   let p33:=nn (fun hu=>k56 p24 hu p32)
   let p34:=fun hu=>k119 hu p33
   let p35:=fun hu=>k332 hu a2
   let p36:=nn (fun hu=>k41 hu p34 p35)
   let p37:=fun hu=>k342 hu p36
   let p38:=fun hu=>k190 p31 hu
   let p39:=nn (fun hu=>k36 p37 hu p38)
   let p40:=fun hu=>k181 hu p39
   let p41:=fun hu=>k183 hu p36
   let p42:=fun hu=>k178 hu a0
   let p43:=nn (fun hu=>k5 p41 p42 hu)
   let p44:=fun hu=>k174 p43 hu
   k19 p20 p40 p44
  have k432:c 29 = 1 → c 39 ≠ 2 → c 10 ≠ 2 → c 3 ≠ 1 → c 36 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a1)
   let p2:=fun hu=>k206 hu p1
   let p3:=nn (fun hu=>k8 p2 a3 hu)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k56 a4 hu p4)
   let p6:=fun hu=>k119 hu p5
   let p7:=nn (fun hu=>k41 hu p6 a5)
   let p8:=fun hu=>k342 hu p7
   let p9:=fun hu=>k233 hu a0
   let p10:=fun hu=>k158 p3 hu
   let p11:=nn (fun hu=>k30 hu p9 p10)
   let p12:=fun hu=>k112 hu p11
   let p13:=nn (fun hu=>k19 p12 hu a2)
   let p14:=fun hu=>k181 p13 hu
   let p15:=fun hu=>k190 p3 hu
   k36 p8 p14 p15
  have k433:c 0 = 0 → c 10 ≠ 2 → c 3 ≠ 1 → c 2 ≠ 1 → c 20 ≠ 1 → c 36 ≠ 0 → c 4 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k356 a0 hu
   let p2:=nn (fun hu=>k10 p1 a6 hu)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k432 hu p3 a1 a2 a5 a7
   let p5:=nn (fun hu=>k48 p0 p4 hu)
   let p6:=fun hu=>k205 hu p5
   let p7:=nn (fun hu=>k33 hu a4 p6)
   let p8:=fun hu=>k352 hu p7
   let p9:=nn (fun hu=>k19 p8 hu a1)
   let p10:=fun hu=>k181 p9 hu
   let p11:=fun hu=>k113 p9 hu
   let p12:=fun hu=>k234 hu p5
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k156 hu p13
   let p15:=nn (fun hu=>k8 p14 a2 hu)
   let p16:=fun hu=>k190 p15 hu
   let p17:=nn (fun hu=>k36 hu p10 p16)
   let p18:=fun hu=>k342 p17 hu
   let p19:=fun hu=>k171 p15 hu
   let p20:=nn (fun hu=>k56 a5 hu p19)
   let p21:=fun hu=>k119 hu p20
   k41 p18 p21 a7
  have k434:c 15 = 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 a0 hu
   let p1:=fun hu=>k351 hu a2
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k336 p2 hu
   let p4:=fun hu=>k431 hu a1 a2
   let p5:=nn (fun hu=>k37 hu p4 a1)
   let p6:=fun hu=>k246 hu p5
   let p7:=fun hu=>k151 hu a0
   let p8:=nn (fun hu=>k12 p6 p7 hu)
   let p9:=fun hu=>k297 p8 hu
   let p10:=nn (fun hu=>k58 p3 hu p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=fun hu=>k162 p5 hu
   let p13:=fun hu=>k177 hu p5
   let p14:=fun hu=>k272 hu p10
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k174 p15 hu
   let p17:=fun hu=>k154 a0 hu
   let p18:=fun hu=>k372 hu a2
   let p19:=nn (fun hu=>k78 hu p17 p18)
   let p20:=fun hu=>k90 p19 hu
   let p21:=fun hu=>k416 hu a1 a2
   let p22:=nn (fun hu=>k79 p20 hu p21)
   let p23:=fun hu=>k192 hu p22
   let p24:=fun hu=>k367 hu p19
   let p25:=fun hu=>k292 hu a0
   let p26:=fun hu=>k332 hu a2
   let p27:=fun hu=>k433 hu p16 p23 p14 p11 p24 p25 p26
   let p28:=fun hu=>k217 hu p8
   let p29:=nn (fun hu=>k2 p27 hu p28)
   let p30:=fun hu=>k310 p29 hu
   let p31:=nn (fun hu=>k74 p12 p30 hu)
   let p32:=fun hu=>k101 hu p31
   let p33:=nn (fun hu=>k33 hu p11 p32)
   let p34:=fun hu=>k352 hu p33
   let p35:=nn (fun hu=>k19 p34 hu p16)
   let p36:=fun hu=>k181 p35 hu
   let p37:=fun hu=>k113 p35 hu
   let p38:=fun hu=>k203 p33 hu
   let p39:=fun hu=>k198 p29 hu
   let p40:=nn (fun hu=>k48 p38 p39 hu)
   let p41:=fun hu=>k234 hu p40
   let p42:=nn (fun hu=>k30 hu p37 p41)
   let p43:=fun hu=>k156 hu p42
   let p44:=nn (fun hu=>k8 p43 p23 hu)
   let p45:=fun hu=>k190 p44 hu
   let p46:=nn (fun hu=>k36 hu p36 p45)
   let p47:=fun hu=>k342 p46 hu
   let p48:=fun hu=>k171 p44 hu
   let p49:=nn (fun hu=>k56 p24 hu p48)
   let p50:=fun hu=>k119 hu p49
   k41 p47 p50 p26
  have k435:c 37 ≠ 0 → c 37 ≠ 2 → c 15 ≠ 1 → c 5 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k58 a0 hu a1)
   let p1:=fun hu=>k296 hu p0
   let p2:=nn (fun hu=>k12 a3 p1 hu)
   let p3:=fun hu=>k426 hu a0 p1 a4
   let p4:=nn (fun hu=>k25 p3 a2 hu)
   k152 p2 p4
  have k436:c 10 = 1 → c 15 ≠ 1 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k5 a3 p0 hu)
   let p2:=fun hu=>k273 p1 hu
   let p3:=nn (fun hu=>k435 hu p2 a1 a2 a5)
   let p4:=fun hu=>k336 hu p3
   let p5:=nn (fun hu=>k55 p4 hu a5)
   let p6:=fun hu=>k340 p5 hu
   let p7:=fun hu=>k240 hu p3
   let p8:=fun hu=>k353 a0 hu
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k101 p9 hu
   k74 a4 p6 p10
  have k437:c 3 ≠ 1 → c 15 ≠ 2 → c 2 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu a3 a4
   let p1:=nn (fun hu=>k25 hu p0 a1)
   let p2:=fun hu=>k150 hu p1
   let p3:=fun hu=>k6 hu a2
   let p4:=fun hu=>k431 hu a3 a4
   let p5:=nn (fun hu=>k37 hu p4 a3)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k351 hu a4
   let p8:=fun hu=>k436 hu p0 p2 p3 p6 p7
   let p9:=fun hu=>k174 a2 hu
   let p10:=nn (fun hu=>k19 hu p8 p9)
   let p11:=fun hu=>k180 p10 hu
   let p12:=fun hu=>k273 a2 hu
   let p13:=nn (fun hu=>k435 hu p12 p0 p2 p7)
   let p14:=fun hu=>k59 p13 hu
   let p15:=fun hu=>k7 hu a2
   let p16:=fun hu=>k416 hu a3 a4
   let p17:=nn (fun hu=>k422 hu a0 p14 p8 a1 p15 p16 a4)
   let p18:=fun hu=>k118 hu p17
   let p19:=fun hu=>k185 a2 hu
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=fun hu=>k343 hu p20
   let p22:=fun hu=>k169 hu p17
   let p23:=nn (fun hu=>k8 p22 a0 hu)
   let p24:=fun hu=>k190 p23 hu
   k36 p11 p21 p24
  have k438:c 3 = 1 → c 45 = 2 → c 37 ≠ 2 → c 29 ≠ 1 → c 10 ≠ 1 → c 15 ≠ 1 → c 2 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k402 a0 a6 a4 hu a7)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k48 hu a3 p1)
   let p3:=nn (fun hu=>k399 p2 a2 a1 a5 hu)
   let p4:=fun hu=>k301 p2 hu
   let p5:=fun hu=>k207 a0 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   k267 p3 p6
  have k439:c 2 = 2 → c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu a2 a3
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k162 p1 hu
   let p4:=fun hu=>k273 a0 hu
   let p5:=fun hu=>k434 hu a2 a3
   let p6:=fun hu=>k351 hu a3
   let p7:=nn (fun hu=>k435 hu p4 p5 p2 p6)
   let p8:=fun hu=>k336 hu p7
   let p9:=nn (fun hu=>k55 p8 hu p6)
   let p10:=fun hu=>k340 p9 hu
   let p11:=nn (fun hu=>k74 p3 p10 hu)
   let p12:=fun hu=>k6 hu a0
   let p13:=fun hu=>k436 hu p5 p2 p12 p3 p6
   let p14:=fun hu=>k185 a0 hu
   let p15:=fun hu=>k438 hu p11 p4 a1 p13 p5 p12 p14
   let p16:=nn (fun hu=>k437 p15 hu a0 a2 a3)
   let p17:=fun hu=>k152 hu p16
   let p18:=nn (fun hu=>k12 p2 hu p17)
   let p19:=fun hu=>k216 hu p18
   let p20:=fun hu=>k311 hu p11
   let p21:=nn (fun hu=>k2 hu p19 p20)
   let p22:=fun hu=>k356 p21 hu
   let p23:=fun hu=>k293 hu p16
   let p24:=nn (fun hu=>k10 p22 hu p23)
   let p25:=fun hu=>k116 p24 hu
   let p26:=fun hu=>k416 hu a2 a3
   let p27:=nn (fun hu=>k79 hu p25 p26)
   let p28:=fun hu=>k90 hu p27
   let p29:=fun hu=>k372 hu a3
   let p30:=nn (fun hu=>k78 p28 hu p29)
   let p31:=fun hu=>k368 hu p30
   let p32:=fun hu=>k191 hu p27
   let p33:=nn (fun hu=>k8 p32 p15 hu)
   let p34:=fun hu=>k171 p33 hu
   let p35:=nn (fun hu=>k56 hu p31 p34)
   let p36:=fun hu=>k118 hu p35
   let p37:=fun hu=>k174 a0 hu
   let p38:=nn (fun hu=>k19 hu p13 p37)
   let p39:=fun hu=>k180 p38 hu
   let p40:=fun hu=>k190 p33 hu
   let p41:=nn (fun hu=>k36 p39 hu p40)
   let p42:=fun hu=>k343 p41 hu
   k41 p36 p42 p14
  have k440:c 37 ≠ 2 → c 3 ≠ 1 → c 15 = 2 → c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k431 hu a4 a5
   let p1:=nn (fun hu=>k37 hu p0 a4)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k439 hu a3 a4 a5
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=fun hu=>k184 p4 hu
   let p6:=fun hu=>k332 hu a5
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k27 hu a2
   let p10:=fun hu=>k246 hu p1
   let p11:=fun hu=>k293 hu a2
   let p12:=fun hu=>k300 a2 hu
   let p13:=nn (fun hu=>k410 a0 hu p9 p11 a4 p12)
   let p14:=fun hu=>k75 hu p13
   let p15:=fun hu=>k436 hu p9 p10 p2 p14 p12
   let p16:=fun hu=>k152 hu a2
   let p17:=fun hu=>k399 hu a0 p13 p9 p11
   let p18:=nn (fun hu=>k48 p17 a3 hu)
   let p19:=fun hu=>k303 p18 hu
   let p20:=fun hu=>k311 hu p13
   let p21:=fun hu=>k404 hu p15 p16 p3 p19 p20 p11 a4 p6
   let p22:=nn (fun hu=>k8 p21 a1 hu)
   let p23:=fun hu=>k171 p22 hu
   let p24:=nn (fun hu=>k56 p8 hu p23)
   let p25:=fun hu=>k368 p24 hu
   let p26:=fun hu=>k155 a2 hu
   let p27:=nn (fun hu=>k78 hu p25 p26)
   let p28:=nn (fun hu=>k12 p10 hu p16)
   let p29:=fun hu=>k216 hu p28
   let p30:=nn (fun hu=>k2 hu p29 p20)
   let p31:=fun hu=>k356 p30 hu
   let p32:=nn (fun hu=>k10 p31 hu p11)
   let p33:=fun hu=>k116 p32 hu
   let p34:=fun hu=>k416 hu a4 a5
   let p35:=nn (fun hu=>k79 hu p33 p34)
   k90 p27 p35
  have k441:c 0 ≠ 2 → c 3 ≠ 1 → c 15 = 2 → c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k431 hu a4 a5
   let p1:=nn (fun hu=>k37 hu p0 a4)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k439 hu a3 a4 a5
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=fun hu=>k184 p4 hu
   let p6:=fun hu=>k332 hu a5
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k27 hu a2
   let p10:=fun hu=>k246 hu p1
   let p11:=fun hu=>k162 p1 hu
   let p12:=fun hu=>k300 a2 hu
   let p13:=fun hu=>k436 hu p9 p10 p2 p11 p12
   let p14:=fun hu=>k152 hu a2
   let p15:=nn (fun hu=>k12 p10 hu p14)
   let p16:=fun hu=>k216 hu p15
   let p17:=nn (fun hu=>k2 hu p16 a0)
   let p18:=fun hu=>k197 p17 hu
   let p19:=nn (fun hu=>k48 p18 a3 hu)
   let p20:=fun hu=>k303 p19 hu
   let p21:=fun hu=>k293 hu a2
   let p22:=fun hu=>k404 hu p13 p14 p3 p20 a0 p21 a4 p6
   let p23:=nn (fun hu=>k8 p22 a1 hu)
   let p24:=fun hu=>k171 p23 hu
   let p25:=nn (fun hu=>k56 p8 hu p24)
   let p26:=fun hu=>k356 p17 hu
   let p27:=nn (fun hu=>k10 p26 hu p21)
   let p28:=fun hu=>k116 p27 hu
   let p29:=fun hu=>k416 hu a4 a5
   let p30:=nn (fun hu=>k79 hu p28 p29)
   let p31:=fun hu=>k90 hu p30
   let p32:=fun hu=>k155 a2 hu
   let p33:=nn (fun hu=>k78 p31 hu p32)
   k368 p25 p33
  have k442:c 3 ≠ 1 → c 15 = 2 → c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k441 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k199 p0 hu
   let p2:=nn (fun hu=>k48 hu a2 p1)
   let p3:=fun hu=>k203 hu p2
   let p4:=fun hu=>k431 hu a3 a4
   let p5:=nn (fun hu=>k37 hu p4 a3)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k311 p0 hu
   let p8:=nn (fun hu=>k74 p6 hu p7)
   let p9:=fun hu=>k100 hu p8
   let p10:=nn (fun hu=>k440 hu a0 a1 a2 a3 a4)
   let p11:=fun hu=>k242 hu p10
   k33 p3 p9 p11
  have k443:c 15 = 2 → c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu a2 a3
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k439 hu a1 a2 a3
   let p3:=nn (fun hu=>k442 hu a0 a1 a2 a3)
   let p4:=fun hu=>k177 hu p1
   let p5:=fun hu=>k27 hu a0
   let p6:=fun hu=>k246 hu p1
   let p7:=fun hu=>k162 p1 hu
   let p8:=fun hu=>k300 a0 hu
   let p9:=fun hu=>k436 hu p5 p6 p4 p7 p8
   let p10:=fun hu=>k332 hu a3
   let p11:=nn (fun hu=>k402 p3 p4 p9 hu p10)
   let p12:=fun hu=>k234 p11 hu
   let p13:=nn (fun hu=>k48 hu a1 p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k152 hu a0
   let p16:=nn (fun hu=>k12 p6 hu p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k2 p14 p17 hu)
   let p19:=fun hu=>k311 p18 hu
   let p20:=fun hu=>k9 p3 hu
   let p21:=nn (fun hu=>k411 p1 p2 hu p12 p19 p20 p10)
   let p22:=fun hu=>k293 hu a0
   let p23:=nn (fun hu=>k410 hu p19 p5 p22 a2 p8)
   k242 p21 p23
  have k444:c 29 ≠ 1 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k434 hu a1 a2
   let p1:=fun hu=>k443 hu a0 a1 a2
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k153 p2 hu
   let p4:=fun hu=>k372 hu a2
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k91 p5 hu
   let p7:=fun hu=>k416 hu a1 a2
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k431 hu a1 a2
   let p11:=nn (fun hu=>k37 hu p10 a1)
   let p12:=fun hu=>k177 hu p11
   let p13:=fun hu=>k439 hu a0 a1 a2
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k184 p14 hu
   let p16:=fun hu=>k332 hu a2
   let p17:=nn (fun hu=>k41 hu p15 p16)
   let p18:=fun hu=>k118 p17 hu
   let p19:=fun hu=>k368 hu p5
   let p20:=nn (fun hu=>k56 p18 p19 hu)
   let p21:=fun hu=>k171 hu p20
   let p22:=nn (fun hu=>k8 p9 hu p21)
   let p23:=fun hu=>k162 p11 hu
   let p24:=fun hu=>k298 p2 hu
   let p25:=fun hu=>k351 hu a2
   let p26:=nn (fun hu=>k55 p24 hu p25)
   let p27:=fun hu=>k340 p26 hu
   let p28:=nn (fun hu=>k74 p23 p27 hu)
   let p29:=fun hu=>k150 hu p2
   let p30:=fun hu=>k436 hu p0 p29 p12 p23 p25
   let p31:=nn (fun hu=>k438 p22 p28 hu a0 p30 p0 p12 p16)
   let p32:=nn (fun hu=>k402 p22 p12 p30 hu p16)
   let p33:=fun hu=>k234 p32 hu
   k398 p31 p33 p28 p21 a1 p16
  have k445:c 15 = 0 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k431 hu a1 a2
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k177 hu p1
   let p3:=nn (fun hu=>k444 hu a1 a2)
   let p4:=fun hu=>k204 hu p3
   let p5:=fun hu=>k162 p1 hu
   let p6:=fun hu=>k298 a0 hu
   let p7:=fun hu=>k351 hu a2
   let p8:=nn (fun hu=>k55 p6 hu p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=nn (fun hu=>k74 p5 p9 hu)
   let p11:=fun hu=>k101 hu p10
   let p12:=nn (fun hu=>k33 hu p4 p11)
   let p13:=fun hu=>k352 hu p12
   let p14:=fun hu=>k26 a0 hu
   let p15:=fun hu=>k150 hu a0
   let p16:=fun hu=>k436 hu p14 p15 p2 p5 p7
   let p17:=nn (fun hu=>k19 p13 p16 hu)
   let p18:=fun hu=>k174 hu p17
   let p19:=nn (fun hu=>k5 p2 hu p18)
   let p20:=fun hu=>k184 p19 hu
   let p21:=fun hu=>k332 hu a2
   let p22:=nn (fun hu=>k41 hu p20 p21)
   let p23:=fun hu=>k153 a0 hu
   let p24:=fun hu=>k372 hu a2
   let p25:=nn (fun hu=>k78 p23 hu p24)
   let p26:=fun hu=>k368 hu p25
   let p27:=fun hu=>k240 p12 hu
   let p28:=nn (fun hu=>k435 p27 hu p14 p15 p7)
   let p29:=nn (fun hu=>k397 p3 p28 p10 hu a1 p21)
   let p30:=fun hu=>k171 p29 hu
   let p31:=nn (fun hu=>k56 hu p26 p30)
   k118 p22 p31
  have k446:c 45 = 2 → c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k431 hu a1 a2
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k177 hu p1
   let p3:=nn (fun hu=>k444 hu a1 a2)
   let p4:=fun hu=>k204 hu p3
   let p5:=fun hu=>k101 hu a0
   let p6:=nn (fun hu=>k33 hu p4 p5)
   let p7:=fun hu=>k352 hu p6
   let p8:=fun hu=>k434 hu a1 a2
   let p9:=fun hu=>k246 hu p1
   let p10:=fun hu=>k75 hu a0
   let p11:=fun hu=>k341 hu a0
   let p12:=fun hu=>k436 hu p8 p9 p2 p10 p11
   let p13:=nn (fun hu=>k19 p7 p12 hu)
   let p14:=fun hu=>k174 hu p13
   let p15:=nn (fun hu=>k5 p2 hu p14)
   let p16:=fun hu=>k184 p15 hu
   let p17:=fun hu=>k332 hu a2
   let p18:=nn (fun hu=>k41 hu p16 p17)
   let p19:=fun hu=>k118 p18 hu
   let p20:=fun hu=>k198 hu p3
   let p21:=fun hu=>k311 hu a0
   let p22:=nn (fun hu=>k2 hu p20 p21)
   let p23:=fun hu=>k356 p22 hu
   let p24:=fun hu=>k445 hu a1 a2
   let p25:=nn (fun hu=>k25 p24 p8 hu)
   let p26:=fun hu=>k293 hu p25
   let p27:=nn (fun hu=>k10 p23 hu p26)
   let p28:=fun hu=>k116 p27 hu
   let p29:=fun hu=>k416 hu a1 a2
   let p30:=nn (fun hu=>k79 hu p28 p29)
   let p31:=fun hu=>k90 hu p30
   let p32:=fun hu=>k372 hu a2
   let p33:=nn (fun hu=>k78 p31 hu p32)
   let p34:=fun hu=>k368 hu p33
   let p35:=fun hu=>k240 p6 hu
   let p36:=nn (fun hu=>k435 p35 hu p8 p9 p11)
   let p37:=nn (fun hu=>k397 p3 p36 a0 hu a1 p17)
   let p38:=fun hu=>k171 p37 hu
   k56 p19 p34 p38
  have k447:c 22 ≠ 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k431 hu a0 a1
   let p1:=nn (fun hu=>k37 hu p0 a0)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k446 hu a0 a1
   let p4:=fun hu=>k434 hu a0 a1
   let p5:=fun hu=>k445 hu a0 a1
   let p6:=nn (fun hu=>k25 p5 p4 hu)
   let p7:=fun hu=>k293 hu p6
   let p8:=fun hu=>k351 hu a1
   let p9:=nn (fun hu=>k410 hu p3 p4 p7 a0 p8)
   let p10:=fun hu=>k273 hu p9
   let p11:=nn (fun hu=>k5 p2 hu p10)
   let p12:=fun hu=>k184 p11 hu
   let p13:=fun hu=>k332 hu a1
   let p14:=nn (fun hu=>k41 hu p12 p13)
   let p15:=fun hu=>k118 p14 hu
   let p16:=fun hu=>k242 hu p9
   let p17:=nn (fun hu=>k444 hu a0 a1)
   let p18:=fun hu=>k49 p17 hu
   let p19:=nn (fun hu=>k411 p1 p10 p16 p18 p3 hu p13)
   let p20:=fun hu=>k171 p19 hu
   let p21:=nn (fun hu=>k56 p15 hu p20)
   let p22:=fun hu=>k368 p21 hu
   let p23:=fun hu=>k372 hu a1
   let p24:=nn (fun hu=>k78 hu p22 p23)
   let p25:=fun hu=>k302 p17 hu
   let p26:=fun hu=>k208 p19 hu
   let p27:=nn (fun hu=>k62 hu p25 p26)
   let p28:=fun hu=>k265 hu p27
   let p29:=nn (fun hu=>k10 p28 hu p7)
   let p30:=fun hu=>k116 p29 hu
   let p31:=fun hu=>k416 hu a0 a1
   let p32:=nn (fun hu=>k79 hu p30 p31)
   k90 p24 p32
  have k448:c 4 = 2 → c 15 ≠ 0 → c 0 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 hu a0
   let p1:=nn (fun hu=>k2 hu a2 p0)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k293 a0 hu
   let p4:=nn (fun hu=>k25 a1 hu p3)
   let p5:=fun hu=>k151 hu p4
   k12 p2 p5 a3
  have k449:c 40 = 0 → c 7 ≠ 1 → c 30 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a3)
   let p2:=fun hu=>k103 hu p1
   let p3:=fun hu=>k327 hu a0
   let p4:=nn (fun hu=>k15 p3 a1 hu)
   let p5:=fun hu=>k228 p4 hu
   k50 a2 p2 p5
  have k450:c 42 ≠ 1 → c 42 ≠ 2 → c 34 ≠ 1 → c 30 ≠ 0 → c 8 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k68 hu a0 a1)
   let p1:=fun hu=>k312 hu p0
   let p2:=nn (fun hu=>k54 p1 a2 hu)
   let p3:=nn (fun hu=>k391 p2 a0 hu)
   let p4:=fun hu=>k29 hu p3
   let p5:=fun hu=>k270 p3 hu
   let p6:=fun hu=>k384 hu p4 p5
   let p7:=fun hu=>k449 hu p6 a3 a5
   let p8:=nn (fun hu=>k63 p7 hu p5)
   let p9:=fun hu=>k230 p8 hu
   let p10:=nn (fun hu=>k72 hu p9 a5)
   let p11:=fun hu=>k105 hu p10
   let p12:=fun hu=>k124 p0 hu
   let p13:=fun hu=>k307 p8 hu
   let p14:=nn (fun hu=>k76 p12 p13 hu)
   let p15:=fun hu=>k97 hu p14
   k16 p11 a4 p15
  have k451:c 46 ≠ 2 → c 33 ≠ 1 → c 46 ≠ 1 → c 34 ≠ 1 → c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k76 hu a2 a0)
   let p1:=fun hu=>k166 hu p0
   let p2:=fun hu=>k389 hu a0 a5 a6
   let p3:=nn (fun hu=>k70 p1 p2 hu)
   let p4:=fun hu=>k89 hu p3
   let p5:=nn (fun hu=>k53 hu a1 p4)
   let p6:=fun hu=>k318 hu p5
   let p7:=fun hu=>k290 hu p3
   let p8:=nn (fun hu=>k42 a7 hu p7)
   let p9:=fun hu=>k256 hu p8
   k18 p6 p9 a4
  have k452:c 53 = 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 hu a0
   let p1:=fun hu=>k254 hu a5
   let p2:=fun hu=>k396 hu p0 a1 a2 a3 a4 p1
   let p3:=fun hu=>k394 hu p0 a1 a2 a3 a4 p1
   let p4:=fun hu=>k393 hu p0 a1 a2 a3 a4 p1
   let p5:=fun hu=>k323 hu a0
   let p6:=nn (fun hu=>k81 hu p4 p5)
   let p7:=fun hu=>k141 hu p6
   let p8:=nn (fun hu=>k447 hu a5)
   let p9:=fun hu=>k335 p8 hu
   let p10:=nn (fun hu=>k450 hu p2 p3 p7 a1 p9)
   let p11:=fun hu=>k212 hu p10
   let p12:=fun hu=>k125 p10 hu
   let p13:=nn (fun hu=>k451 hu p11 p12 p3 p0 a1 a2 a3)
   let p14:=fun hu=>k97 hu p13
   let p15:=nn (fun hu=>k16 hu a1 p14)
   let p16:=fun hu=>k105 p15 hu
   let p17:=fun hu=>k316 hu p10
   let p18:=fun hu=>k308 hu p13
   let p19:=fun hu=>k384 hu p17 p18
   let p20:=fun hu=>k449 hu p19 p7 p9
   let p21:=nn (fun hu=>k63 p20 hu p18)
   let p22:=fun hu=>k230 p21 hu
   k72 p16 p22 p9
  have k453:c 53 = 0 → c 9 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k136 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a1)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k378 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k366 p5 hu
   k42 a2 p2 p6
  have k454:c 46 = 2 → c 16 ≠ 1 → c 30 ≠ 0 → c 8 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k97 hu a0
   let p1:=nn (fun hu=>k16 hu a3 p0)
   let p2:=fun hu=>k105 p1 hu
   let p3:=fun hu=>k308 hu a0
   let p4:=fun hu=>k384 hu a1 p3
   let p5:=fun hu=>k449 hu p4 a2 a4
   let p6:=nn (fun hu=>k63 p5 hu p3)
   let p7:=fun hu=>k230 p6 hu
   k72 p2 p7 a4
  have k455:c 9 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 26 ≠ 0 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k254 hu a5
   let p1:=fun hu=>k396 hu a0 a1 a2 a3 a4 p0
   let p2:=fun hu=>k394 hu a0 a1 a2 a3 a4 p0
   let p3:=fun hu=>k453 hu a0 a3
   let p4:=fun hu=>k452 hu a1 a2 a3 a4 a5
   let p5:=nn (fun hu=>k82 p3 hu p4)
   let p6:=fun hu=>k263 hu p5
   let p7:=fun hu=>k245 hu a5
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k121 p8 hu
   let p10:=nn (fun hu=>k447 hu a5)
   let p11:=fun hu=>k335 p10 hu
   let p12:=nn (fun hu=>k450 hu p1 p2 p9 a1 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k125 p12 hu
   let p15:=nn (fun hu=>k451 hu p13 p14 p2 a0 a1 a2 a3)
   let p16:=fun hu=>k316 hu p12
   k454 p15 p16 p9 a1 p11
  have k456:c 51 = 1 → c 19 ≠ 0 → c 41 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a3)
   let p2:=fun hu=>k127 hu p1
   let p3:=fun hu=>k148 hu a0
   let p4:=nn (fun hu=>k31 a1 p3 hu)
   let p5:=fun hu=>k161 p4 hu
   k66 p2 a2 p5
  have k457:c 42 = 1 → c 46 ≠ 2 → c 33 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k76 hu p0 a1)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k53 hu p3 a2)
   let p5:=fun hu=>k359 hu p4
   let p6:=fun hu=>k254 hu a6
   let p7:=fun hu=>k456 hu p5 a5 p6
   let p8:=nn (fun hu=>k80 hu p7 a3)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k245 hu a6
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k122 p11 hu
   let p13:=fun hu=>k263 p11 hu
   let p14:=nn (fun hu=>k82 hu p13 a4)
   let p15:=fun hu=>k321 hu p14
   let p16:=fun hu=>k382 hu
   let p17:=fun hu=>k278 hu p14
   let p18:=fun hu=>k378 hu
   let p19:=nn (fun hu=>k40 p17 p18 hu)
   let p20:=fun hu=>k165 hu p19
   let p21:=nn (fun hu=>k22 p16 hu p20)
   let p22:=fun hu=>k214 p21 hu
   let p23:=nn (fun hu=>k81 p15 p22 hu)
   let p24:=fun hu=>k143 hu p23
   let p25:=nn (fun hu=>k50 hu p12 p24)
   let p26:=fun hu=>k102 p25 hu
   let p27:=nn (fun hu=>k447 hu a6)
   let p28:=fun hu=>k335 p27 hu
   let p29:=nn (fun hu=>k72 p26 hu p28)
   let p30:=fun hu=>k230 hu p29
   let p31:=fun hu=>k226 hu p25
   let p32:=fun hu=>k374 hu
   let p33:=fun hu=>k284 hu p23
   let p34:=nn (fun hu=>k51 p32 hu p33)
   let p35:=fun hu=>k249 hu p34
   let p36:=nn (fun hu=>k15 p31 p35 hu)
   let p37:=fun hu=>k329 p36 hu
   k63 p2 p30 p37
  have k458:c 33 = 0 → c 42 ≠ 1 → c 51 ≠ 2 → c 53 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k359 hu a0
   let p1:=fun hu=>k254 hu a5
   let p2:=fun hu=>k456 hu p0 a4 p1
   let p3:=nn (fun hu=>k80 hu p2 a2)
   let p4:=fun hu=>k223 hu p3
   let p5:=fun hu=>k245 hu a5
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k122 p6 hu
   let p8:=fun hu=>k263 p6 hu
   let p9:=nn (fun hu=>k82 hu p8 a3)
   let p10:=fun hu=>k321 hu p9
   let p11:=fun hu=>k382 hu
   let p12:=fun hu=>k278 hu p9
   let p13:=fun hu=>k378 hu
   let p14:=nn (fun hu=>k40 p12 p13 hu)
   let p15:=fun hu=>k165 hu p14
   let p16:=nn (fun hu=>k22 p11 hu p15)
   let p17:=fun hu=>k214 p16 hu
   let p18:=nn (fun hu=>k81 p10 p17 hu)
   let p19:=fun hu=>k143 hu p18
   let p20:=nn (fun hu=>k50 hu p7 p19)
   let p21:=fun hu=>k102 p20 hu
   let p22:=nn (fun hu=>k447 hu a5)
   let p23:=fun hu=>k335 p22 hu
   let p24:=nn (fun hu=>k72 p21 hu p23)
   let p25:=fun hu=>k230 hu p24
   let p26:=fun hu=>k226 hu p20
   let p27:=fun hu=>k374 hu
   let p28:=fun hu=>k284 hu p18
   let p29:=nn (fun hu=>k51 p27 hu p28)
   let p30:=fun hu=>k249 hu p29
   let p31:=nn (fun hu=>k15 p26 p30 hu)
   let p32:=fun hu=>k329 p31 hu
   let p33:=nn (fun hu=>k63 hu p25 p32)
   let p34:=fun hu=>k268 hu p33
   let p35:=fun hu=>k380 hu
   let p36:=fun hu=>k140 p31 hu
   let p37:=nn (fun hu=>k20 p35 hu p36)
   let p38:=fun hu=>k186 p37 hu
   let p39:=fun hu=>k211 a0 hu
   let p40:=nn (fun hu=>k68 p39 a1 hu)
   let p41:=fun hu=>k317 hu p40
   k28 p34 p38 p41
  have k459:c 19 ≠ 0 → c 19 ≠ 1 → c 42 ≠ 1 → c 51 ≠ 2 → c 53 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k254 hu a6
   let p1:=fun hu=>k456 hu a0 a5 p0
   let p2:=nn (fun hu=>k80 hu p1 a3)
   let p3:=fun hu=>k223 hu p2
   let p4:=fun hu=>k245 hu a6
   let p5:=nn (fun hu=>k45 p3 hu p4)
   let p6:=fun hu=>k122 p5 hu
   let p7:=fun hu=>k263 p5 hu
   let p8:=nn (fun hu=>k82 hu p7 a4)
   let p9:=fun hu=>k321 hu p8
   let p10:=fun hu=>k382 hu
   let p11:=fun hu=>k278 hu p8
   let p12:=fun hu=>k378 hu
   let p13:=nn (fun hu=>k40 p11 p12 hu)
   let p14:=fun hu=>k165 hu p13
   let p15:=nn (fun hu=>k22 p10 hu p14)
   let p16:=fun hu=>k214 p15 hu
   let p17:=nn (fun hu=>k81 p9 p16 hu)
   let p18:=fun hu=>k143 hu p17
   let p19:=nn (fun hu=>k50 hu p6 p18)
   let p20:=fun hu=>k102 p19 hu
   let p21:=nn (fun hu=>k447 hu a6)
   let p22:=fun hu=>k335 p21 hu
   let p23:=nn (fun hu=>k72 p20 hu p22)
   let p24:=fun hu=>k230 hu p23
   let p25:=fun hu=>k226 hu p19
   let p26:=fun hu=>k374 hu
   let p27:=fun hu=>k284 hu p17
   let p28:=nn (fun hu=>k51 p26 hu p27)
   let p29:=fun hu=>k249 hu p28
   let p30:=nn (fun hu=>k15 p25 p29 hu)
   let p31:=fun hu=>k329 p30 hu
   let p32:=nn (fun hu=>k63 hu p24 p31)
   let p33:=fun hu=>k268 hu p32
   let p34:=fun hu=>k380 hu
   let p35:=fun hu=>k140 p30 hu
   let p36:=nn (fun hu=>k20 p34 hu p35)
   let p37:=fun hu=>k186 p36 hu
   let p38:=nn (fun hu=>k28 p33 p37 hu)
   let p39:=fun hu=>k317 p38 hu
   let p40:=nn (fun hu=>k68 hu a2 p39)
   let p41:=fun hu=>k312 hu p40
   let p42:=fun hu=>k379 hu
   let p43:=fun hu=>k346 p38 hu
   let p44:=nn (fun hu=>k47 p42 hu p43)
   let p45:=fun hu=>k175 p44 hu
   let p46:=nn (fun hu=>k31 a0 a1 hu)
   let p47:=fun hu=>k326 p46 hu
   k54 p41 p45 p47
  have k460:c 42 ≠ 1 → c 33 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 2 → c 8 ≠ 1 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k458 hu a0 a2 a3 a5 a6
   let p1:=nn (fun hu=>k53 p0 hu a1)
   let p2:=fun hu=>k360 hu p1
   let p3:=nn (fun hu=>k459 hu p2 a0 a2 a3 a5 a6)
   let p4:=fun hu=>k147 p3 hu
   let p5:=nn (fun hu=>k80 p4 hu a2)
   let p6:=fun hu=>k224 hu p5
   let p7:=fun hu=>k245 hu a6
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k324 p3 hu
   let p10:=fun hu=>k32 p3 hu
   let p11:=fun hu=>k383 hu p10 a5
   let p12:=nn (fun hu=>k54 p9 p11 hu)
   let p13:=fun hu=>k314 p12 hu
   let p14:=nn (fun hu=>k447 hu a6)
   let p15:=fun hu=>k335 p14 hu
   let p16:=nn (fun hu=>k450 a0 p13 p11 hu a4 p15)
   k121 p8 p16
  have k461:c 8 ≠ 1 → c 14 ≠ 0 → c 56 = 2 → c 26 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k455 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k320 p0 hu
   let p2:=fun hu=>k110 p0 hu
   let p3:=fun hu=>k452 hu a0 a1 a3 a4 a2
   let p4:=nn (fun hu=>k460 hu p1 p2 p3 a0 a4 a2)
   let p5:=fun hu=>k212 hu p4
   let p6:=nn (fun hu=>k53 hu p5 p1)
   let p7:=fun hu=>k87 p6 hu
   let p8:=fun hu=>k257 p0 hu
   let p9:=nn (fun hu=>k42 a3 hu p8)
   let p10:=fun hu=>k289 p9 hu
   let p11:=nn (fun hu=>k457 p4 hu p1 p2 p3 a4 a2)
   let p12:=fun hu=>k168 hu p11
   k70 p7 p10 p12
  have k462:c 54 = 2 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k201 hu a1
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k304 p2 hu
   let p4:=fun hu=>k277 hu a0
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k235 p5 hu
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k111 hu a0
   let p9:=nn (fun hu=>k52 hu p7 p8)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k274 hu p9
   let p12:=fun hu=>k377 hu
   let p13:=fun hu=>k238 hu a1
   let p14:=nn (fun hu=>k14 p12 hu p13)
   let p15:=fun hu=>k260 p14 hu
   let p16:=nn (fun hu=>k461 hu p10 a2 p11 p15)
   let p17:=fun hu=>k219 p16 hu
   let p18:=fun hu=>k196 hu a1
   k61 p6 p17 p18
  have k463:c 42 = 1 → c 51 ≠ 2 → c 33 ≠ 2 → c 9 ≠ 1 → c 46 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k457 a0 a4 a2 a1 hu a5 a6)
   let p4:=fun hu=>k138 hu p3
   k18 p2 a3 p4
  have k464:c 51 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 1 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k461 a2 hu a4 a1 a3)
   let p1:=fun hu=>k347 p0 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k52 p1 p2 hu)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k42 a1 hu p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k280 p0 hu
   let p8:=fun hu=>k289 p5 hu
   let p9:=nn (fun hu=>k70 p7 p8 hu)
   let p10:=fun hu=>k89 hu p9
   let p11:=fun hu=>k144 hu p0
   let p12:=nn (fun hu=>k16 p11 a2 hu)
   let p13:=fun hu=>k97 p12 hu
   let p14:=fun hu=>k463 hu a0 p10 p6 p13 a3 a4
   let p15:=nn (fun hu=>k460 p14 p10 a0 hu a2 a3 a4)
   let p16:=fun hu=>k138 hu p15
   let p17:=nn (fun hu=>k18 hu p6 p16)
   let p18:=fun hu=>k318 p17 hu
   let p19:=nn (fun hu=>k53 p18 hu p10)
   let p20:=fun hu=>k254 hu a4
   let p21:=nn (fun hu=>k395 p19 hu p16 a3 p20)
   let p22:=fun hu=>k324 p21 hu
   let p23:=fun hu=>k32 p21 hu
   let p24:=fun hu=>k383 hu p23 a3
   let p25:=nn (fun hu=>k54 p22 p24 hu)
   let p26:=fun hu=>k108 p17 hu
   let p27:=nn (fun hu=>k80 p26 hu a0)
   let p28:=fun hu=>k224 hu p27
   let p29:=fun hu=>k245 hu a4
   let p30:=nn (fun hu=>k45 hu p28 p29)
   let p31:=fun hu=>k121 p30 hu
   let p32:=nn (fun hu=>k447 hu a4)
   let p33:=fun hu=>k335 p32 hu
   let p34:=nn (fun hu=>k450 p14 hu p24 p31 a2 p33)
   k314 p25 p34
  have k465:c 26 ≠ 0 → c 8 ≠ 1 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k461 a1 hu a3 a0 a2)
   let p1:=fun hu=>k347 p0 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k52 p1 p2 hu)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k42 a0 hu p4)
   let p6:=fun hu=>k289 p5 hu
   let p7:=nn (fun hu=>k464 hu a0 a1 a2 a3)
   let p8:=fun hu=>k149 hu p7
   let p9:=fun hu=>k383 hu p8 a2
   let p10:=fun hu=>k110 hu p7
   let p11:=fun hu=>k390 hu p6 p9 p8 p10 a0
   let p12:=fun hu=>k144 hu p0
   let p13:=nn (fun hu=>k16 p12 a1 hu)
   let p14:=fun hu=>k97 p13 hu
   let p15:=nn (fun hu=>k76 p11 hu p14)
   let p16:=fun hu=>k125 hu p15
   let p17:=fun hu=>k256 hu p5
   let p18:=nn (fun hu=>k18 hu p17 p10)
   let p19:=fun hu=>k318 p18 hu
   let p20:=fun hu=>k280 p0 hu
   let p21:=nn (fun hu=>k70 p20 p6 hu)
   let p22:=fun hu=>k89 hu p21
   let p23:=nn (fun hu=>k53 p19 hu p22)
   let p24:=fun hu=>k254 hu a3
   let p25:=nn (fun hu=>k395 p23 hu p10 a2 p24)
   let p26:=fun hu=>k324 p25 hu
   let p27:=nn (fun hu=>k54 p26 p9 hu)
   let p28:=fun hu=>k314 p27 hu
   let p29:=nn (fun hu=>k447 hu a3)
   let p30:=fun hu=>k335 p29 hu
   let p31:=nn (fun hu=>k450 p16 p28 p9 hu a1 p30)
   let p32:=fun hu=>k141 p31 hu
   let p33:=fun hu=>k374 hu
   let p34:=fun hu=>k226 hu p31
   let p35:=nn (fun hu=>k391 p27 p16 hu)
   let p36:=fun hu=>k29 hu p35
   let p37:=fun hu=>k270 p35 hu
   let p38:=fun hu=>k384 hu p36 p37
   let p39:=nn (fun hu=>k15 p34 p38 hu)
   let p40:=fun hu=>k250 p39 hu
   let p41:=nn (fun hu=>k51 p33 hu p40)
   let p42:=fun hu=>k283 p41 hu
   let p43:=fun hu=>k453 hu p10 a0
   let p44:=fun hu=>k121 hu p31
   let p45:=fun hu=>k245 hu a3
   let p46:=nn (fun hu=>k45 p44 hu p45)
   let p47:=fun hu=>k263 p46 hu
   let p48:=nn (fun hu=>k82 p43 p47 hu)
   let p49:=fun hu=>k323 hu p48
   k81 p32 p42 p49
  have k466:c 46 = 1 → c 42 ≠ 2 → c 33 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k211 hu p1
   let p3:=fun hu=>k167 hu a0
   let p4:=nn (fun hu=>k70 a3 p3 hu)
   let p5:=fun hu=>k89 hu p4
   k53 p2 a2 p5
  have k467:c 46 = 2 → c 14 ≠ 2 → c 43 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 hu a0
   let p1:=nn (fun hu=>k16 hu a3 p0)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k168 hu a0
   let p4:=nn (fun hu=>k70 a2 hu p3)
   let p5:=fun hu=>k281 hu p4
   k23 p2 p5 a1
  have k468:c 53 = 0 → c 40 ≠ 0 → c 52 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k245 hu a3
   let p2:=nn (fun hu=>k45 p0 hu p1)
   let p3:=fun hu=>k122 p2 hu
   let p4:=fun hu=>k321 hu a0
   let p5:=nn (fun hu=>k81 p4 a2 hu)
   let p6:=fun hu=>k143 hu p5
   let p7:=nn (fun hu=>k50 hu p3 p6)
   let p8:=fun hu=>k102 p7 hu
   let p9:=nn (fun hu=>k447 hu a3)
   let p10:=fun hu=>k335 p9 hu
   let p11:=nn (fun hu=>k72 p8 hu p10)
   let p12:=fun hu=>k230 hu p11
   let p13:=fun hu=>k226 hu p7
   let p14:=fun hu=>k374 hu
   let p15:=fun hu=>k284 hu p5
   let p16:=nn (fun hu=>k51 p14 hu p15)
   let p17:=fun hu=>k249 hu p16
   let p18:=nn (fun hu=>k15 p13 p17 hu)
   let p19:=fun hu=>k329 p18 hu
   k63 a1 p12 p19
  have k469:c 9 ≠ 1 → c 8 ≠ 1 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k465 hu a1 a2 a3)
   let p1:=fun hu=>k255 hu p0
   let p2:=nn (fun hu=>k18 p1 a0 hu)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k110 p2 hu
   let p5:=fun hu=>k138 p2 hu
   let p6:=nn (fun hu=>k460 hu p3 p4 p5 a1 a2 a3)
   let p7:=nn (fun hu=>k463 p6 p4 p3 a0 hu a2 a3)
   let p8:=fun hu=>k274 p0 hu
   let p9:=fun hu=>k375 hu
   let p10:=nn (fun hu=>k52 p8 p9 hu)
   let p11:=fun hu=>k348 hu p10
   let p12:=fun hu=>k288 p0 hu
   k467 p7 p11 p12 a1
  have k470:c 8 ≠ 1 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k380 hu
   let p1:=nn (fun hu=>k469 hu a0 a1 a2)
   let p2:=fun hu=>k137 p1 hu
   let p3:=nn (fun hu=>k465 hu a0 a1 a2)
   let p4:=fun hu=>k365 hu p3
   let p5:=fun hu=>k378 hu
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k279 p6 hu
   let p8:=nn (fun hu=>k82 hu p2 p7)
   let p9:=fun hu=>k382 hu
   let p10:=fun hu=>k165 hu p6
   let p11:=nn (fun hu=>k22 p9 hu p10)
   let p12:=fun hu=>k214 p11 hu
   let p13:=nn (fun hu=>k468 p8 hu p12 a2)
   let p14:=fun hu=>k327 hu p13
   let p15:=fun hu=>k374 hu
   let p16:=fun hu=>k321 hu p8
   let p17:=nn (fun hu=>k81 p16 p12 hu)
   let p18:=fun hu=>k284 hu p17
   let p19:=nn (fun hu=>k51 p15 hu p18)
   let p20:=fun hu=>k249 hu p19
   let p21:=nn (fun hu=>k15 p14 p20 hu)
   let p22:=fun hu=>k140 p21 hu
   let p23:=nn (fun hu=>k20 p0 hu p22)
   let p24:=fun hu=>k268 hu p13
   let p25:=fun hu=>k306 p13 hu
   let p26:=fun hu=>k274 p3 hu
   let p27:=fun hu=>k375 hu
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k348 hu p28
   let p30:=fun hu=>k288 p3 hu
   let p31:=fun hu=>k467 hu p29 p30 a0
   let p32:=nn (fun hu=>k76 p25 hu p31)
   let p33:=fun hu=>k319 p1 hu
   let p34:=nn (fun hu=>k466 p32 hu p33 p30)
   let p35:=fun hu=>k317 hu p34
   let p36:=nn (fun hu=>k28 p24 hu p35)
   k186 p23 p36
  have k471:c 53 = 0 → c 40 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k382 hu
   let p1:=nn (fun hu=>k468 a0 a1 hu a2)
   let p2:=fun hu=>k214 hu p1
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k378 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k165 hu p5
   k22 p0 p2 p6
  have k472:c 33 = 0 → c 42 ≠ 1 → c 53 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k470 hu a3 a4)
   let p1:=fun hu=>k106 p0 hu
   let p2:=nn (fun hu=>k447 hu a4)
   let p3:=fun hu=>k335 p2 hu
   let p4:=nn (fun hu=>k72 hu p1 p3)
   let p5:=fun hu=>k229 hu p4
   let p6:=fun hu=>k471 hu p5 a4
   let p7:=fun hu=>k318 hu a0
   let p8:=nn (fun hu=>k458 a0 a1 hu a2 a3 a4)
   let p9:=fun hu=>k110 hu p8
   let p10:=nn (fun hu=>k18 p7 hu p9)
   let p11:=fun hu=>k137 p10 hu
   k82 p6 p11 a2
  have k473:c 51 = 2 → c 46 = 0 → c 43 ≠ 1 → c 26 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k383 hu p0 a4
   let p2:=fun hu=>k110 hu a0
   k390 a1 a2 p1 p0 p2 a3
  have k474:c 42 = 2 → c 51 ≠ 2 → c 33 ≠ 2 → c 53 ≠ 2 → c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k69 hu a0
   let p1:=fun hu=>k472 hu p0 a3 a4 a5
   let p2:=nn (fun hu=>k53 p1 hu a2)
   let p3:=fun hu=>k360 hu p2
   let p4:=nn (fun hu=>k459 hu p3 p0 a1 a3 a4 a5)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k32 p4 hu
   let p7:=fun hu=>k383 hu p6 a4
   let p8:=fun hu=>k314 hu a0
   k54 p5 p7 p8
  have k475:c 26 ≠ 0 → c 53 ≠ 2 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k238 hu a2
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k260 p2 hu
   let p4:=nn (fun hu=>k470 hu p3 a3)
   let p5:=fun hu=>k96 p4 hu
   let p6:=fun hu=>k145 p4 hu
   let p7:=fun hu=>k219 p4 hu
   let p8:=fun hu=>k196 hu a2
   let p9:=nn (fun hu=>k61 hu p7 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k381 hu
   let p12:=fun hu=>k462 hu a2 a3
   let p13:=nn (fun hu=>k84 p11 hu p12)
   let p14:=fun hu=>k276 hu p13
   let p15:=nn (fun hu=>k39 p10 p14 hu)
   let p16:=fun hu=>k364 hu p15
   let p17:=nn (fun hu=>k23 hu p6 p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k347 p17 hu
   let p20:=fun hu=>k375 hu
   let p21:=nn (fun hu=>k52 p19 p20 hu)
   let p22:=fun hu=>k275 hu p21
   let p23:=nn (fun hu=>k42 a0 hu p22)
   let p24:=fun hu=>k289 p23 hu
   let p25:=nn (fun hu=>k70 p18 p24 hu)
   let p26:=fun hu=>k168 p25 hu
   let p27:=nn (fun hu=>k76 hu p5 p26)
   let p28:=fun hu=>k124 hu p27
   let p29:=fun hu=>k473 hu p27 p24 a0 p3
   let p30:=fun hu=>k89 hu p25
   let p31:=fun hu=>k474 hu p29 p30 a1 p3 a3
   let p32:=nn (fun hu=>k68 p28 hu p31)
   k457 p32 p26 p30 p29 a1 p3 a3
  have k476:c 53 ≠ 2 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k238 hu a1
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k260 p2 hu
   let p4:=nn (fun hu=>k470 hu p3 a2)
   let p5:=fun hu=>k106 p4 hu
   let p6:=nn (fun hu=>k447 hu a2)
   let p7:=fun hu=>k335 p6 hu
   let p8:=nn (fun hu=>k72 hu p5 p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=fun hu=>k471 hu p9 a2
   let p11:=nn (fun hu=>k82 p10 hu a0)
   let p12:=fun hu=>k263 hu p11
   let p13:=fun hu=>k245 hu a2
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k223 p14 hu
   let p16:=nn (fun hu=>k475 hu a0 a1 a2)
   let p17:=fun hu=>k255 hu p16
   let p18:=fun hu=>k137 hu p11
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k110 p19 hu
   let p21:=nn (fun hu=>k80 p15 hu p20)
   let p22:=fun hu=>k135 hu a1
   let p23:=nn (fun hu=>k456 p21 hu p3 p22)
   let p24:=fun hu=>k359 p23 hu
   let p25:=fun hu=>k320 p19 hu
   let p26:=nn (fun hu=>k53 p24 hu p25)
   let p27:=fun hu=>k212 p26 hu
   let p28:=fun hu=>k474 hu p20 p25 a0 p3 a2
   let p29:=nn (fun hu=>k68 hu p27 p28)
   let p30:=fun hu=>k124 p29 hu
   let p31:=fun hu=>k96 p4 hu
   let p32:=fun hu=>k288 p16 hu
   let p33:=fun hu=>k88 p26 hu
   let p34:=nn (fun hu=>k70 p32 p33 hu)
   let p35:=fun hu=>k168 p34 hu
   k76 p30 p31 p35
  have k477:c 55 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k238 hu a0
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k260 p2 hu
   let p4:=nn (fun hu=>k470 hu p3 a1)
   let p5:=fun hu=>k96 p4 hu
   let p6:=fun hu=>k145 p4 hu
   let p7:=fun hu=>k219 p4 hu
   let p8:=fun hu=>k196 hu a0
   let p9:=nn (fun hu=>k61 hu p7 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k381 hu
   let p12:=fun hu=>k462 hu a0 a1
   let p13:=nn (fun hu=>k84 p11 hu p12)
   let p14:=fun hu=>k276 hu p13
   let p15:=nn (fun hu=>k39 p10 p14 hu)
   let p16:=fun hu=>k364 hu p15
   let p17:=nn (fun hu=>k23 hu p6 p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k378 hu
   let p20:=nn (fun hu=>k476 hu a0 a1)
   let p21:=fun hu=>k279 hu p20
   let p22:=nn (fun hu=>k40 hu p19 p21)
   let p23:=fun hu=>k365 p22 hu
   let p24:=fun hu=>k347 p17 hu
   let p25:=fun hu=>k375 hu
   let p26:=nn (fun hu=>k52 p24 p25 hu)
   let p27:=fun hu=>k275 hu p26
   let p28:=nn (fun hu=>k42 p23 hu p27)
   let p29:=fun hu=>k289 p28 hu
   let p30:=nn (fun hu=>k70 p18 p29 hu)
   let p31:=fun hu=>k168 p30 hu
   let p32:=nn (fun hu=>k76 hu p5 p31)
   let p33:=fun hu=>k256 hu p28
   let p34:=fun hu=>k138 hu p20
   let p35:=nn (fun hu=>k18 hu p33 p34)
   let p36:=fun hu=>k318 p35 hu
   let p37:=fun hu=>k89 hu p30
   let p38:=nn (fun hu=>k53 p36 hu p37)
   let p39:=fun hu=>k135 hu a0
   let p40:=nn (fun hu=>k395 p38 hu p34 p3 p39)
   let p41:=fun hu=>k32 p40 hu
   let p42:=fun hu=>k383 hu p41 p3
   k390 p32 p29 p42 p41 p34 p23
  have k478:c 41 ≠ 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k470 hu a0 a1)
   let p1:=fun hu=>k219 p0 hu
   let p2:=fun hu=>k287 hu a1
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k194 p3 hu
   let p5:=fun hu=>k477 hu a1
   let p6:=nn (fun hu=>k85 p4 hu p5)
   let p7:=fun hu=>k134 hu p6
   let p8:=fun hu=>k254 hu a1
   let p9:=nn (fun hu=>k77 hu p7 p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k377 hu
   let p12:=fun hu=>k237 hu p6
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k261 p13 hu
   k66 p10 a0 p14
  have k479:c 33 = 0 → c 9 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k478 hu a2)
   let p1:=fun hu=>k128 p0 hu
   let p2:=fun hu=>k254 hu a2
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k130 p3 hu
   let p5:=fun hu=>k318 hu a0
   let p6:=nn (fun hu=>k18 p5 hu a1)
   let p7:=fun hu=>k109 p6 hu
   let p8:=fun hu=>k359 hu a0
   let p9:=fun hu=>k160 hu p0
   let p10:=nn (fun hu=>k31 p8 p9 hu)
   let p11:=fun hu=>k149 p10 hu
   k80 p4 p7 p11
  have k480:c 46 = 0 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k478 hu a1)
   let p1:=fun hu=>k160 hu p0
   let p2:=fun hu=>k375 hu
   let p3:=fun hu=>k381 hu
   let p4:=fun hu=>k128 p0 hu
   let p5:=fun hu=>k254 hu a1
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k477 hu a1
   let p9:=nn (fun hu=>k85 p7 hu p8)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k287 hu a1
   let p12:=nn (fun hu=>k61 hu p10 p11)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k373 hu
   let p15:=fun hu=>k200 hu p9
   let p16:=nn (fun hu=>k21 p14 p15 hu)
   let p17:=fun hu=>k305 p16 hu
   let p18:=nn (fun hu=>k39 p13 hu p17)
   let p19:=fun hu=>k276 p18 hu
   let p20:=nn (fun hu=>k84 p3 p19 hu)
   let p21:=fun hu=>k111 hu p20
   let p22:=nn (fun hu=>k52 hu p2 p21)
   let p23:=fun hu=>k274 hu p22
   let p24:=fun hu=>k166 hu a0
   let p25:=fun hu=>k347 hu p22
   let p26:=fun hu=>k363 hu p18
   let p27:=nn (fun hu=>k23 p25 p26 hu)
   let p28:=fun hu=>k282 p27 hu
   let p29:=nn (fun hu=>k70 p24 hu p28)
   let p30:=fun hu=>k289 hu p29
   let p31:=nn (fun hu=>k42 p23 p30 hu)
   let p32:=fun hu=>k257 hu p31
   let p33:=fun hu=>k479 hu p32 a1
   let p34:=fun hu=>k88 hu p29
   let p35:=nn (fun hu=>k53 p33 p34 hu)
   let p36:=fun hu=>k361 hu p35
   let p37:=nn (fun hu=>k31 hu p1 p36)
   let p38:=fun hu=>k324 p37 hu
   let p39:=fun hu=>k124 hu a0
   let p40:=fun hu=>k213 p35 hu
   let p41:=nn (fun hu=>k68 p39 hu p40)
   let p42:=fun hu=>k313 hu p41
   let p43:=fun hu=>k376 hu
   let p44:=fun hu=>k258 hu p0
   let p45:=nn (fun hu=>k4 p43 p44 hu)
   let p46:=fun hu=>k222 p45 hu
   k54 p38 p42 p46
  have k481:c 34 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=fun hu=>k480 hu a1
   let p2:=nn (fun hu=>k478 hu a1)
   let p3:=fun hu=>k128 p2 hu
   let p4:=fun hu=>k254 hu a1
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=fun hu=>k477 hu a1
   let p8:=nn (fun hu=>k85 p6 hu p7)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k287 hu a1
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k218 hu p11
   let p13:=fun hu=>k375 hu
   let p14:=fun hu=>k381 hu
   let p15:=fun hu=>k235 hu p11
   let p16:=fun hu=>k373 hu
   let p17:=fun hu=>k200 hu p8
   let p18:=nn (fun hu=>k21 p16 p17 hu)
   let p19:=fun hu=>k305 p18 hu
   let p20:=nn (fun hu=>k39 p15 hu p19)
   let p21:=fun hu=>k276 p20 hu
   let p22:=nn (fun hu=>k84 p14 p21 hu)
   let p23:=fun hu=>k111 hu p22
   let p24:=nn (fun hu=>k52 hu p13 p23)
   let p25:=fun hu=>k347 hu p24
   let p26:=fun hu=>k363 hu p20
   let p27:=nn (fun hu=>k23 p25 p26 hu)
   let p28:=fun hu=>k146 hu p27
   let p29:=nn (fun hu=>k16 p12 hu p28)
   let p30:=fun hu=>k96 p29 hu
   let p31:=nn (fun hu=>k76 p1 p30 hu)
   let p32:=fun hu=>k126 hu p31
   let p33:=nn (fun hu=>k68 hu p0 p32)
   let p34:=fun hu=>k315 hu p33
   let p35:=fun hu=>k106 p29 hu
   let p36:=nn (fun hu=>k447 hu a1)
   let p37:=fun hu=>k335 p36 hu
   let p38:=nn (fun hu=>k72 hu p35 p37)
   let p39:=fun hu=>k229 hu p38
   let p40:=fun hu=>k308 hu p31
   let p41:=nn (fun hu=>k63 p39 hu p40)
   let p42:=fun hu=>k269 hu p41
   let p43:=fun hu=>k379 hu
   let p44:=fun hu=>k175 hu a0
   let p45:=nn (fun hu=>k47 p43 p44 hu)
   let p46:=fun hu=>k346 hu p45
   k28 p34 p42 p46
  have k482:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k381 hu
   let p2:=nn (fun hu=>k478 hu a0)
   let p3:=fun hu=>k128 p2 hu
   let p4:=fun hu=>k254 hu a0
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=fun hu=>k477 hu a0
   let p8:=nn (fun hu=>k85 p6 hu p7)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k287 hu a0
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k373 hu
   let p14:=fun hu=>k200 hu p8
   let p15:=nn (fun hu=>k21 p13 p14 hu)
   let p16:=fun hu=>k305 p15 hu
   let p17:=nn (fun hu=>k39 p12 hu p16)
   let p18:=fun hu=>k276 p17 hu
   let p19:=nn (fun hu=>k84 p1 p18 hu)
   let p20:=fun hu=>k111 hu p19
   let p21:=nn (fun hu=>k52 hu p0 p20)
   let p22:=fun hu=>k274 hu p21
   let p23:=fun hu=>k481 hu a0
   let p24:=fun hu=>k376 hu
   let p25:=fun hu=>k258 hu p2
   let p26:=nn (fun hu=>k4 p24 p25 hu)
   let p27:=fun hu=>k222 p26 hu
   let p28:=nn (fun hu=>k54 hu p23 p27)
   let p29:=fun hu=>k312 p28 hu
   let p30:=fun hu=>k480 hu a0
   let p31:=fun hu=>k218 hu p11
   let p32:=fun hu=>k347 hu p21
   let p33:=fun hu=>k363 hu p17
   let p34:=nn (fun hu=>k23 p32 p33 hu)
   let p35:=fun hu=>k146 hu p34
   let p36:=nn (fun hu=>k16 p31 hu p35)
   let p37:=fun hu=>k96 p36 hu
   let p38:=nn (fun hu=>k76 p30 p37 hu)
   let p39:=fun hu=>k126 hu p38
   let p40:=nn (fun hu=>k68 p29 hu p39)
   let p41:=fun hu=>k212 hu p40
   let p42:=fun hu=>k324 hu p28
   let p43:=fun hu=>k160 hu p2
   let p44:=nn (fun hu=>k31 p42 p43 hu)
   let p45:=fun hu=>k361 p44 hu
   let p46:=nn (fun hu=>k53 hu p41 p45)
   let p47:=fun hu=>k87 p46 hu
   let p48:=fun hu=>k282 p34 hu
   let p49:=nn (fun hu=>k70 p47 hu p48)
   let p50:=fun hu=>k289 hu p49
   let p51:=nn (fun hu=>k479 p46 hu a0)
   let p52:=fun hu=>k257 p51 hu
   k42 p22 p50 p52
  have k483:c 46 = 2 → c 41 ≠ 2 → c 26 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 hu a0
   let p1:=nn (fun hu=>k70 a3 hu p0)
   let p2:=fun hu=>k289 hu p1
   let p3:=nn (fun hu=>k42 hu p2 a2)
   let p4:=fun hu=>k274 p3 hu
   let p5:=fun hu=>k375 hu
   let p6:=nn (fun hu=>k52 p4 p5 hu)
   let p7:=fun hu=>k348 hu p6
   let p8:=nn (fun hu=>k467 a0 p7 a3 hu)
   let p9:=fun hu=>k219 p8 hu
   let p10:=fun hu=>k281 hu p1
   let p11:=nn (fun hu=>k23 hu p10 p7)
   let p12:=fun hu=>k362 p11 hu
   let p13:=fun hu=>k381 hu
   let p14:=fun hu=>k111 p6 hu
   let p15:=nn (fun hu=>k84 p13 hu p14)
   let p16:=fun hu=>k276 hu p15
   let p17:=nn (fun hu=>k39 p12 p16 hu)
   let p18:=fun hu=>k236 p17 hu
   let p19:=nn (fun hu=>k61 hu p9 p18)
   let p20:=fun hu=>k285 p19 hu
   let p21:=fun hu=>k482 hu
   let p22:=nn (fun hu=>k86 p20 hu p21)
   let p23:=fun hu=>k253 hu p22
   let p24:=fun hu=>k194 p19 hu
   let p25:=fun hu=>k373 hu
   let p26:=fun hu=>k305 hu p17
   let p27:=nn (fun hu=>k21 p25 hu p26)
   let p28:=fun hu=>k200 p27 hu
   let p29:=nn (fun hu=>k85 p24 p28 hu)
   let p30:=fun hu=>k135 hu p29
   let p31:=nn (fun hu=>k77 hu p23 p30)
   let p32:=fun hu=>k127 hu p31
   let p33:=fun hu=>k377 hu
   let p34:=fun hu=>k238 hu p29
   let p35:=nn (fun hu=>k14 p33 hu p34)
   let p36:=fun hu=>k260 p35 hu
   k66 p32 p36 a1
  have k484:c 15 = 2 → c 29 = 1 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 hu a3
   let p1:=fun hu=>k155 a0 hu
   let p2:=nn (fun hu=>k78 p0 hu p1)
   let p3:=fun hu=>k368 hu p2
   let p4:=fun hu=>k330 hu a3
   let p5:=fun hu=>k349 hu a3
   let p6:=fun hu=>k300 a0 hu
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k337 p7 hu
   let p9:=fun hu=>k340 p7 hu
   let p10:=fun hu=>k164 a2 hu
   let p11:=nn (fun hu=>k74 hu p9 p10)
   let p12:=fun hu=>k99 hu p11
   let p13:=fun hu=>k204 hu a1
   let p14:=nn (fun hu=>k33 p12 p13 hu)
   let p15:=fun hu=>k242 p14 hu
   let p16:=nn (fun hu=>k58 hu p8 p15)
   let p17:=fun hu=>k271 hu p16
   let p18:=fun hu=>k179 hu a2
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k184 p19 hu
   let p21:=nn (fun hu=>k41 p4 p20 hu)
   let p22:=fun hu=>k120 p21 hu
   let p23:=nn (fun hu=>k56 hu p3 p22)
   let p24:=fun hu=>k169 hu p23
   let p25:=fun hu=>k173 p19 hu
   let p26:=fun hu=>k354 hu p14
   let p27:=nn (fun hu=>k19 hu p25 p26)
   let p28:=fun hu=>k180 p27 hu
   let p29:=fun hu=>k344 hu p21
   let p30:=nn (fun hu=>k36 p28 hu p29)
   let p31:=fun hu=>k189 hu p30
   let p32:=fun hu=>k112 p27 hu
   let p33:=fun hu=>k233 hu a1
   let p34:=nn (fun hu=>k30 p32 p33 hu)
   let p35:=fun hu=>k158 hu p34
   k8 p24 p31 p35
  have k485:c 37 = 0 → c 50 ≠ 1 → c 29 = 1 → c 2 ≠ 2 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k370 hu a4
   let p1:=fun hu=>k271 hu a0
   let p2:=nn (fun hu=>k5 p1 hu a3)
   let p3:=fun hu=>k173 p2 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=fun hu=>k204 hu a2
   let p6:=nn (fun hu=>k33 p4 p5 hu)
   let p7:=fun hu=>k354 hu p6
   let p8:=nn (fun hu=>k19 hu p3 p7)
   let p9:=fun hu=>k180 p8 hu
   let p10:=fun hu=>k330 hu a4
   let p11:=fun hu=>k184 p2 hu
   let p12:=nn (fun hu=>k41 p10 p11 hu)
   let p13:=fun hu=>k344 hu p12
   let p14:=nn (fun hu=>k36 p9 hu p13)
   let p15:=fun hu=>k189 hu p14
   let p16:=fun hu=>k112 p8 hu
   let p17:=fun hu=>k233 hu a2
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k158 hu p18
   let p20:=nn (fun hu=>k8 hu p15 p19)
   let p21:=fun hu=>k169 p20 hu
   let p22:=fun hu=>k120 p12 hu
   let p23:=nn (fun hu=>k56 p21 hu p22)
   let p24:=fun hu=>k368 p23 hu
   let p25:=fun hu=>k191 p20 hu
   let p26:=nn (fun hu=>k79 p25 a1 hu)
   let p27:=fun hu=>k92 hu p26
   k78 p0 p24 p27
  have k486:c 37 = 2 → c 20 ≠ 1 → c 45 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k33 hu a1 p0)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k338 hu a0
   let p4:=nn (fun hu=>k55 a3 hu p3)
   let p5:=fun hu=>k340 p4 hu
   k74 p2 p5 a2
  have k487:c 20 = 0 → c 4 ≠ 2 → c 37 ≠ 2 → c 15 ≠ 2 → c 39 ≠ 1 → c 18 ≠ 1 → c 5 ≠ 2 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k58 p0 hu a2)
   let p2:=fun hu=>k296 hu p1
   let p3:=nn (fun hu=>k12 hu p2 a6)
   let p4:=fun hu=>k150 p3 hu
   let p5:=nn (fun hu=>k25 p4 hu a3)
   let p6:=fun hu=>k292 hu p5
   let p7:=nn (fun hu=>k10 hu p6 a1)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k370 hu a7
   let p10:=fun hu=>k154 p5 hu
   let p11:=nn (fun hu=>k78 p9 p10 hu)
   let p12:=fun hu=>k92 p11 hu
   let p13:=nn (fun hu=>k79 p8 hu p12)
   let p14:=fun hu=>k192 hu p13
   let p15:=fun hu=>k265 p7 hu
   let p16:=nn (fun hu=>k62 p15 a4 hu)
   let p17:=fun hu=>k208 hu p16
   let p18:=nn (fun hu=>k8 hu p14 p17)
   let p19:=fun hu=>k188 p18 hu
   let p20:=fun hu=>k352 hu a0
   let p21:=fun hu=>k156 p18 hu
   let p22:=nn (fun hu=>k30 p21 a5 hu)
   let p23:=fun hu=>k114 hu p22
   let p24:=nn (fun hu=>k19 p20 hu p23)
   let p25:=fun hu=>k181 p24 hu
   let p26:=fun hu=>k330 hu a7
   let p27:=fun hu=>k169 p18 hu
   let p28:=fun hu=>k369 hu p11
   let p29:=nn (fun hu=>k56 p27 hu p28)
   let p30:=fun hu=>k119 hu p29
   let p31:=nn (fun hu=>k41 p26 p30 hu)
   let p32:=fun hu=>k344 hu p31
   k36 p19 p25 p32
  have k488:c 37 = 1 → c 4 ≠ 2 → c 29 = 1 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k330 hu a4
   let p1:=fun hu=>k296 hu a0
   let p2:=fun hu=>k248 hu a3
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k150 p3 hu
   let p5:=fun hu=>k484 hu a2 a3 a4
   let p6:=nn (fun hu=>k25 p4 hu p5)
   let p7:=fun hu=>k292 hu p6
   let p8:=nn (fun hu=>k10 hu p7 a1)
   let p9:=fun hu=>k115 p8 hu
   let p10:=fun hu=>k370 hu a4
   let p11:=fun hu=>k154 p6 hu
   let p12:=nn (fun hu=>k78 p10 p11 hu)
   let p13:=fun hu=>k92 p12 hu
   let p14:=nn (fun hu=>k79 p9 hu p13)
   let p15:=fun hu=>k192 hu p14
   let p16:=fun hu=>k265 p8 hu
   let p17:=fun hu=>k302 a2 hu
   let p18:=nn (fun hu=>k62 p16 p17 hu)
   let p19:=fun hu=>k208 hu p18
   let p20:=nn (fun hu=>k8 hu p15 p19)
   let p21:=fun hu=>k169 p20 hu
   let p22:=fun hu=>k369 hu p12
   let p23:=nn (fun hu=>k56 p21 hu p22)
   let p24:=fun hu=>k119 hu p23
   let p25:=fun hu=>k188 p20 hu
   let p26:=fun hu=>k272 hu a0
   let p27:=fun hu=>k179 hu a3
   let p28:=nn (fun hu=>k5 hu p26 p27)
   let p29:=fun hu=>k172 p28 hu
   let p30:=fun hu=>k60 a0 hu
   let p31:=fun hu=>k233 hu a2
   let p32:=fun hu=>k487 hu a1 p30 p5 p17 p31 p2 a4
   let p33:=fun hu=>k204 hu a2
   let p34:=nn (fun hu=>k33 p32 p33 hu)
   let p35:=fun hu=>k354 hu p34
   let p36:=nn (fun hu=>k19 p29 hu p35)
   let p37:=fun hu=>k181 p36 hu
   let p38:=nn (fun hu=>k36 p25 p37 hu)
   let p39:=fun hu=>k344 p38 hu
   k41 p0 p24 p39
  have k489:c 4 ≠ 2 → c 29 = 1 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k488 hu a0 a1 a2 a3
   let p1:=fun hu=>k204 hu a1
   let p2:=fun hu=>k164 a2 hu
   let p3:=fun hu=>k349 hu a3
   let p4:=fun hu=>k486 hu p1 p2 p3
   let p5:=nn (fun hu=>k58 hu p0 p4)
   let p6:=fun hu=>k179 hu a2
   let p7:=nn (fun hu=>k485 p5 hu a1 p6 a3)
   let p8:=fun hu=>k116 hu p7
   let p9:=nn (fun hu=>k10 hu p8 a0)
   let p10:=fun hu=>k295 hu p5
   let p11:=fun hu=>k248 hu a2
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=fun hu=>k484 hu a1 a2 a3
   let p15:=nn (fun hu=>k25 hu p13 p14)
   k291 p9 p15
  have k490:c 29 = 1 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k489 hu a0 a1 a2)
   let p1:=fun hu=>k198 hu a0
   let p2:=fun hu=>k248 hu a1
   let p3:=nn (fun hu=>k448 p0 hu p1 p2)
   let p4:=fun hu=>k150 hu p3
   let p5:=nn (fun hu=>k12 p4 hu p2)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k204 hu a0
   let p8:=fun hu=>k164 a1 hu
   let p9:=fun hu=>k349 hu a2
   let p10:=fun hu=>k486 hu p7 p8 p9
   let p11:=nn (fun hu=>k58 hu p6 p10)
   let p12:=fun hu=>k271 hu p11
   let p13:=fun hu=>k179 hu a1
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k173 p14 hu
   let p16:=fun hu=>k240 hu p11
   let p17:=nn (fun hu=>k33 p16 p7 hu)
   let p18:=fun hu=>k354 hu p17
   let p19:=nn (fun hu=>k19 hu p15 p18)
   let p20:=fun hu=>k112 p19 hu
   let p21:=fun hu=>k233 hu a0
   let p22:=fun hu=>k302 a0 hu
   let p23:=fun hu=>k267 p0 hu
   let p24:=nn (fun hu=>k62 hu p22 p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=nn (fun hu=>k485 p11 hu a0 p13 a2)
   let p27:=fun hu=>k192 hu p26
   let p28:=nn (fun hu=>k8 p25 p27 hu)
   let p29:=fun hu=>k158 p28 hu
   k30 p20 p21 p29
  have k491:c 0 = 0 → c 20 ≠ 0 → c 29 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a3)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k197 a0 hu
   let p4:=nn (fun hu=>k48 p3 a2 hu)
   let p5:=fun hu=>k205 hu p4
   k33 a1 p2 p5
  have k492:c 50 = 1 → c 4 ≠ 2 → c 15 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a1)
   let p2:=fun hu=>k291 p1 hu
   let p3:=fun hu=>k91 hu a0
   let p4:=nn (fun hu=>k78 a3 p3 hu)
   let p5:=fun hu=>k155 hu p4
   k25 p2 a2 p5
  have k493:c 3 = 1 → c 18 ≠ 0 → c 21 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k157 a0 hu
   let p4:=nn (fun hu=>k30 a1 p3 hu)
   let p5:=fun hu=>k114 hu p4
   k19 p2 a3 p5
  have k494:c 3 = 2 → c 50 ≠ 1 → c 39 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k79 hu a1 p0)
   let p2:=fun hu=>k115 hu p1
   let p3:=fun hu=>k208 a0 hu
   let p4:=nn (fun hu=>k62 a2 hu p3)
   let p5:=fun hu=>k266 hu p4
   k10 p2 p5 a3
  have k495:c 37 = 0 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 hu a2
   let p1:=fun hu=>k490 hu a1 a2
   let p2:=fun hu=>k240 hu a0
   let p3:=fun hu=>k164 a1 hu
   let p4:=fun hu=>k491 hu p2 p1 p3
   let p5:=fun hu=>k295 hu a0
   let p6:=fun hu=>k248 hu a1
   let p7:=nn (fun hu=>k12 p5 hu p6)
   let p8:=fun hu=>k216 hu p7
   let p9:=nn (fun hu=>k2 p4 p8 hu)
   let p10:=fun hu=>k199 p9 hu
   let p11:=nn (fun hu=>k48 hu p1 p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=fun hu=>k330 hu a2
   let p14:=fun hu=>k271 hu a0
   let p15:=fun hu=>k179 hu a1
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k184 p16 hu
   let p18:=nn (fun hu=>k41 p13 p17 hu)
   let p19:=fun hu=>k344 hu p18
   let p20:=fun hu=>k173 p16 hu
   let p21:=fun hu=>k493 hu p12 p19 p20
   let p22:=fun hu=>k358 p9 hu
   let p23:=fun hu=>k151 p7 hu
   let p24:=fun hu=>k492 hu p22 p23 p0
   let p25:=fun hu=>k301 p11 hu
   let p26:=fun hu=>k494 hu p24 p25 p22
   let p27:=nn (fun hu=>k8 hu p21 p26)
   let p28:=fun hu=>k169 p27 hu
   let p29:=fun hu=>k120 p18 hu
   let p30:=nn (fun hu=>k56 p28 hu p29)
   let p31:=fun hu=>k368 p30 hu
   let p32:=fun hu=>k191 p27 hu
   let p33:=nn (fun hu=>k79 p32 p24 hu)
   let p34:=fun hu=>k92 hu p33
   k78 p0 p31 p34
  have k496:c 3 = 0 → c 21 ≠ 1 → c 36 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a2)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k188 a0 hu
   let p4:=nn (fun hu=>k36 p3 a1 hu)
   let p5:=fun hu=>k344 p4 hu
   k41 a3 p2 p5
  have k497:c 29 = 0 → c 36 ≠ 2 → c 50 ≠ 2 → c 4 ≠ 1 → c 10 ≠ 0 → c 20 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k33 p0 a5 hu)
   let p2:=fun hu=>k354 hu p1
   let p3:=nn (fun hu=>k19 a4 hu p2)
   let p4:=fun hu=>k181 p3 hu
   let p5:=fun hu=>k496 hu p4 a1 a6
   let p6:=fun hu=>k232 hu a0
   let p7:=fun hu=>k113 p3 hu
   let p8:=nn (fun hu=>k30 p6 p7 hu)
   let p9:=fun hu=>k158 hu p8
   let p10:=nn (fun hu=>k8 p5 hu p9)
   let p11:=fun hu=>k192 p10 hu
   let p12:=nn (fun hu=>k79 hu p11 a2)
   let p13:=fun hu=>k115 hu p12
   let p14:=fun hu=>k301 a0 hu
   let p15:=fun hu=>k207 p10 hu
   let p16:=nn (fun hu=>k62 p14 p15 hu)
   let p17:=fun hu=>k267 hu p16
   k10 p13 a3 p17
  have k498:c 37 = 1 → c 22 = 2 → c 56 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k370 hu a2
   let p2:=fun hu=>k296 hu a0
   let p3:=fun hu=>k248 hu a1
   let p4:=nn (fun hu=>k12 hu p2 p3)
   let p5:=fun hu=>k150 p4 hu
   let p6:=fun hu=>k349 hu a2
   let p7:=fun hu=>k337 hu a0
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k25 p5 hu p9)
   let p11:=fun hu=>k154 p10 hu
   let p12:=nn (fun hu=>k78 p1 p11 hu)
   let p13:=fun hu=>k369 hu p12
   let p14:=fun hu=>k92 p12 hu
   let p15:=fun hu=>k292 hu p10
   let p16:=fun hu=>k272 hu a0
   let p17:=fun hu=>k179 hu a1
   let p18:=nn (fun hu=>k5 hu p16 p17)
   let p19:=fun hu=>k172 p18 hu
   let p20:=fun hu=>k330 hu a2
   let p21:=fun hu=>k497 hu p13 p14 p15 p19 p0 p20
   let p22:=fun hu=>k490 hu a1 a2
   let p23:=nn (fun hu=>k48 p21 p22 hu)
   let p24:=fun hu=>k205 hu p23
   let p25:=nn (fun hu=>k33 hu p0 p24)
   let p26:=fun hu=>k99 p25 hu
   let p27:=fun hu=>k215 hu p4
   let p28:=fun hu=>k199 hu p23
   let p29:=nn (fun hu=>k2 p27 hu p28)
   let p30:=fun hu=>k310 p29 hu
   let p31:=fun hu=>k164 a1 hu
   k74 p26 p30 p31
  have k499:c 21 = 2 → c 10 ≠ 1 → c 2 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k19 hu a1 p0)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k344 a0 hu
   let p4:=nn (fun hu=>k41 a3 hu p3)
   let p5:=fun hu=>k184 hu p4
   k5 p2 p5 a2
  have k500:c 49 = 2 → c 3 ≠ 1 → c 0 ≠ 0 → c 15 ≠ 1 → c 35 ≠ 2 → c 37 ≠ 0 → c 29 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k25 hu a3 p0)
   let p2:=nn (fun hu=>k426 p1 a5 hu a4)
   let p3:=fun hu=>k216 hu p2
   let p4:=nn (fun hu=>k2 a2 p3 hu)
   let p5:=fun hu=>k358 p4 hu
   let p6:=fun hu=>k492 hu p5 a3 a7
   let p7:=fun hu=>k92 a0 hu
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k199 p4 hu
   let p11:=nn (fun hu=>k48 hu a6 p10)
   let p12:=fun hu=>k301 p11 hu
   let p13:=fun hu=>k494 hu p6 p12 p5
   k8 p9 a1 p13
  have k501:c 4 = 2 → c 0 ≠ 0 → c 15 ≠ 1 → c 35 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k25 hu a2 p0)
   let p2:=fun hu=>k358 hu a0
   let p3:=nn (fun hu=>k2 a1 hu p2)
   let p4:=fun hu=>k216 p3 hu
   k426 p1 a4 p4 a3
  have k502:c 3 ≠ 1 → c 36 ≠ 2 → c 0 ≠ 0 → c 15 ≠ 1 → c 35 ≠ 2 → c 37 ≠ 0 → c 29 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k500 hu a0 a2 a3 a4 a5 a6 a7
   let p1:=nn (fun hu=>k78 a7 hu p0)
   let p2:=fun hu=>k91 p1 hu
   let p3:=fun hu=>k368 hu p1
   let p4:=nn (fun hu=>k56 hu p3 a1)
   let p5:=fun hu=>k169 hu p4
   let p6:=nn (fun hu=>k8 p5 a0 hu)
   let p7:=fun hu=>k193 p6 hu
   let p8:=nn (fun hu=>k79 hu p2 p7)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k501 hu a2 a3 a4 a5
   let p11:=nn (fun hu=>k10 p9 hu p10)
   let p12:=fun hu=>k357 hu p11
   let p13:=nn (fun hu=>k494 p6 p2 hu p10)
   let p14:=fun hu=>k301 hu p13
   let p15:=nn (fun hu=>k48 p14 a6 hu)
   let p16:=fun hu=>k199 hu p15
   k2 a2 p12 p16
  have k503:c 3 = 1 → c 4 ≠ 2 → c 21 ≠ 2 → c 0 ≠ 0 → c 10 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k493 a0 hu a2 a4)
   let p2:=fun hu=>k232 p1 hu
   let p3:=nn (fun hu=>k48 p2 a5 hu)
   let p4:=fun hu=>k303 p3 hu
   let p5:=nn (fun hu=>k62 hu p0 p4)
   let p6:=fun hu=>k265 hu p5
   let p7:=fun hu=>k199 hu p3
   let p8:=nn (fun hu=>k2 a3 hu p7)
   let p9:=fun hu=>k357 p8 hu
   k10 p6 p9 a1
  have k504:c 22 = 2 → c 56 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k495 hu a0 a1
   let p1:=fun hu=>k498 hu a0 a1
   let p2:=nn (fun hu=>k58 p0 p1 hu)
   let p3:=fun hu=>k164 a0 hu
   let p4:=fun hu=>k349 hu a1
   let p5:=nn (fun hu=>k486 p2 hu p3 p4)
   let p6:=fun hu=>k34 hu p5
   let p7:=fun hu=>k490 hu a0 a1
   let p8:=fun hu=>k491 hu p6 p7 p3
   let p9:=fun hu=>k338 hu p2
   let p10:=nn (fun hu=>k55 p4 hu p9)
   let p11:=fun hu=>k299 hu p10
   let p12:=fun hu=>k501 hu p8 p11 p9 p0
   let p13:=fun hu=>k353 hu p5
   let p14:=fun hu=>k179 hu a0
   let p15:=fun hu=>k330 hu a1
   let p16:=fun hu=>k499 hu p13 p14 p15
   let p17:=fun hu=>k503 hu p12 p16 p8 p13 p7
   let p18:=fun hu=>k370 hu a1
   let p19:=nn (fun hu=>k502 p17 hu p8 p11 p9 p0 p7 p18)
   let p20:=fun hu=>k57 hu p19
   let p21:=fun hu=>k120 hu p19
   let p22:=fun hu=>k421 hu p20 p17 p13 p21
   let p23:=nn (fun hu=>k5 p22 hu p14)
   let p24:=nn (fun hu=>k41 p15 hu p21)
   k184 p23 p24
  have k505:c 35 ≠ 2 → c 0 ≠ 0 → c 45 ≠ 2 → c 37 ≠ 0 → c 29 ≠ 1 → c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k178 hu a6
   let p1:=fun hu=>k501 hu a1 a5 a0 a3
   let p2:=nn (fun hu=>k409 a6 hu a2 a5 p1 a0)
   let p3:=fun hu=>k273 hu p2
   let p4:=nn (fun hu=>k5 hu p0 p3)
   let p5:=fun hu=>k349 hu a7
   let p6:=nn (fun hu=>k486 p2 hu a2 p5)
   let p7:=fun hu=>k353 hu p6
   let p8:=fun hu=>k330 hu a7
   let p9:=fun hu=>k499 hu p7 p3 p8
   let p10:=fun hu=>k503 hu p1 p9 a1 p7 a4
   let p11:=fun hu=>k370 hu a7
   let p12:=nn (fun hu=>k502 p10 hu a1 a5 a0 a3 a4 p11)
   let p13:=fun hu=>k57 hu p12
   let p14:=fun hu=>k120 hu p12
   k421 p4 p13 p10 p7 p14
  have k506:c 10 = 0 → c 3 ≠ 1 → c 50 ≠ 2 → c 2 ≠ 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k370 hu a4
   let p1:=fun hu=>k180 a0 hu
   let p2:=fun hu=>k330 hu a4
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k5 p3 a3 hu)
   let p5:=fun hu=>k185 p4 hu
   let p6:=nn (fun hu=>k41 p2 hu p5)
   let p7:=fun hu=>k343 hu p6
   let p8:=nn (fun hu=>k36 p1 p7 hu)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k8 hu a1 p9)
   let p11:=fun hu=>k191 p10 hu
   let p12:=nn (fun hu=>k79 p11 hu a2)
   let p13:=fun hu=>k91 hu p12
   let p14:=nn (fun hu=>k496 p10 p7 hu p2)
   let p15:=fun hu=>k369 p14 hu
   k78 p0 p13 p15
  have k507:c 45 ≠ 2 → c 37 ≠ 0 → c 29 ≠ 1 → c 20 ≠ 0 → c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k491 hu a3 a2 a0
   let p1:=nn (fun hu=>k505 hu p0 a0 a1 a2 a4 a5 a6)
   let p2:=fun hu=>k338 p1 hu
   let p3:=nn (fun hu=>k58 a1 hu p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=nn (fun hu=>k33 a3 p4 hu)
   let p6:=fun hu=>k205 p5 hu
   let p7:=nn (fun hu=>k48 hu a2 p6)
   let p8:=fun hu=>k301 p7 hu
   let p9:=fun hu=>k300 hu p1
   let p10:=nn (fun hu=>k25 hu a4 p9)
   let p11:=fun hu=>k291 hu p10
   let p12:=fun hu=>k150 hu p10
   let p13:=fun hu=>k247 hu a5
   let p14:=nn (fun hu=>k12 p12 p13 hu)
   let p15:=fun hu=>k217 hu p14
   let p16:=nn (fun hu=>k2 p0 hu p15)
   let p17:=fun hu=>k357 p16 hu
   let p18:=nn (fun hu=>k10 p11 p17 hu)
   let p19:=fun hu=>k267 p18 hu
   let p20:=nn (fun hu=>k62 p8 hu p19)
   let p21:=fun hu=>k207 hu p20
   let p22:=fun hu=>k232 hu p7
   let p23:=fun hu=>k117 p18 hu
   let p24:=fun hu=>k178 hu a5
   let p25:=fun hu=>k506 hu p21 p23 p24 a6
   let p26:=fun hu=>k354 hu p5
   let p27:=nn (fun hu=>k19 p25 hu p26)
   let p28:=fun hu=>k113 p27 hu
   let p29:=nn (fun hu=>k30 p22 p28 hu)
   let p30:=fun hu=>k158 hu p29
   let p31:=nn (fun hu=>k8 hu p21 p30)
   let p32:=fun hu=>k191 p31 hu
   let p33:=fun hu=>k370 hu a6
   let p34:=fun hu=>k330 hu a6
   let p35:=nn (fun hu=>k497 p7 hu p23 p17 p25 p4 p34)
   let p36:=fun hu=>k369 p35 hu
   let p37:=nn (fun hu=>k78 p33 hu p36)
   let p38:=fun hu=>k91 p37 hu
   k79 p32 p38 p23
  have k508:c 37 ≠ 0 → c 29 ≠ 1 → c 20 ≠ 0 → c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k178 hu a4
   let p1:=nn (fun hu=>k507 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k101 hu p1
   let p3:=nn (fun hu=>k33 a2 hu p2)
   let p4:=fun hu=>k241 p3 hu
   let p5:=nn (fun hu=>k58 a0 p4 hu)
   let p6:=fun hu=>k273 hu p5
   let p7:=nn (fun hu=>k5 hu p0 p6)
   let p8:=fun hu=>k247 hu a4
   let p9:=fun hu=>k341 hu p1
   let p10:=fun hu=>k426 hu a0 p8 p9
   let p11:=nn (fun hu=>k25 p10 a3 hu)
   let p12:=fun hu=>k293 hu p11
   let p13:=fun hu=>k353 hu p3
   let p14:=fun hu=>k330 hu a5
   let p15:=fun hu=>k499 hu p13 p6 p14
   let p16:=fun hu=>k152 hu p11
   let p17:=nn (fun hu=>k12 hu p8 p16)
   let p18:=fun hu=>k215 hu p17
   let p19:=fun hu=>k503 hu p12 p15 p18 p13 a1
   let p20:=fun hu=>k370 hu a5
   let p21:=nn (fun hu=>k502 p19 hu p18 a3 p9 a0 a1 p20)
   let p22:=fun hu=>k57 hu p21
   let p23:=fun hu=>k120 hu p21
   k421 p7 p22 p19 p13 p23
  have k509:c 4 = 1 → c 0 ≠ 2 → c 5 ≠ 0 → c 2 ≠ 0 → c 29 ≠ 1 → c 20 ≠ 0 → c 15 ≠ 1 → c 2 ≠ 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k357 hu a0
   let p2:=nn (fun hu=>k2 hu p1 a1)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k48 p3 a4 hu)
   let p5:=fun hu=>k303 p4 hu
   let p6:=nn (fun hu=>k62 hu p0 p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=nn (fun hu=>k491 p2 a5 a4 hu)
   let p9:=nn (fun hu=>k5 a3 a7 hu)
   let p10:=fun hu=>k273 p9 hu
   let p11:=fun hu=>k309 p2 hu
   let p12:=fun hu=>k341 hu p8
   let p13:=fun hu=>k436 hu a6 a2 a3 p11 p12
   let p14:=fun hu=>k185 p9 hu
   let p15:=fun hu=>k438 hu p8 p10 a4 p13 a6 a3 p14
   let p16:=nn (fun hu=>k8 p7 p15 hu)
   let p17:=fun hu=>k174 p9 hu
   let p18:=nn (fun hu=>k19 hu p13 p17)
   let p19:=fun hu=>k180 p18 hu
   let p20:=fun hu=>k330 hu a8
   let p21:=nn (fun hu=>k41 p20 hu p14)
   let p22:=fun hu=>k343 hu p21
   let p23:=nn (fun hu=>k36 p19 p22 hu)
   k190 p16 p23
  have k510:c 3 ≠ 1 → c 50 ≠ 2 → c 4 ≠ 1 → c 10 ≠ 2 → c 29 ≠ 1 → c 20 ≠ 0 → c 2 ≠ 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k506 hu a0 a1 a6 a7
   let p1:=nn (fun hu=>k19 p0 hu a3)
   let p2:=fun hu=>k353 p1 hu
   let p3:=nn (fun hu=>k33 a5 p2 hu)
   let p4:=fun hu=>k205 p3 hu
   let p5:=nn (fun hu=>k48 hu a4 p4)
   let p6:=fun hu=>k232 hu p5
   let p7:=fun hu=>k113 p1 hu
   let p8:=nn (fun hu=>k30 p6 p7 hu)
   let p9:=fun hu=>k158 hu p8
   let p10:=nn (fun hu=>k8 hu a0 p9)
   let p11:=fun hu=>k191 p10 hu
   let p12:=fun hu=>k370 hu a7
   let p13:=fun hu=>k330 hu a7
   let p14:=nn (fun hu=>k497 p5 hu a1 a2 p0 p2 p13)
   let p15:=fun hu=>k369 p14 hu
   let p16:=nn (fun hu=>k78 p12 hu p15)
   let p17:=fun hu=>k91 p16 hu
   k79 p11 p17 a1
  have k511:c 29 ≠ 1 → c 20 ≠ 0 → c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k508 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k295 hu p0
   let p2:=fun hu=>k247 hu a3
   let p3:=nn (fun hu=>k12 p1 p2 hu)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k25 hu a2 p4)
   let p6:=fun hu=>k291 hu p5
   let p7:=fun hu=>k217 hu p3
   let p8:=fun hu=>k271 hu p0
   let p9:=fun hu=>k178 hu a3
   let p10:=fun hu=>k509 hu p7 p1 p8 a0 a1 a2 p9 a4
   let p11:=nn (fun hu=>k10 p6 p10 hu)
   let p12:=fun hu=>k117 p11 hu
   let p13:=nn (fun hu=>k5 p8 p9 hu)
   let p14:=fun hu=>k174 p13 hu
   let p15:=nn (fun hu=>k510 hu p12 p10 p14 a0 a1 p9 a4)
   let p16:=fun hu=>k207 p15 hu
   let p17:=fun hu=>k267 p11 hu
   let p18:=nn (fun hu=>k62 hu p16 p17)
   let p19:=fun hu=>k301 hu p18
   let p20:=nn (fun hu=>k48 p19 a0 hu)
   let p21:=fun hu=>k234 hu p20
   let p22:=fun hu=>k185 p13 hu
   let p23:=nn (fun hu=>k402 p15 p8 hu p21 p22)
   let p24:=fun hu=>k205 hu p20
   let p25:=nn (fun hu=>k33 a1 hu p24)
   k353 p23 p25
  have k512:c 20 ≠ 0 → c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a2
   let p1:=fun hu=>k163 a2 hu
   let p2:=nn (fun hu=>k511 hu a0 a1 a2 a3)
   let p3:=fun hu=>k204 hu p2
   let p4:=nn (fun hu=>k33 a0 p3 hu)
   let p5:=fun hu=>k101 p4 hu
   let p6:=nn (fun hu=>k74 hu p1 p5)
   let p7:=fun hu=>k309 hu p6
   let p8:=fun hu=>k198 hu p2
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k217 p9 hu
   let p11:=nn (fun hu=>k12 hu p0 p10)
   let p12:=fun hu=>k150 p11 hu
   let p13:=fun hu=>k242 p4 hu
   let p14:=fun hu=>k358 p9 hu
   let p15:=nn (fun hu=>k409 a2 p13 p5 a1 p14 hu)
   let p16:=fun hu=>k300 hu p15
   k25 p12 a1 p16
  have k513:c 15 ≠ 1 → c 22 = 1 → c 56 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a0 a1 a2)
   let p1:=fun hu=>k178 hu a1
   let p2:=fun hu=>k247 hu a1
   let p3:=fun hu=>k240 p0 hu
   let p4:=fun hu=>k99 p0 hu
   let p5:=fun hu=>k163 a1 hu
   let p6:=nn (fun hu=>k74 p4 p5 hu)
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k426 hu p3 p2 p7
   let p9:=nn (fun hu=>k25 p8 a0 hu)
   let p10:=fun hu=>k152 hu p9
   let p11:=nn (fun hu=>k12 hu p2 p10)
   let p12:=fun hu=>k215 hu p11
   let p13:=fun hu=>k311 hu p6
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k198 p14 hu
   let p16:=fun hu=>k357 p14 hu
   let p17:=fun hu=>k293 hu p9
   let p18:=nn (fun hu=>k10 hu p16 p17)
   let p19:=fun hu=>k265 p18 hu
   let p20:=fun hu=>k370 hu a2
   let p21:=fun hu=>k492 hu p17 a0 p20
   let p22:=fun hu=>k494 hu p21 p19 p17
   let p23:=nn (fun hu=>k415 p0 p1 p15 p19 p22 hu)
   let p24:=fun hu=>k203 p0 hu
   let p25:=nn (fun hu=>k48 p24 p15 hu)
   let p26:=fun hu=>k303 p25 hu
   let p27:=nn (fun hu=>k62 p19 hu p26)
   let p28:=fun hu=>k207 hu p27
   let p29:=nn (fun hu=>k502 p28 hu p12 a0 p7 p3 p15 p20)
   k120 p23 p29
  have k514:c 10 = 2 → c 20 ≠ 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k5 hu a3 p0)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k354 a0 hu
   let p4:=nn (fun hu=>k33 a1 hu p3)
   let p5:=fun hu=>k241 p4 hu
   k58 p2 p5 a2
  have k515:c 29 ≠ 1 → c 4 ≠ 1 → c 56 = 0 → c 50 ≠ 2 → c 10 ≠ 2 → c 20 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k510 hu a3 a1 a4 a0 a5 a6 a2)
   let p1:=fun hu=>k157 p0 hu
   let p2:=fun hu=>k207 p0 hu
   let p3:=fun hu=>k192 p0 hu
   let p4:=nn (fun hu=>k79 hu p3 a3)
   let p5:=fun hu=>k115 hu p4
   let p6:=nn (fun hu=>k10 p5 a1 hu)
   let p7:=fun hu=>k267 p6 hu
   let p8:=nn (fun hu=>k62 hu p2 p7)
   let p9:=fun hu=>k301 hu p8
   let p10:=nn (fun hu=>k48 p9 a0 hu)
   let p11:=fun hu=>k234 hu p10
   let p12:=nn (fun hu=>k30 hu p1 p11)
   let p13:=fun hu=>k112 hu p12
   let p14:=fun hu=>k205 hu p10
   let p15:=nn (fun hu=>k33 a5 hu p14)
   let p16:=fun hu=>k353 hu p15
   k19 p13 p16 a4
  have k516:c 22 = 1 → c 56 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k513 hu a0 a1)
   let p1:=fun hu=>k292 hu p0
   let p2:=fun hu=>k163 a0 hu
   let p3:=fun hu=>k349 hu a1
   let p4:=fun hu=>k299 p0 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k341 p5 hu
   let p7:=nn (fun hu=>k74 hu p2 p6)
   let p8:=fun hu=>k309 hu p7
   let p9:=fun hu=>k370 hu a1
   let p10:=fun hu=>k154 p0 hu
   let p11:=nn (fun hu=>k78 p9 p10 hu)
   let p12:=fun hu=>k92 p11 hu
   let p13:=fun hu=>k99 hu p7
   let p14:=fun hu=>k338 p5 hu
   let p15:=fun hu=>k178 hu a0
   let p16:=fun hu=>k514 hu p13 p14 p15
   let p17:=nn (fun hu=>k515 hu p1 a1 p12 p16 p13 p15)
   let p18:=fun hu=>k198 hu p17
   let p19:=nn (fun hu=>k2 p8 p18 hu)
   let p20:=fun hu=>k358 p19 hu
   let p21:=nn (fun hu=>k10 hu p1 p20)
   let p22:=fun hu=>k115 p21 hu
   let p23:=nn (fun hu=>k79 p22 hu p12)
   let p24:=fun hu=>k192 hu p23
   let p25:=fun hu=>k265 p21 hu
   let p26:=fun hu=>k302 p17 hu
   let p27:=nn (fun hu=>k62 p25 p26 hu)
   let p28:=fun hu=>k208 hu p27
   let p29:=nn (fun hu=>k8 hu p24 p28)
   let p30:=fun hu=>k506 hu p24 p12 p15 a1
   let p31:=nn (fun hu=>k19 p30 hu p16)
   let p32:=fun hu=>k181 p31 hu
   let p33:=fun hu=>k369 hu p11
   let p34:=fun hu=>k330 hu a1
   k496 p29 p32 p33 p34
  have k517:c 30 = 0 → c 7 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k226 hu a0
   let p2:=nn (fun hu=>k15 p1 hu a1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k141 a0 hu
   let p5:=nn (fun hu=>k81 p4 a2 hu)
   let p6:=fun hu=>k284 hu p5
   k51 p0 p3 p6
  have k518:c 48 ≠ 2 → c 48 ≠ 0 → c 41 ≠ 1 → c 38 ≠ 2 → c 52 ≠ 1 → c 8 ≠ 0 → c 9 = 2 → c 40 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k77 a1 hu a0)
   let p1:=fun hu=>k253 p0 hu
   let p2:=fun hu=>k478 a2 hu
   let p3:=nn (fun hu=>k86 hu p1 p2)
   let p4:=fun hu=>k516 hu p3
   let p5:=fun hu=>k504 hu p3
   let p6:=nn (fun hu=>k37 hu p4 p5)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k285 hu p3
   let p9:=nn (fun hu=>k61 p8 hu a3)
   let p10:=fun hu=>k219 hu p9
   let p11:=nn (fun hu=>k16 a5 p10 hu)
   let p12:=fun hu=>k107 p11 hu
   let p13:=nn (fun hu=>k72 p7 hu p12)
   let p14:=fun hu=>k230 hu p13
   let p15:=nn (fun hu=>k63 a7 p14 hu)
   let p16:=fun hu=>k329 hu p15
   let p17:=fun hu=>k517 hu p16 a4
   let p18:=fun hu=>k103 hu p13
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k143 p19 hu
   let p21:=nn (fun hu=>k81 hu a4 p20)
   let p22:=fun hu=>k321 p21 hu
   let p23:=fun hu=>k131 p0 hu
   let p24:=fun hu=>k110 a6 hu
   let p25:=nn (fun hu=>k80 hu p23 p24)
   let p26:=fun hu=>k223 hu p25
   let p27:=fun hu=>k123 hu p19
   let p28:=nn (fun hu=>k45 p26 hu p27)
   let p29:=fun hu=>k263 p28 hu
   let p30:=fun hu=>k138 a6 hu
   k82 p22 p29 p30
  have k519:c 38 = 1 → c 52 ≠ 1 → c 8 ≠ 0 → c 53 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k516 hu p2
   let p4:=fun hu=>k504 hu p2
   let p5:=nn (fun hu=>k37 hu p3 p4)
   let p6:=fun hu=>k333 p5 hu
   let p7:=fun hu=>k219 hu a0
   let p8:=nn (fun hu=>k16 a2 p7 hu)
   let p9:=fun hu=>k107 p8 hu
   let p10:=nn (fun hu=>k72 p6 hu p9)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k63 a4 p11 hu)
   let p13:=fun hu=>k329 hu p12
   let p14:=fun hu=>k517 hu p13 a1
   let p15:=fun hu=>k103 hu p10
   let p16:=nn (fun hu=>k50 p14 p15 hu)
   let p17:=fun hu=>k143 p16 hu
   let p18:=nn (fun hu=>k81 hu a1 p17)
   let p19:=fun hu=>k321 p18 hu
   let p20:=fun hu=>k243 hu p2
   let p21:=fun hu=>k123 hu p16
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k263 p22 hu
   k82 p19 p23 a3
  have k520:c 23 = 2 → c 38 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k482 hu
   let p4:=nn (fun hu=>k86 p2 hu p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=fun hu=>k194 p1 hu
   let p7:=fun hu=>k373 hu
   let p8:=fun hu=>k305 hu a0
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k200 p9 hu
   let p11:=nn (fun hu=>k85 p6 p10 hu)
   let p12:=fun hu=>k135 hu p11
   let p13:=nn (fun hu=>k77 hu p5 p12)
   let p14:=fun hu=>k127 hu p13
   let p15:=fun hu=>k377 hu
   let p16:=fun hu=>k238 hu p11
   let p17:=nn (fun hu=>k14 p15 hu p16)
   let p18:=fun hu=>k260 p17 hu
   k66 p14 p18 a2
  have k521:c 26 = 0 → c 8 ≠ 0 → c 41 ≠ 2 → c 53 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k274 a0 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k52 p1 p2 hu)
   let p4:=fun hu=>k111 p3 hu
   let p5:=nn (fun hu=>k84 p0 hu p4)
   let p6:=fun hu=>k276 hu p5
   let p7:=fun hu=>k382 hu
   let p8:=fun hu=>k365 hu a0
   let p9:=fun hu=>k378 hu
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=fun hu=>k165 hu p10
   let p12:=nn (fun hu=>k22 p7 hu p11)
   let p13:=fun hu=>k214 p12 hu
   let p14:=fun hu=>k519 hu p13 a1 a3 a4
   let p15:=fun hu=>k520 hu p14 a2
   let p16:=nn (fun hu=>k39 hu p6 p15)
   let p17:=fun hu=>k362 hu p16
   let p18:=fun hu=>k348 hu p3
   let p19:=nn (fun hu=>k23 p17 hu p18)
   let p20:=fun hu=>k145 hu p19
   let p21:=fun hu=>k235 p16 hu
   let p22:=nn (fun hu=>k61 p21 p14 hu)
   let p23:=fun hu=>k220 hu p22
   k16 a1 p20 p23
  have k522:c 14 = 0 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k362 a0 hu
   let p2:=nn (fun hu=>k39 p1 hu a1)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k347 a0 hu
   let p5:=fun hu=>k375 hu
   let p6:=nn (fun hu=>k52 p4 p5 hu)
   let p7:=fun hu=>k111 p6 hu
   k84 p0 p3 p7
  have k523:c 38 ≠ 1 → c 14 ≠ 2 → c 8 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k520 hu a0 a3
   let p1:=fun hu=>k522 hu p0
   let p2:=nn (fun hu=>k23 p1 hu a1)
   let p3:=fun hu=>k363 p2 hu
   let p4:=nn (fun hu=>k39 hu p3 p0)
   let p5:=fun hu=>k235 p4 hu
   let p6:=fun hu=>k145 hu p2
   let p7:=nn (fun hu=>k16 a2 p6 hu)
   let p8:=fun hu=>k220 p7 hu
   k61 p5 a0 p8
  have k524:c 52 = 1 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=nn (fun hu=>k82 hu p0 a1)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k378 hu
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k214 hu a0
   let p6:=nn (fun hu=>k22 p4 p5 hu)
   let p7:=fun hu=>k165 p6 hu
   k40 p2 p3 p7
  have k525:c 38 = 1 → c 9 = 2 → c 43 ≠ 0 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 a1 hu
   let p1:=fun hu=>k524 hu p0
   let p2:=nn (fun hu=>k519 a0 p1 hu p0 a3)
   let p3:=fun hu=>k95 p2 hu
   let p4:=nn (fun hu=>k76 p3 a4 hu)
   let p5:=fun hu=>k168 hu p4
   let p6:=nn (fun hu=>k70 a2 hu p5)
   let p7:=fun hu=>k289 hu p6
   let p8:=fun hu=>k257 a1 hu
   let p9:=nn (fun hu=>k42 hu p7 p8)
   let p10:=fun hu=>k375 hu
   let p11:=fun hu=>k219 hu a0
   let p12:=nn (fun hu=>k467 p4 hu a2 p11)
   let p13:=fun hu=>k348 p12 hu
   let p14:=nn (fun hu=>k52 hu p10 p13)
   k274 p9 p14
  have k526:c 8 = 0 → c 26 ≠ 2 → c 43 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=nn (fun hu=>k76 p0 a3 hu)
   let p2:=fun hu=>k168 hu p1
   let p3:=nn (fun hu=>k70 a2 hu p2)
   let p4:=fun hu=>k289 hu p3
   let p5:=nn (fun hu=>k42 hu p4 a1)
   let p6:=fun hu=>k375 hu
   let p7:=fun hu=>k17 a0 hu
   let p8:=nn (fun hu=>k467 p1 hu a2 p7)
   let p9:=fun hu=>k348 p8 hu
   let p10:=nn (fun hu=>k52 hu p6 p9)
   k274 p5 p10
  have k527:c 14 = 2 → c 26 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k348 a0 hu
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k282 a0 hu
   let p5:=nn (fun hu=>k70 a2 hu p4)
   let p6:=fun hu=>k289 hu p5
   k42 p3 p6 a1
  have k528:c 9 = 2 → c 43 ≠ 0 → c 40 ≠ 0 → c 19 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=fun hu=>k526 hu p0 a1 a4
   let p2:=fun hu=>k525 hu a0 a1 a2 a4
   let p3:=fun hu=>k527 hu p0 a1
   let p4:=nn (fun hu=>k523 p2 p3 p1 hu)
   let p5:=fun hu=>k129 p4 hu
   let p6:=fun hu=>k67 hu p4
   let p7:=fun hu=>k456 hu a3 p6 p5
   let p8:=fun hu=>k110 a0 hu
   let p9:=nn (fun hu=>k80 hu p7 p8)
   let p10:=fun hu=>k130 hu p9
   let p11:=fun hu=>k138 a0 hu
   let p12:=fun hu=>k524 hu p11
   let p13:=nn (fun hu=>k518 p5 p10 p6 hu p12 p1 a0 a2 a3)
   let p14:=fun hu=>k220 hu p13
   let p15:=nn (fun hu=>k16 p1 hu p14)
   let p16:=fun hu=>k236 hu p13
   let p17:=fun hu=>k522 hu p16
   let p18:=nn (fun hu=>k23 p17 hu p3)
   k145 p15 p18
  have k529:c 56 = 1 → c 48 ≠ 2 → c 27 ≠ 0 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k130 p1 hu
   let p3:=fun hu=>k244 hu a0
   let p4:=nn (fun hu=>k45 a2 p3 hu)
   let p5:=fun hu=>k225 p4 hu
   k80 p2 a3 p5
  have k530:c 26 ≠ 2 → c 14 ≠ 2 → c 26 ≠ 1 → c 53 ≠ 1 → c 51 ≠ 1 → c 43 ≠ 0 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k526 hu a0 a5 a7
   let p1:=nn (fun hu=>k42 hu a2 a0)
   let p2:=fun hu=>k365 hu p1
   let p3:=fun hu=>k378 hu
   let p4:=nn (fun hu=>k40 p2 p3 hu)
   let p5:=fun hu=>k279 p4 hu
   let p6:=nn (fun hu=>k521 p1 p0 hu p5 a6)
   let p7:=fun hu=>k129 p6 hu
   let p8:=nn (fun hu=>k82 hu a3 p5)
   let p9:=fun hu=>k262 hu p8
   let p10:=fun hu=>k529 hu p7 p9 a4
   let p11:=fun hu=>k482 hu
   let p12:=nn (fun hu=>k86 hu p10 p11)
   let p13:=fun hu=>k285 hu p12
   let p14:=fun hu=>k524 hu p5
   let p15:=fun hu=>k519 hu p14 p0 p5 a6
   let p16:=nn (fun hu=>k61 p13 p15 hu)
   let p17:=fun hu=>k220 hu p16
   let p18:=nn (fun hu=>k16 p0 hu p17)
   let p19:=fun hu=>k236 hu p16
   let p20:=fun hu=>k522 hu p19
   let p21:=nn (fun hu=>k23 p20 hu a1)
   k145 p18 p21
  have k531:c 14 ≠ 2 → c 26 ≠ 1 → c 46 ≠ 1 → c 53 ≠ 1 → c 51 ≠ 1 → c 43 ≠ 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu
   let p1:=nn (fun hu=>k530 hu a0 a1 a3 a4 a5 a6 a2)
   let p2:=fun hu=>k275 p1 hu
   let p3:=nn (fun hu=>k52 hu p0 p2)
   let p4:=fun hu=>k347 hu p3
   let p5:=fun hu=>k290 p1 hu
   let p6:=nn (fun hu=>k70 a5 hu p5)
   let p7:=fun hu=>k281 hu p6
   k23 p4 p7 a0
  have k532:c 44 = 2 → c 44 ≠ 0 → c 30 ≠ 1 → c 52 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k231 hu a0
   let p2:=fun hu=>k385 hu a1 p1 a2
   let p3:=fun hu=>k384 hu a4 p1
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   let p6:=nn (fun hu=>k51 p0 hu p5)
   let p7:=fun hu=>k104 hu a0
   let p8:=nn (fun hu=>k50 hu a2 p7)
   let p9:=fun hu=>k141 p8 hu
   let p10:=nn (fun hu=>k81 p9 hu a3)
   k283 p6 p10
  have k533:c 44 = 1 → c 26 ≠ 0 → c 14 ≠ 0 → c 9 ≠ 2 → c 40 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k63 a4 p0 hu)
   let p2:=fun hu=>k212 hu a5
   let p3:=fun hu=>k125 a5 hu
   let p4:=fun hu=>k106 hu a0
   let p5:=nn (fun hu=>k451 hu p2 p3 a6 a3 p4 a2 a1)
   k308 p1 p5
  have k534:c 56 = 0 → c 22 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k516 hu a0
   let p1:=fun hu=>k504 hu a0
   k37 a1 p0 p1
  have k535:c 44 = 0 → c 41 = 2 → c 14 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k105 hu a0
   let p1:=fun hu=>k146 hu a2
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k219 p2 hu
   let p4:=fun hu=>k333 hu a0
   let p5:=fun hu=>k534 hu p4
   let p6:=fun hu=>k67 hu a1
   let p7:=fun hu=>k478 p6 hu
   let p8:=nn (fun hu=>k86 p5 hu p7)
   let p9:=fun hu=>k253 hu p8
   let p10:=fun hu=>k129 a1 hu
   let p11:=nn (fun hu=>k77 hu p9 p10)
   let p12:=fun hu=>k133 p11 hu
   let p13:=fun hu=>k377 hu
   let p14:=fun hu=>k261 hu a1
   let p15:=nn (fun hu=>k14 p13 hu p14)
   let p16:=fun hu=>k237 p15 hu
   let p17:=nn (fun hu=>k85 p12 p16 hu)
   let p18:=fun hu=>k196 hu p17
   let p19:=nn (fun hu=>k61 hu p3 p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k373 hu
   let p22:=fun hu=>k201 hu p17
   let p23:=nn (fun hu=>k21 p21 hu p22)
   let p24:=fun hu=>k304 p23 hu
   let p25:=fun hu=>k364 a2 hu
   k39 p20 p24 p25
  have k536:c 41 = 2 → c 44 ≠ 1 → c 52 ≠ 2 → c 27 ≠ 2 → c 14 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k535 hu a0 a4
   let p1:=nn (fun hu=>k72 p0 a1 hu)
   let p2:=nn (fun hu=>k532 p1 p0 hu a2 a5)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k45 hu p3 a3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k67 hu a0
   let p7:=fun hu=>k478 p6 hu
   let p8:=nn (fun hu=>k86 p5 hu p7)
   let p9:=fun hu=>k286 hu p8
   let p10:=fun hu=>k253 hu p8
   let p11:=fun hu=>k129 a0 hu
   let p12:=nn (fun hu=>k77 hu p10 p11)
   let p13:=fun hu=>k133 p12 hu
   let p14:=fun hu=>k377 hu
   let p15:=fun hu=>k261 hu a0
   let p16:=nn (fun hu=>k14 p14 hu p15)
   let p17:=fun hu=>k237 p16 hu
   let p18:=nn (fun hu=>k85 p13 p17 hu)
   let p19:=fun hu=>k196 hu p18
   let p20:=nn (fun hu=>k61 hu p9 p19)
   let p21:=fun hu=>k235 hu p20
   let p22:=fun hu=>k373 hu
   let p23:=fun hu=>k201 hu p18
   let p24:=nn (fun hu=>k21 p22 hu p23)
   let p25:=fun hu=>k304 p24 hu
   let p26:=fun hu=>k364 a4 hu
   k39 p21 p25 p26
  have k537:c 27 = 0 → c 41 ≠ 2 → c 51 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 p0 hu p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k223 a0 hu
   let p5:=nn (fun hu=>k80 p4 a2 hu)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k77 hu p3 p6)
   let p8:=fun hu=>k127 hu p7
   let p9:=fun hu=>k149 hu p5
   let p10:=nn (fun hu=>k31 a3 hu p9)
   let p11:=fun hu=>k160 p10 hu
   k66 p8 p11 a1
  have k538:c 33 = 0 → c 40 ≠ 0 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a0
   let p1:=fun hu=>k87 a0 hu
   let p2:=fun hu=>k125 a3 hu
   let p3:=fun hu=>k528 hu p1 a1 a2 p2
   let p4:=nn (fun hu=>k18 p0 hu p3)
   let p5:=fun hu=>k256 p4 hu
   let p6:=fun hu=>k137 p4 hu
   let p7:=fun hu=>k109 p4 hu
   let p8:=nn (fun hu=>k531 hu p5 p2 p6 p7 p1 a1)
   let p9:=nn (fun hu=>k527 p8 hu p1)
   let p10:=fun hu=>k44 hu p9
   let p11:=fun hu=>k24 hu p8
   let p12:=fun hu=>k533 hu p10 p11 p3 a1 a3 a4
   let p13:=fun hu=>k453 hu p3 p10
   let p14:=nn (fun hu=>k82 p13 p6 hu)
   let p15:=fun hu=>k323 hu p14
   let p16:=fun hu=>k264 hu p14
   let p17:=fun hu=>k316 hu a3
   let p18:=fun hu=>k536 hu p12 p15 p16 p8 p17
   let p19:=fun hu=>k537 hu p18 p7 a2
   let p20:=nn (fun hu=>k45 p19 hu p16)
   let p21:=fun hu=>k244 p20 hu
   let p22:=fun hu=>k482 hu
   let p23:=nn (fun hu=>k86 hu p21 p22)
   let p24:=nn (fun hu=>k534 p23 hu)
   let p25:=fun hu=>k333 p24 hu
   let p26:=fun hu=>k122 p20 hu
   let p27:=fun hu=>k532 hu p25 p26 p15 p17
   k72 p25 p12 p27
  have k539:c 27 = 1 → c 44 = 2 → c 53 ≠ 0 → c 44 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=nn (fun hu=>k532 a1 a3 p0 hu a4)
   let p2:=fun hu=>k263 a0 hu
   let p3:=nn (fun hu=>k82 a2 p2 hu)
   k323 p1 p3
  have k540:c 14 = 2 → c 56 = 0 → c 51 ≠ 1 → c 9 ≠ 2 → c 40 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu a1
   let p1:=nn (fun hu=>k534 a1 hu)
   let p2:=fun hu=>k333 p1 hu
   let p3:=fun hu=>k375 hu
   let p4:=fun hu=>k348 a0 hu
   let p5:=nn (fun hu=>k52 hu p3 p4)
   let p6:=fun hu=>k274 hu p5
   let p7:=fun hu=>k24 hu a0
   let p8:=fun hu=>k533 hu p6 p7 a3 a4 a5 a6
   let p9:=nn (fun hu=>k72 p2 p8 hu)
   let p10:=fun hu=>k453 hu a3 p6
   let p11:=fun hu=>k316 hu a5
   let p12:=fun hu=>k539 hu p9 p10 p2 p11
   let p13:=nn (fun hu=>k45 p0 p12 hu)
   let p14:=fun hu=>k225 p13 hu
   let p15:=nn (fun hu=>k80 hu a2 p14)
   let p16:=fun hu=>k108 hu p15
   let p17:=fun hu=>k264 p13 hu
   let p18:=nn (fun hu=>k82 p10 hu p17)
   let p19:=fun hu=>k137 hu p18
   k18 p16 p19 a3
  have k541:c 27 = 2 → c 14 ≠ 2 → c 51 ≠ 1 → c 9 ≠ 2 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k80 hu a2 p0)
   let p2:=fun hu=>k108 hu p1
   let p3:=nn (fun hu=>k18 p2 hu a3)
   let p4:=fun hu=>k137 p3 hu
   let p5:=fun hu=>k264 a0 hu
   let p6:=nn (fun hu=>k82 hu p4 p5)
   let p7:=fun hu=>k256 p3 hu
   let p8:=nn (fun hu=>k531 a1 p7 a5 p4 a2 hu a4)
   let p9:=fun hu=>k288 hu p8
   k453 p6 a3 p9
  have k542:c 26 = 0 → c 53 ≠ 1 → c 14 ≠ 2 → c 51 ≠ 1 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k43 a0 hu
   let p1:=fun hu=>k288 a0 hu
   k531 a2 p0 a5 a1 a3 p1 a4
  have k543:c 56 = 0 → c 51 ≠ 1 → c 9 ≠ 2 → c 43 ≠ 2 → c 40 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k540 hu a0 a1 a2 a4 a5 a6
   let p1:=fun hu=>k125 a5 hu
   let p2:=fun hu=>k243 hu a0
   let p3:=fun hu=>k541 hu p0 a1 a2 a4 p1
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k263 p4 hu
   let p6:=nn (fun hu=>k534 a0 hu)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k542 hu p5 p0 a1 a4 p1
   let p9:=fun hu=>k453 hu a2 p8
   let p10:=fun hu=>k316 hu a5
   let p11:=fun hu=>k539 p4 hu p9 p7 p10
   let p12:=nn (fun hu=>k72 p7 hu p11)
   let p13:=nn (fun hu=>k533 p12 p8 hu a2 a4 a5 a6)
   let p14:=fun hu=>k280 p13 hu
   let p15:=nn (fun hu=>k531 p0 hu p1 p5 a1 p14 a4)
   let p16:=nn (fun hu=>k70 p14 hu a3)
   k289 p15 p16
  have k544:c 43 ≠ 0 → c 14 ≠ 2 → c 53 ≠ 1 → c 51 ≠ 1 → c 43 ≠ 2 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k70 a0 hu a4)
   let p1:=fun hu=>k289 hu p0
   k531 a1 p1 a6 a2 a3 a0 a5
  have k545:c 55 = 2 → c 53 ≠ 1 → c 38 ≠ 1 → c 51 ≠ 1 → c 43 ≠ 2 → c 40 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k61 hu a2 p0)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k235 hu p1
   let p4:=fun hu=>k373 hu
   let p5:=fun hu=>k201 hu a0
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k304 p6 hu
   let p8:=nn (fun hu=>k39 p3 p7 hu)
   let p9:=fun hu=>k364 hu p8
   let p10:=nn (fun hu=>k544 hu p9 a1 a3 a4 a5 a6)
   let p11:=fun hu=>k280 hu p10
   let p12:=nn (fun hu=>k23 p11 hu p9)
   let p13:=fun hu=>k145 hu p12
   let p14:=fun hu=>k166 p10 hu
   let p15:=nn (fun hu=>k76 p14 a6 hu)
   let p16:=fun hu=>k97 hu p15
   k16 p2 p13 p16
  have k546:c 41 = 2 → c 55 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k77 hu a2 p0)
   let p2:=fun hu=>k133 p1 hu
   let p3:=fun hu=>k377 hu
   let p4:=fun hu=>k261 hu a0
   let p5:=nn (fun hu=>k14 p3 hu p4)
   let p6:=fun hu=>k237 p5 hu
   k85 p2 p6 a1
  have k547:c 53 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 27 ≠ 1 → c 51 ≠ 1 → c 9 ≠ 2 → c 43 ≠ 2 → c 40 ≠ 0 → c 19 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k545 hu a0 a1 a4 a6 a7 a9
   let p1:=fun hu=>k546 hu p0 a2
   let p2:=fun hu=>k537 hu p1 a4 a8
   let p3:=nn (fun hu=>k45 p2 a3 hu)
   let p4:=fun hu=>k264 p3 hu
   let p5:=nn (fun hu=>k82 hu a0 p4)
   let p6:=nn (fun hu=>k453 p5 a5 hu)
   let p7:=fun hu=>k375 hu
   let p8:=nn (fun hu=>k541 p3 hu a4 a5 a7 a9)
   let p9:=fun hu=>k348 p8 hu
   let p10:=nn (fun hu=>k52 hu p7 p9)
   k274 p6 p10
  have k548:c 14 ≠ 0 → c 14 ≠ 2 → c 8 ≠ 0 → c 26 ≠ 0 → c 9 ≠ 2 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k23 a0 hu a1)
   let p1:=fun hu=>k145 hu p0
   let p2:=nn (fun hu=>k16 a2 p1 hu)
   let p3:=fun hu=>k212 hu a5
   let p4:=fun hu=>k125 a5 hu
   let p5:=nn (fun hu=>k451 hu p3 p4 a6 a4 p1 a0 a3)
   k97 p2 p5
  have k549:c 40 ≠ 0 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k538 hu a0 a1 a2 a3
   let p1:=fun hu=>k212 hu a2
   let p2:=nn (fun hu=>k53 p0 p1 hu)
   let p3:=fun hu=>k361 hu p2
   let p4:=nn (fun hu=>k31 a1 hu p3)
   let p5:=fun hu=>k148 p4 hu
   let p6:=fun hu=>k320 hu p2
   let p7:=fun hu=>k89 p2 hu
   let p8:=fun hu=>k543 hu p5 p6 p7 a0 a2 a3
   let p9:=fun hu=>k482 hu
   let p10:=nn (fun hu=>k86 p8 hu p9)
   let p11:=fun hu=>k286 hu p10
   let p12:=fun hu=>k253 hu p10
   let p13:=fun hu=>k244 hu p10
   let p14:=fun hu=>k125 a2 hu
   let p15:=nn (fun hu=>k547 hu p11 p12 p13 p5 p6 p7 a0 a1 p14)
   let p16:=fun hu=>k137 hu p15
   let p17:=nn (fun hu=>k18 hu p16 p6)
   let p18:=fun hu=>k255 p17 hu
   let p19:=fun hu=>k108 p17 hu
   let p20:=nn (fun hu=>k80 p19 p5 hu)
   let p21:=fun hu=>k132 hu p20
   let p22:=nn (fun hu=>k529 p10 p21 hu p5)
   let p23:=nn (fun hu=>k537 p22 hu p5 a1)
   let p24:=nn (fun hu=>k546 p23 hu p12)
   let p25:=fun hu=>k196 hu p24
   let p26:=nn (fun hu=>k61 hu p11 p25)
   let p27:=fun hu=>k235 hu p26
   let p28:=fun hu=>k373 hu
   let p29:=fun hu=>k201 hu p24
   let p30:=nn (fun hu=>k21 p28 hu p29)
   let p31:=fun hu=>k304 p30 hu
   let p32:=nn (fun hu=>k39 p27 p31 hu)
   let p33:=fun hu=>k364 hu p32
   let p34:=fun hu=>k218 hu p26
   let p35:=nn (fun hu=>k548 hu p33 p34 p18 p6 a2 a3)
   let p36:=fun hu=>k280 p35 hu
   let p37:=nn (fun hu=>k70 p36 hu p7)
   let p38:=fun hu=>k289 hu p37
   let p39:=fun hu=>k347 p35 hu
   let p40:=fun hu=>k375 hu
   let p41:=nn (fun hu=>k52 p39 p40 hu)
   let p42:=fun hu=>k275 hu p41
   k42 p18 p38 p42
  have k550:c 27 = 1 → c 53 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=fun hu=>k228 a2 hu
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k141 p2 hu
   let p4:=fun hu=>k374 hu
   let p5:=fun hu=>k250 a2 hu
   let p6:=nn (fun hu=>k51 p4 hu p5)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k263 a0 hu
   let p9:=nn (fun hu=>k82 a1 p8 hu)
   let p10:=fun hu=>k323 hu p9
   k81 p3 p7 p10
  have k551:c 26 = 1 → c 26 ≠ 0 → c 33 = 2 → c 14 ≠ 2 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k89 a2 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k320 hu a2
   let p5:=nn (fun hu=>k548 p3 a3 hu a1 p4 a5 a6)
   let p6:=fun hu=>k218 p5 hu
   let p7:=fun hu=>k453 hu p4 a1
   let p8:=nn (fun hu=>k549 hu a4 a5 a6)
   let p9:=fun hu=>k327 hu p8
   let p10:=fun hu=>k316 hu a5
   let p11:=fun hu=>k65 p8 hu
   let p12:=fun hu=>k384 hu p10 p11
   let p13:=nn (fun hu=>k15 p9 p12 hu)
   let p14:=fun hu=>k550 hu p7 p13
   let p15:=fun hu=>k256 hu a0
   let p16:=nn (fun hu=>k18 hu p15 p4)
   let p17:=fun hu=>k108 p16 hu
   let p18:=fun hu=>k361 hu a2
   let p19:=nn (fun hu=>k31 a4 hu p18)
   let p20:=fun hu=>k148 p19 hu
   let p21:=nn (fun hu=>k80 p17 p20 hu)
   let p22:=fun hu=>k225 hu p21
   let p23:=nn (fun hu=>k45 hu p14 p22)
   let p24:=fun hu=>k243 p23 hu
   let p25:=fun hu=>k482 hu
   let p26:=nn (fun hu=>k86 p24 hu p25)
   let p27:=fun hu=>k286 hu p26
   let p28:=nn (fun hu=>k61 p6 p27 hu)
   let p29:=nn (fun hu=>k537 p23 hu p20 a4)
   let p30:=fun hu=>k253 hu p26
   let p31:=nn (fun hu=>k546 p29 hu p30)
   k196 p28 p31
  have k552:c 27 = 0 → c 38 ≠ 0 → c 51 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 p0 hu p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=nn (fun hu=>k61 a1 p3 hu)
   let p5:=nn (fun hu=>k537 a0 hu a2 a3)
   let p6:=fun hu=>k253 hu p2
   let p7:=nn (fun hu=>k546 p5 hu p6)
   k196 p4 p7
  have k553:c 26 ≠ 0 → c 33 = 2 → c 14 ≠ 2 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k361 hu a1
   let p1:=nn (fun hu=>k31 a3 hu p0)
   let p2:=fun hu=>k148 p1 hu
   let p3:=fun hu=>k375 hu
   let p4:=fun hu=>k551 hu a0 a1 a2 a3 a4 a5
   let p5:=nn (fun hu=>k42 a0 p4 hu)
   let p6:=fun hu=>k275 p5 hu
   let p7:=nn (fun hu=>k52 hu p3 p6)
   let p8:=fun hu=>k347 hu p7
   let p9:=fun hu=>k320 hu a1
   let p10:=nn (fun hu=>k548 p8 a2 hu a0 p9 a4 a5)
   let p11:=fun hu=>k218 p10 hu
   let p12:=fun hu=>k552 hu p11 p2 a3
   let p13:=fun hu=>k453 hu p9 a0
   let p14:=nn (fun hu=>k549 hu a3 a4 a5)
   let p15:=fun hu=>k327 hu p14
   let p16:=fun hu=>k316 hu a4
   let p17:=fun hu=>k65 p14 hu
   let p18:=fun hu=>k384 hu p16 p17
   let p19:=nn (fun hu=>k15 p15 p18 hu)
   let p20:=fun hu=>k550 hu p13 p19
   let p21:=nn (fun hu=>k45 p12 p20 hu)
   let p22:=fun hu=>k225 p21 hu
   let p23:=nn (fun hu=>k80 hu p2 p22)
   let p24:=fun hu=>k108 hu p23
   let p25:=fun hu=>k264 p21 hu
   let p26:=nn (fun hu=>k82 p13 hu p25)
   let p27:=fun hu=>k137 hu p26
   k18 p24 p27 p9
  have k554:c 33 = 2 → c 14 ≠ 2 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k549 hu a2 a3 a4)
   let p1:=fun hu=>k306 p0 hu
   let p2:=fun hu=>k125 a3 hu
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=nn (fun hu=>k553 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k44 p4 hu
   let p6:=fun hu=>k288 p4 hu
   let p7:=nn (fun hu=>k483 p3 hu p5 p6)
   let p8:=fun hu=>k129 p7 hu
   let p9:=fun hu=>k255 hu p4
   let p10:=fun hu=>k320 hu a0
   let p11:=nn (fun hu=>k18 p9 hu p10)
   let p12:=fun hu=>k137 p11 hu
   let p13:=fun hu=>k365 hu p4
   let p14:=fun hu=>k378 hu
   let p15:=nn (fun hu=>k40 p13 p14 hu)
   let p16:=fun hu=>k279 p15 hu
   let p17:=nn (fun hu=>k82 hu p12 p16)
   let p18:=fun hu=>k262 hu p17
   let p19:=fun hu=>k361 hu a0
   let p20:=nn (fun hu=>k31 a2 hu p19)
   let p21:=fun hu=>k148 p20 hu
   let p22:=fun hu=>k529 hu p8 p18 p21
   let p23:=fun hu=>k482 hu
   let p24:=nn (fun hu=>k86 hu p22 p23)
   let p25:=fun hu=>k285 hu p24
   let p26:=nn (fun hu=>k467 p3 a1 p6 hu)
   let p27:=fun hu=>k219 p26 hu
   let p28:=fun hu=>k89 a0 hu
   let p29:=nn (fun hu=>k70 p6 hu p28)
   let p30:=fun hu=>k281 hu p29
   let p31:=nn (fun hu=>k23 hu p30 a1)
   let p32:=nn (fun hu=>k522 p31 hu)
   let p33:=fun hu=>k236 p32 hu
   k61 p25 p27 p33
  have k555:c 14 ≠ 2 → c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a2
   let p1:=fun hu=>k554 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k549 hu a1 a2 a3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k125 a2 hu
   let p7:=nn (fun hu=>k76 p5 p6 hu)
   let p8:=fun hu=>k87 p2 hu
   let p9:=nn (fun hu=>k467 p7 a0 p8 hu)
   let p10:=fun hu=>k219 p9 hu
   let p11:=fun hu=>k145 p9 hu
   let p12:=nn (fun hu=>k23 hu p11 a0)
   let p13:=nn (fun hu=>k522 p12 hu)
   let p14:=fun hu=>k236 p13 hu
   let p15:=nn (fun hu=>k61 hu p10 p14)
   let p16:=fun hu=>k285 p15 hu
   let p17:=fun hu=>k482 hu
   let p18:=nn (fun hu=>k86 p16 hu p17)
   let p19:=fun hu=>k17 hu p9
   let p20:=nn (fun hu=>k523 p10 a0 p19 hu)
   let p21:=fun hu=>k129 p20 hu
   let p22:=fun hu=>k67 hu p20
   let p23:=fun hu=>k456 hu a1 p22 p21
   let p24:=nn (fun hu=>k529 p18 p21 hu p23)
   let p25:=fun hu=>k262 p24 hu
   let p26:=fun hu=>k168 hu p7
   let p27:=nn (fun hu=>k70 p8 hu p26)
   let p28:=fun hu=>k289 hu p27
   let p29:=fun hu=>k347 p12 hu
   let p30:=fun hu=>k375 hu
   let p31:=nn (fun hu=>k52 p29 p30 hu)
   let p32:=fun hu=>k275 hu p31
   let p33:=nn (fun hu=>k42 hu p28 p32)
   let p34:=fun hu=>k365 hu p33
   let p35:=fun hu=>k378 hu
   let p36:=nn (fun hu=>k40 p34 p35 hu)
   let p37:=fun hu=>k279 p36 hu
   let p38:=nn (fun hu=>k82 p25 hu p37)
   let p39:=fun hu=>k137 hu p38
   let p40:=fun hu=>k253 hu p18
   let p41:=nn (fun hu=>k77 hu p40 p21)
   let p42:=fun hu=>k130 p41 hu
   let p43:=nn (fun hu=>k80 p42 p23 hu)
   let p44:=fun hu=>k110 hu p43
   k18 p3 p39 p44
  have k556:c 51 = 1 → c 14 = 2 → c 19 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k31 a2 p0 hu)
   let p2:=fun hu=>k361 p1 hu
   let p3:=nn (fun hu=>k53 hu a3 p2)
   let p4:=fun hu=>k318 hu p3
   let p5:=fun hu=>k109 hu a0
   let p6:=nn (fun hu=>k18 p4 p5 hu)
   let p7:=fun hu=>k87 p3 hu
   let p8:=nn (fun hu=>k527 a1 hu p7)
   k257 p6 p8
  have k557:c 27 = 0 → c 51 ≠ 1 → c 23 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 hu
   let p1:=nn (fun hu=>k552 a0 hu a1 a3)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k39 p2 hu a2)
   let p4:=fun hu=>k304 hu p3
   let p5:=nn (fun hu=>k537 a0 hu a1 a3)
   let p6:=fun hu=>k243 a0 hu
   let p7:=fun hu=>k482 hu
   let p8:=nn (fun hu=>k86 p6 hu p7)
   let p9:=fun hu=>k253 hu p8
   let p10:=nn (fun hu=>k546 p5 hu p9)
   let p11:=fun hu=>k201 hu p10
   k21 p0 p4 p11
  have k558:c 9 ≠ 2 → c 27 ≠ 0 → c 51 ≠ 1 → c 26 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k453 hu a0 a3
   let p1:=fun hu=>k550 hu p0 a4
   let p2:=nn (fun hu=>k45 a1 p1 hu)
   let p3:=fun hu=>k225 p2 hu
   let p4:=nn (fun hu=>k80 hu a2 p3)
   let p5:=fun hu=>k108 hu p4
   let p6:=fun hu=>k264 p2 hu
   let p7:=nn (fun hu=>k82 p0 hu p6)
   let p8:=fun hu=>k137 hu p7
   k18 p5 p8 a0
  have k559:c 19 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 hu a1
   let p1:=nn (fun hu=>k555 hu a0 a1 a2)
   let p2:=fun hu=>k556 hu p1 a0 p0
   let p3:=fun hu=>k364 p1 hu
   let p4:=fun hu=>k557 hu p2 p3 a0
   let p5:=fun hu=>k375 hu
   let p6:=fun hu=>k348 p1 hu
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k274 hu p7
   let p9:=nn (fun hu=>k549 hu a0 a1 a2)
   let p10:=fun hu=>k327 hu p9
   let p11:=fun hu=>k316 hu a1
   let p12:=fun hu=>k65 p9 hu
   let p13:=fun hu=>k384 hu p11 p12
   let p14:=nn (fun hu=>k15 p10 p13 hu)
   let p15:=nn (fun hu=>k558 hu p4 p2 p8 p14)
   let p16:=fun hu=>k320 p15 hu
   let p17:=nn (fun hu=>k53 hu p0 p16)
   let p18:=fun hu=>k257 p15 hu
   let p19:=nn (fun hu=>k527 p1 p18 hu)
   k87 p17 p19
  have k560:c 51 ≠ 1 → c 27 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k559 hu a2 a3)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k80 p1 a0 hu)
   let p3:=fun hu=>k110 hu p2
   let p4:=fun hu=>k132 hu p2
   let p5:=fun hu=>k529 hu p4 a1 a0
   let p6:=fun hu=>k482 hu
   let p7:=nn (fun hu=>k86 hu p5 p6)
   let p8:=fun hu=>k359 p0 hu
   let p9:=fun hu=>k212 hu a2
   let p10:=nn (fun hu=>k53 p8 p9 hu)
   let p11:=fun hu=>k89 p10 hu
   let p12:=nn (fun hu=>k543 p7 a0 p3 p11 hu a2 a3)
   let p13:=fun hu=>k327 hu p12
   let p14:=fun hu=>k316 hu a2
   let p15:=fun hu=>k65 p12 hu
   let p16:=fun hu=>k384 hu p14 p15
   let p17:=nn (fun hu=>k15 p13 p16 hu)
   let p18:=nn (fun hu=>k558 p3 a1 a0 hu p17)
   let p19:=fun hu=>k44 p18 hu
   let p20:=fun hu=>k288 p18 hu
   let p21:=fun hu=>k125 a2 hu
   let p22:=fun hu=>k526 hu p19 p20 p21
   let p23:=fun hu=>k306 p12 hu
   let p24:=nn (fun hu=>k76 p23 p21 hu)
   let p25:=fun hu=>k97 hu p24
   let p26:=nn (fun hu=>k16 p22 hu p25)
   let p27:=fun hu=>k145 p26 hu
   let p28:=fun hu=>k527 hu p19 p20
   let p29:=nn (fun hu=>k23 hu p27 p28)
   let p30:=fun hu=>k285 hu p7
   let p31:=fun hu=>k219 p26 hu
   let p32:=nn (fun hu=>k61 p30 p31 hu)
   let p33:=fun hu=>k236 hu p32
   k522 p29 p33
  have k561:c 51 = 1 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k559 hu a1 a2)
   let p2:=fun hu=>k359 p1 hu
   let p3:=fun hu=>k212 hu a1
   let p4:=nn (fun hu=>k53 p2 p3 hu)
   let p5:=fun hu=>k320 hu p4
   let p6:=nn (fun hu=>k18 hu p0 p5)
   let p7:=fun hu=>k255 p6 hu
   let p8:=fun hu=>k131 hu a0
   let p9:=fun hu=>k159 p1 hu
   let p10:=fun hu=>k376 hu
   let p11:=fun hu=>k324 p1 hu
   let p12:=nn (fun hu=>k54 p11 a2 hu)
   let p13:=fun hu=>k222 hu p12
   let p14:=nn (fun hu=>k4 p10 hu p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k66 p9 p15 hu)
   let p17:=fun hu=>k129 p16 hu
   let p18:=nn (fun hu=>k77 hu p8 p17)
   let p19:=fun hu=>k252 p18 hu
   let p20:=fun hu=>k482 hu
   let p21:=nn (fun hu=>k86 p19 hu p20)
   let p22:=fun hu=>k286 hu p21
   let p23:=nn (fun hu=>k546 p16 hu p8)
   let p24:=fun hu=>k196 hu p23
   let p25:=nn (fun hu=>k61 hu p22 p24)
   let p26:=fun hu=>k235 hu p25
   let p27:=fun hu=>k373 hu
   let p28:=fun hu=>k201 hu p23
   let p29:=nn (fun hu=>k21 p27 hu p28)
   let p30:=fun hu=>k304 p29 hu
   let p31:=nn (fun hu=>k39 p26 p30 hu)
   let p32:=fun hu=>k364 hu p31
   let p33:=fun hu=>k218 hu p25
   let p34:=nn (fun hu=>k548 hu p32 p33 p7 p5 a1 a2)
   let p35:=fun hu=>k280 p34 hu
   let p36:=fun hu=>k89 p4 hu
   let p37:=nn (fun hu=>k70 p35 hu p36)
   let p38:=fun hu=>k289 hu p37
   let p39:=fun hu=>k347 p34 hu
   let p40:=fun hu=>k375 hu
   let p41:=nn (fun hu=>k52 p39 p40 hu)
   let p42:=fun hu=>k275 hu p41
   k42 p7 p38 p42
  have k562:c 26 ≠ 0 → c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k561 hu a1 a2
   let p1:=nn (fun hu=>k560 p0 hu a1 a2)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k482 hu
   let p4:=nn (fun hu=>k86 p2 hu p3)
   let p5:=fun hu=>k286 hu p4
   let p6:=nn (fun hu=>k559 hu a1 a2)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k376 hu
   let p9:=fun hu=>k324 p6 hu
   let p10:=nn (fun hu=>k54 p9 a2 hu)
   let p11:=fun hu=>k222 hu p10
   let p12:=nn (fun hu=>k4 p8 hu p11)
   let p13:=fun hu=>k258 p12 hu
   let p14:=nn (fun hu=>k66 p7 p13 hu)
   let p15:=fun hu=>k253 hu p4
   let p16:=nn (fun hu=>k546 p14 hu p15)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k61 hu p5 p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=fun hu=>k373 hu
   let p21:=fun hu=>k201 hu p16
   let p22:=nn (fun hu=>k21 p20 hu p21)
   let p23:=fun hu=>k304 p22 hu
   let p24:=nn (fun hu=>k39 p19 p23 hu)
   let p25:=fun hu=>k364 hu p24
   let p26:=fun hu=>k218 hu p18
   let p27:=fun hu=>k147 p6 hu
   let p28:=nn (fun hu=>k80 p27 p0 hu)
   let p29:=fun hu=>k110 hu p28
   let p30:=nn (fun hu=>k548 hu p25 p26 a0 p29 a1 a2)
   let p31:=fun hu=>k280 p30 hu
   let p32:=fun hu=>k359 p6 hu
   let p33:=fun hu=>k212 hu a1
   let p34:=nn (fun hu=>k53 p32 p33 hu)
   let p35:=fun hu=>k89 p34 hu
   let p36:=nn (fun hu=>k70 p31 hu p35)
   let p37:=fun hu=>k289 hu p36
   let p38:=fun hu=>k347 p30 hu
   let p39:=fun hu=>k375 hu
   let p40:=nn (fun hu=>k52 p38 p39 hu)
   let p41:=fun hu=>k275 hu p40
   k42 a0 p37 p41
  have k563:c 42 = 1 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k562 hu a0 a1)
   let p1:=fun hu=>k255 hu p0
   let p2:=nn (fun hu=>k559 hu a0 a1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k561 hu a0 a1
   let p5:=nn (fun hu=>k80 p3 p4 hu)
   let p6:=fun hu=>k110 hu p5
   let p7:=nn (fun hu=>k18 p1 hu p6)
   let p8:=nn (fun hu=>k560 p4 hu a0 a1)
   let p9:=fun hu=>k262 p8 hu
   let p10:=fun hu=>k365 hu p0
   let p11:=fun hu=>k378 hu
   let p12:=nn (fun hu=>k40 p10 p11 hu)
   let p13:=fun hu=>k279 p12 hu
   let p14:=nn (fun hu=>k82 p9 hu p13)
   k137 p7 p14
  have k564:c 26 = 0 → c 9 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a1)
   let p2:=fun hu=>k319 p1 hu
   let p3:=fun hu=>k288 a0 hu
   let p4:=fun hu=>k466 hu a3 p2 p3
   let p5:=nn (fun hu=>k76 a2 p4 hu)
   let p6:=fun hu=>k44 a0 hu
   let p7:=fun hu=>k527 hu p6 p3
   let p8:=nn (fun hu=>k467 p5 p7 p3 hu)
   let p9:=fun hu=>k145 p8 hu
   let p10:=nn (fun hu=>k23 hu p9 p7)
   let p11:=nn (fun hu=>k522 p10 hu)
   let p12:=nn (fun hu=>k483 p5 hu p6 p3)
   let p13:=fun hu=>k129 p12 hu
   let p14:=fun hu=>k137 p1 hu
   let p15:=fun hu=>k365 hu a0
   let p16:=fun hu=>k378 hu
   let p17:=nn (fun hu=>k40 p15 p16 hu)
   let p18:=fun hu=>k279 p17 hu
   let p19:=nn (fun hu=>k82 hu p14 p18)
   let p20:=fun hu=>k262 hu p19
   let p21:=fun hu=>k109 p1 hu
   let p22:=fun hu=>k529 hu p13 p20 p21
   let p23:=fun hu=>k482 hu
   let p24:=nn (fun hu=>k86 hu p22 p23)
   let p25:=fun hu=>k285 hu p24
   let p26:=fun hu=>k219 p8 hu
   let p27:=nn (fun hu=>k61 p25 p26 hu)
   k236 p11 p27
  have k565:c 27 = 1 → c 7 = 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k122 a0 hu
   let p4:=nn (fun hu=>k385 a1 hu a2 p3)
   let p5:=fun hu=>k333 hu p4
   k534 p2 p5
  have k566:c 51 ≠ 1 → c 27 ≠ 0 → c 26 ≠ 0 → c 9 ≠ 2 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k29 hu a4
   let p1:=fun hu=>k270 a4 hu
   let p2:=fun hu=>k384 hu p0 p1
   let p3:=fun hu=>k558 a3 a1 a0 a2 hu
   let p4:=nn (fun hu=>k15 hu p2 p3)
   let p5:=fun hu=>k565 hu p4 p1
   let p6:=nn (fun hu=>k45 a1 p5 hu)
   let p7:=fun hu=>k225 p6 hu
   let p8:=nn (fun hu=>k80 hu a0 p7)
   let p9:=fun hu=>k108 hu p8
   let p10:=fun hu=>k453 hu a3 a2
   let p11:=fun hu=>k264 p6 hu
   let p12:=nn (fun hu=>k82 p10 hu p11)
   let p13:=fun hu=>k137 hu p12
   k18 p9 p13 a3
  have k567:c 46 = 2 → c 14 ≠ 2 → c 8 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 hu a0
   let p1:=nn (fun hu=>k16 a2 hu p0)
   let p2:=fun hu=>k145 p1 hu
   let p3:=nn (fun hu=>k23 hu p2 a1)
   let p4:=fun hu=>k280 p3 hu
   let p5:=fun hu=>k168 hu a0
   let p6:=nn (fun hu=>k70 p4 hu p5)
   let p7:=fun hu=>k289 hu p6
   let p8:=fun hu=>k347 p3 hu
   let p9:=fun hu=>k375 hu
   let p10:=nn (fun hu=>k52 p8 p9 hu)
   let p11:=fun hu=>k275 hu p10
   k42 a3 p7 p11
  have k568:c 2 = 0 → c 3 ≠ 1 → c 10 ≠ 2 → c 37 ≠ 2 → c 39 ≠ 1 → c 0 ≠ 1 → c 5 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k183 a0 hu
   let p4:=fun hu=>k331 hu a7
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k120 p5 hu
   let p7:=fun hu=>k496 hu p2 p6 p3
   let p8:=nn (fun hu=>k8 p7 a1 hu)
   let p9:=fun hu=>k208 p8 hu
   let p10:=nn (fun hu=>k62 hu a4 p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=fun hu=>k271 a0 hu
   let p13:=nn (fun hu=>k58 p12 hu a3)
   let p14:=fun hu=>k296 hu p13
   let p15:=nn (fun hu=>k12 hu p14 a6)
   let p16:=fun hu=>k150 p15 hu
   let p17:=fun hu=>k448 hu p16 a5 a6
   let p18:=nn (fun hu=>k10 p11 hu p17)
   let p19:=fun hu=>k116 p18 hu
   let p20:=fun hu=>k193 p8 hu
   let p21:=nn (fun hu=>k79 hu p19 p20)
   let p22:=fun hu=>k90 hu p21
   let p23:=fun hu=>k371 hu a7
   let p24:=fun hu=>k292 p18 hu
   let p25:=nn (fun hu=>k25 p16 p24 hu)
   let p26:=fun hu=>k155 p25 hu
   k78 p22 p23 p26
  have k569:c 3 ≠ 1 → c 10 ≠ 2 → c 37 ≠ 2 → c 39 ≠ 1 → c 18 ≠ 1 → c 0 ≠ 1 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k248 hu a6
   let p1:=fun hu=>k568 hu a0 a1 a2 a3 a5 p0 a7
   let p2:=fun hu=>k179 hu a6
   let p3:=nn (fun hu=>k5 p1 hu p2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=nn (fun hu=>k19 hu p4 a1)
   let p6:=fun hu=>k112 p5 hu
   let p7:=nn (fun hu=>k30 p6 a4 hu)
   let p8:=fun hu=>k158 hu p7
   let p9:=nn (fun hu=>k8 hu a0 p8)
   let p10:=fun hu=>k191 p9 hu
   let p11:=fun hu=>k206 p9 hu
   let p12:=nn (fun hu=>k62 p11 a3 hu)
   let p13:=fun hu=>k267 hu p12
   let p14:=fun hu=>k272 p3 hu
   let p15:=nn (fun hu=>k58 hu p14 a2)
   let p16:=fun hu=>k295 hu p15
   let p17:=nn (fun hu=>k12 p16 hu p0)
   let p18:=fun hu=>k151 p17 hu
   let p19:=fun hu=>k336 hu p15
   let p20:=fun hu=>k350 hu a7
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k300 hu p21
   let p23:=nn (fun hu=>k25 hu p18 p22)
   let p24:=fun hu=>k153 p23 hu
   let p25:=fun hu=>k492 hu p13 p18 p24
   let p26:=fun hu=>k371 hu a7
   let p27:=nn (fun hu=>k78 p24 p26 hu)
   let p28:=fun hu=>k92 p27 hu
   k79 p10 p25 p28
  have k570:c 2 = 1 → c 3 = 1 → c 10 ≠ 2 → c 37 ≠ 2 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a3)
   let p2:=fun hu=>k295 hu p1
   let p3:=fun hu=>k248 hu a4
   let p4:=nn (fun hu=>k12 p2 hu p3)
   let p5:=fun hu=>k151 p4 hu
   let p6:=fun hu=>k336 hu p1
   let p7:=fun hu=>k350 hu a5
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k25 hu p5 p9)
   let p11:=fun hu=>k153 p10 hu
   let p12:=fun hu=>k371 hu a5
   let p13:=fun hu=>k173 a0 hu
   let p14:=nn (fun hu=>k19 hu p13 a2)
   let p15:=fun hu=>k112 p14 hu
   let p16:=nn (fun hu=>k493 a1 p15 hu p13)
   let p17:=fun hu=>k7 a0 hu
   let p18:=nn (fun hu=>k499 p16 p13 p17 hu)
   let p19:=fun hu=>k118 p18 hu
   let p20:=fun hu=>k170 a1 hu
   let p21:=nn (fun hu=>k56 p19 p20 hu)
   let p22:=fun hu=>k369 p21 hu
   k78 p11 p12 p22
  have k571:c 29 = 1 → c 20 ≠ 0 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k33 a1 p0 hu)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k242 p1 hu
   let p4:=fun hu=>k302 a0 hu
   let p5:=fun hu=>k233 hu a0
   let p6:=fun hu=>k198 hu a0
   let p7:=nn (fun hu=>k569 hu p2 p3 p4 p5 p6 a2 a3)
   let p8:=fun hu=>k192 p7 hu
   let p9:=fun hu=>k170 p7 hu
   let p10:=fun hu=>k570 hu p7 p2 p3 a2 a3
   let p11:=fun hu=>k179 hu a2
   let p12:=nn (fun hu=>k5 hu p10 p11)
   let p13:=fun hu=>k183 p12 hu
   let p14:=fun hu=>k331 hu a3
   let p15:=nn (fun hu=>k41 p13 p14 hu)
   let p16:=fun hu=>k120 p15 hu
   let p17:=nn (fun hu=>k56 hu p9 p16)
   let p18:=fun hu=>k367 p17 hu
   let p19:=fun hu=>k371 hu a3
   let p20:=nn (fun hu=>k78 p18 p19 hu)
   let p21:=fun hu=>k92 p20 hu
   let p22:=nn (fun hu=>k79 hu p8 p21)
   let p23:=fun hu=>k115 hu p22
   let p24:=fun hu=>k271 p12 hu
   let p25:=nn (fun hu=>k58 p24 hu p3)
   let p26:=fun hu=>k296 hu p25
   let p27:=fun hu=>k248 hu a2
   let p28:=nn (fun hu=>k12 hu p26 p27)
   let p29:=fun hu=>k150 p28 hu
   let p30:=fun hu=>k155 hu p20
   let p31:=nn (fun hu=>k25 p29 hu p30)
   let p32:=fun hu=>k292 hu p31
   let p33:=fun hu=>k448 hu p29 p6 p27
   k10 p23 p32 p33
  have k572:c 37 = 1 → c 15 ≠ 2 → c 50 ≠ 2 → c 36 ≠ 2 → c 25 ≠ 0 → c 10 ≠ 0 → c 29 ≠ 1 → c 20 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k241 hu a0
   let p1:=nn (fun hu=>k33 a7 p0 hu)
   let p2:=fun hu=>k205 p1 hu
   let p3:=nn (fun hu=>k48 hu a6 p2)
   let p4:=fun hu=>k296 hu a0
   let p5:=nn (fun hu=>k12 hu p4 a8)
   let p6:=fun hu=>k150 p5 hu
   let p7:=nn (fun hu=>k25 p6 hu a1)
   let p8:=fun hu=>k292 hu p7
   k497 p3 a3 a2 p8 a5 p0 a4
  have k573:c 37 = 2 → c 20 ≠ 0 → c 45 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k55 hu a3 p0)
   let p2:=fun hu=>k339 p1 hu
   let p3:=fun hu=>k242 hu a0
   let p4:=nn (fun hu=>k33 a1 hu p3)
   let p5:=fun hu=>k100 p4 hu
   k74 p2 p5 a2
  have k574:c 20 = 1 → c 3 = 1 → c 20 ≠ 0 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=fun hu=>k164 a3 hu
   let p2:=fun hu=>k491 hu a2 p0 p1
   let p3:=fun hu=>k241 a0 hu
   let p4:=fun hu=>k350 hu a4
   let p5:=fun hu=>k573 hu a2 p1 p4
   let p6:=nn (fun hu=>k58 hu p3 p5)
   let p7:=fun hu=>k295 hu p6
   let p8:=fun hu=>k248 hu a3
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=nn (fun hu=>k2 p2 p10 hu)
   let p12:=fun hu=>k358 p11 hu
   let p13:=fun hu=>k271 hu p6
   let p14:=fun hu=>k179 hu a3
   let p15:=nn (fun hu=>k5 p13 hu p14)
   let p16:=nn (fun hu=>k570 p15 a1 hu p5 a3 a4)
   let p17:=fun hu=>k182 p16 hu
   let p18:=fun hu=>k353 hu a0
   k503 a1 p12 p17 p2 p18 p0
  have k575:c 3 = 1 → c 20 ≠ 0 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k574 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k33 a1 p0 hu)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k164 a2 hu
   let p4:=fun hu=>k350 hu a3
   let p5:=fun hu=>k573 hu a1 p3 p4
   let p6:=fun hu=>k570 hu a0 p2 p5 a2 a3
   let p7:=fun hu=>k179 hu a2
   let p8:=nn (fun hu=>k5 hu p6 p7)
   let p9:=fun hu=>k271 p8 hu
   let p10:=nn (fun hu=>k58 p9 hu p5)
   let p11:=fun hu=>k170 a0 hu
   let p12:=fun hu=>k183 p8 hu
   let p13:=fun hu=>k331 hu a3
   let p14:=nn (fun hu=>k41 p12 p13 hu)
   let p15:=fun hu=>k120 p14 hu
   let p16:=nn (fun hu=>k56 hu p11 p15)
   let p17:=fun hu=>k367 p16 hu
   let p18:=fun hu=>k371 hu a3
   let p19:=nn (fun hu=>k78 p17 p18 hu)
   let p20:=fun hu=>k155 hu p19
   let p21:=fun hu=>k92 p19 hu
   let p22:=fun hu=>k172 p8 hu
   let p23:=fun hu=>k571 hu a1 a2 a3
   let p24:=fun hu=>k248 hu a2
   k572 p10 p20 p21 p15 p12 p22 p23 a1 p24
  have k576:c 2 = 0 → c 18 ≠ 0 → c 10 ≠ 2 → c 3 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k183 a0 hu
   let p4:=nn (fun hu=>k41 p3 a4 hu)
   let p5:=fun hu=>k120 p4 hu
   let p6:=fun hu=>k496 hu p2 p5 p3
   let p7:=nn (fun hu=>k8 p6 a3 hu)
   let p8:=fun hu=>k113 p1 hu
   let p9:=nn (fun hu=>k30 a1 p8 hu)
   k158 p7 p9
  have k577:c 20 = 2 → c 20 ≠ 0 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k575 hu a1 a2 a3
   let p1:=fun hu=>k571 hu a1 a2 a3
   let p2:=fun hu=>k205 a0 hu
   let p3:=nn (fun hu=>k48 hu p1 p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=fun hu=>k232 hu p3
   let p6:=fun hu=>k354 hu a0
   let p7:=fun hu=>k331 hu a3
   let p8:=fun hu=>k576 hu p5 p6 p0 p7
   let p9:=fun hu=>k179 hu a2
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k272 p10 hu
   let p12:=fun hu=>k242 a0 hu
   let p13:=nn (fun hu=>k58 hu p11 p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k248 hu a2
   let p16:=nn (fun hu=>k12 p14 hu p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k2 p4 p17 hu)
   let p19:=fun hu=>k358 p18 hu
   let p20:=fun hu=>k151 p16 hu
   let p21:=fun hu=>k336 hu p13
   let p22:=fun hu=>k350 hu a3
   let p23:=nn (fun hu=>k55 p21 p22 hu)
   let p24:=fun hu=>k300 hu p23
   let p25:=nn (fun hu=>k25 hu p20 p24)
   let p26:=fun hu=>k153 p25 hu
   let p27:=fun hu=>k492 hu p19 p20 p26
   let p28:=fun hu=>k301 p3 hu
   let p29:=fun hu=>k494 hu p27 p28 p19
   let p30:=nn (fun hu=>k8 hu p0 p29)
   let p31:=fun hu=>k191 p30 hu
   let p32:=fun hu=>k371 hu a3
   let p33:=nn (fun hu=>k78 p26 p32 hu)
   let p34:=fun hu=>k92 p33 hu
   k79 p31 p27 p34
  have k578:c 20 ≠ 0 → c 22 = 2 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k575 hu a0 a1 a2
   let p1:=fun hu=>k571 hu a0 a1 a2
   let p2:=fun hu=>k164 a1 hu
   let p3:=fun hu=>k491 hu a0 p1 p2
   let p4:=fun hu=>k577 hu a0 a1 a2
   let p5:=nn (fun hu=>k33 a0 hu p4)
   let p6:=fun hu=>k241 p5 hu
   let p7:=fun hu=>k350 hu a2
   let p8:=fun hu=>k573 hu a0 p2 p7
   let p9:=nn (fun hu=>k58 hu p6 p8)
   let p10:=fun hu=>k295 hu p9
   let p11:=fun hu=>k248 hu a1
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k216 hu p12
   let p14:=nn (fun hu=>k2 p3 p13 hu)
   let p15:=fun hu=>k358 p14 hu
   let p16:=fun hu=>k151 p12 hu
   let p17:=fun hu=>k336 hu p9
   let p18:=nn (fun hu=>k55 p17 p7 hu)
   let p19:=fun hu=>k300 hu p18
   let p20:=nn (fun hu=>k25 hu p16 p19)
   let p21:=fun hu=>k153 p20 hu
   let p22:=fun hu=>k492 hu p15 p16 p21
   let p23:=fun hu=>k199 p14 hu
   let p24:=nn (fun hu=>k48 hu p1 p23)
   let p25:=fun hu=>k301 p24 hu
   let p26:=fun hu=>k494 hu p22 p25 p15
   let p27:=nn (fun hu=>k8 hu p0 p26)
   let p28:=fun hu=>k371 hu a2
   let p29:=nn (fun hu=>k78 p21 p28 hu)
   let p30:=fun hu=>k92 p29 hu
   let p31:=nn (fun hu=>k79 hu p22 p30)
   k191 p27 p31
  have k579:c 37 = 1 → c 18 ≠ 0 → c 3 ≠ 1 → c 0 ≠ 1 → c 29 ≠ 0 → c 5 ≠ 2 → c 2 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a6)
   let p2:=nn (fun hu=>k576 p1 a1 hu a2 a7)
   let p3:=fun hu=>k114 p2 hu
   let p4:=nn (fun hu=>k30 a1 hu p3)
   let p5:=fun hu=>k296 hu a0
   let p6:=nn (fun hu=>k12 hu p5 a5)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k2 p7 a3 hu)
   let p9:=fun hu=>k199 p8 hu
   let p10:=nn (fun hu=>k48 a4 hu p9)
   k233 p4 p10
  have k580:c 29 = 2 → c 4 ≠ 2 → c 39 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 hu a0
   let p1:=nn (fun hu=>k2 hu a3 p0)
   let p2:=fun hu=>k356 p1 hu
   let p3:=fun hu=>k303 a0 hu
   let p4:=nn (fun hu=>k62 a2 hu p3)
   let p5:=fun hu=>k266 hu p4
   k10 p2 p5 a1
  have k581:c 3 = 0 → c 3 ≠ 1 → c 0 ≠ 1 → c 10 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 20 ≠ 1 → c 5 ≠ 2 → c 2 ≠ 2 → c 45 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=fun hu=>k579 hu p0 a1 a2 a5 a7 a8 a10
   let p2:=nn (fun hu=>k58 a4 p1 hu)
   let p3:=nn (fun hu=>k486 p2 a6 a9 hu)
   let p4:=fun hu=>k298 hu p3
   let p5:=fun hu=>k448 hu p4 a2 a7
   let p6:=fun hu=>k206 a0 hu
   let p7:=fun hu=>k580 hu p5 p6 a2
   let p8:=nn (fun hu=>k48 a5 hu p7)
   let p9:=fun hu=>k233 hu p8
   let p10:=nn (fun hu=>k30 p0 p9 hu)
   let p11:=fun hu=>k114 hu p10
   let p12:=fun hu=>k576 hu p0 p11 a1 a10
   let p13:=nn (fun hu=>k5 p12 hu a8)
   let p14:=nn (fun hu=>k19 a3 hu p11)
   k173 p13 p14
  have k582:c 15 = 0 → c 37 ≠ 0 → c 20 ≠ 1 → c 5 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 hu a0
   let p1:=nn (fun hu=>k12 p0 hu a3)
   let p2:=fun hu=>k298 a0 hu
   let p3:=fun hu=>k486 hu a2 a4 p2
   let p4:=nn (fun hu=>k58 a1 hu p3)
   k296 p1 p4
  have k583:c 4 = 1 → c 50 ≠ 2 → c 15 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a1)
   let p2:=fun hu=>k90 hu p1
   let p3:=fun hu=>k292 a0 hu
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k155 p4 hu
   k78 p2 a3 p5
  have k584:c 3 = 2 → c 4 ≠ 2 → c 15 ≠ 0 → c 0 ≠ 1 → c 29 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k583 hu p0 a2 a5
   let p2:=nn (fun hu=>k10 hu p1 a1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k580 hu a1 p3 a3
   let p5:=nn (fun hu=>k48 a4 hu p4)
   let p6:=fun hu=>k208 a0 hu
   let p7:=nn (fun hu=>k62 p3 hu p6)
   k302 p5 p7
  have k585:c 3 ≠ 1 → c 3 ≠ 2 → c 0 ≠ 1 → c 10 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 20 ≠ 1 → c 5 ≠ 2 → c 2 ≠ 2 → c 45 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k8 hu a0 a1)
   k581 p0 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have k586:c 25 = 0 → c 21 ≠ 1 → c 10 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a3)
   let p2:=fun hu=>k173 p1 hu
   let p3:=fun hu=>k342 hu a0
   let p4:=nn (fun hu=>k36 p3 a1 hu)
   let p5:=fun hu=>k182 hu p4
   k19 a2 p2 p5
  have k587:c 22 = 2 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k578 hu a0 a1)
   let p1:=fun hu=>k240 p0 hu
   let p2:=fun hu=>k34 p0 hu
   let p3:=fun hu=>k248 hu a0
   let p4:=fun hu=>k164 a0 hu
   let p5:=fun hu=>k582 hu p1 p2 p3 p4
   let p6:=fun hu=>k99 p0 hu
   let p7:=nn (fun hu=>k74 p6 hu p4)
   let p8:=fun hu=>k310 hu p7
   let p9:=fun hu=>k448 hu p5 p8 p3
   let p10:=fun hu=>k203 p0 hu
   let p11:=fun hu=>k371 hu a1
   let p12:=fun hu=>k584 hu p9 p5 p8 p10 p11
   let p13:=fun hu=>k352 hu p0
   let p14:=fun hu=>k179 hu a0
   let p15:=fun hu=>k331 hu a1
   let p16:=nn (fun hu=>k585 hu p12 p8 p13 p1 p10 p2 p3 p14 p4 p15)
   let p17:=fun hu=>k170 p16 hu
   let p18:=fun hu=>k189 p16 hu
   let p19:=fun hu=>k586 hu p18 p13 p14
   let p20:=nn (fun hu=>k41 p19 p15 hu)
   let p21:=fun hu=>k120 p20 hu
   let p22:=nn (fun hu=>k56 hu p17 p21)
   let p23:=fun hu=>k367 p22 hu
   let p24:=nn (fun hu=>k78 p23 p11 hu)
   let p25:=fun hu=>k92 p24 hu
   let p26:=fun hu=>k583 hu p25 p5 p11
   let p27:=nn (fun hu=>k10 hu p26 p9)
   let p28:=fun hu=>k192 p16 hu
   let p29:=nn (fun hu=>k79 hu p28 p25)
   k115 p27 p29
  have k588:c 2 ≠ 2 → c 3 = 1 → c 20 = 0 → c 5 ≠ 0 → c 2 ≠ 0 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k240 a2 hu
   let p1:=nn (fun hu=>k5 a4 hu a0)
   let p2:=fun hu=>k272 p1 hu
   let p3:=nn (fun hu=>k58 p0 p2 hu)
   let p4:=fun hu=>k338 hu p3
   let p5:=nn (fun hu=>k55 hu a6 p4)
   let p6:=fun hu=>k298 hu p5
   let p7:=fun hu=>k297 hu p3
   let p8:=nn (fun hu=>k12 a3 hu p7)
   let p9:=fun hu=>k151 p8 hu
   let p10:=nn (fun hu=>k25 p6 p9 hu)
   let p11:=fun hu=>k170 a1 hu
   let p12:=fun hu=>k189 a1 hu
   let p13:=fun hu=>k352 hu a2
   let p14:=fun hu=>k586 hu p12 p13 a0
   let p15:=nn (fun hu=>k41 p14 a7 hu)
   let p16:=fun hu=>k120 p15 hu
   let p17:=nn (fun hu=>k56 hu p11 p16)
   let p18:=fun hu=>k367 p17 hu
   let p19:=nn (fun hu=>k78 p18 a5 hu)
   k155 p10 p19
  have k589:c 3 = 1 → c 20 = 0 → c 22 = 0 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu a2
   let p1:=fun hu=>k177 hu a2
   let p2:=nn (fun hu=>k588 hu a0 a1 p0 p1 a3 a4 a5)
   let p3:=fun hu=>k185 p2 hu
   let p4:=nn (fun hu=>k41 hu a5 p3)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k170 a0 hu
   let p7:=nn (fun hu=>k56 p5 p6 hu)
   let p8:=fun hu=>k369 p7 hu
   let p9:=nn (fun hu=>k78 hu a3 p8)
   let p10:=fun hu=>k153 hu p9
   let p11:=fun hu=>k240 a1 hu
   let p12:=fun hu=>k273 p2 hu
   let p13:=nn (fun hu=>k58 p11 hu p12)
   let p14:=fun hu=>k296 hu p13
   let p15:=nn (fun hu=>k12 p0 p14 hu)
   let p16:=fun hu=>k152 p15 hu
   let p17:=nn (fun hu=>k25 p10 hu p16)
   let p18:=fun hu=>k292 hu p17
   let p19:=fun hu=>k90 p9 hu
   let p20:=fun hu=>k192 a0 hu
   let p21:=nn (fun hu=>k79 p19 p20 hu)
   let p22:=fun hu=>k117 hu p21
   let p23:=nn (fun hu=>k10 hu p18 p22)
   let p24:=fun hu=>k356 hu p23
   let p25:=fun hu=>k217 hu p15
   let p26:=nn (fun hu=>k2 p24 hu p25)
   let p27:=fun hu=>k35 a1 hu
   let p28:=fun hu=>k265 p23 hu
   let p29:=fun hu=>k9 a0 hu
   let p30:=nn (fun hu=>k414 a2 hu p27 p11 p28 p14 p29)
   k198 p26 p30
  have k590:c 2 = 2 → c 3 ≠ 1 → c 10 ≠ 0 → c 37 ≠ 0 → c 20 ≠ 2 → c 20 ≠ 1 → c 22 = 0 → c 49 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k41 hu a8 p0)
   let p2:=fun hu=>k342 hu p1
   let p3:=fun hu=>k174 a0 hu
   let p4:=nn (fun hu=>k19 a2 hu p3)
   let p5:=fun hu=>k181 p4 hu
   let p6:=nn (fun hu=>k36 p2 p5 hu)
   let p7:=fun hu=>k190 hu p6
   let p8:=nn (fun hu=>k8 hu a1 p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=fun hu=>k273 a0 hu
   let p11:=nn (fun hu=>k58 a3 hu p10)
   let p12:=fun hu=>k296 hu p11
   let p13:=nn (fun hu=>k414 a6 hu a4 a3 p9 p12 p7)
   let p14:=fun hu=>k198 hu p13
   let p15:=fun hu=>k246 hu a6
   let p16:=nn (fun hu=>k12 p15 p12 hu)
   let p17:=fun hu=>k217 hu p16
   let p18:=nn (fun hu=>k2 hu p14 p17)
   let p19:=fun hu=>k7 hu a0
   let p20:=fun hu=>k118 p1 hu
   let p21:=nn (fun hu=>k433 p18 p3 a1 p19 a5 p20 hu p0)
   let p22:=fun hu=>k292 p21 hu
   let p23:=fun hu=>k152 p16 hu
   let p24:=nn (fun hu=>k25 hu p22 p23)
   let p25:=fun hu=>k153 p24 hu
   let p26:=fun hu=>k191 p8 hu
   let p27:=fun hu=>k116 p21 hu
   let p28:=nn (fun hu=>k79 p26 p27 hu)
   let p29:=fun hu=>k92 hu p28
   k78 p25 a7 p29
  have k591:c 20 = 0 → c 22 = 0 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k589 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k240 a0 hu
   let p2:=fun hu=>k177 hu a1
   let p3:=fun hu=>k352 hu a0
   let p4:=fun hu=>k35 a0 hu
   let p5:=fun hu=>k34 a0 hu
   let p6:=fun hu=>k590 hu p0 p3 p1 p4 p5 a1 a2 a4
   let p7:=nn (fun hu=>k5 p2 hu p6)
   let p8:=fun hu=>k272 p7 hu
   let p9:=nn (fun hu=>k58 p1 p8 hu)
   let p10:=fun hu=>k338 hu p9
   let p11:=nn (fun hu=>k55 hu a3 p10)
   let p12:=fun hu=>k298 hu p11
   let p13:=fun hu=>k246 hu a1
   let p14:=fun hu=>k297 hu p9
   let p15:=nn (fun hu=>k12 p13 hu p14)
   let p16:=fun hu=>k216 hu p15
   let p17:=fun hu=>k448 hu p12 p16 p14
   let p18:=fun hu=>k203 a0 hu
   let p19:=fun hu=>k584 hu p17 p12 p16 p18 a2
   let p20:=nn (fun hu=>k8 hu p0 p19)
   let p21:=fun hu=>k156 p20 hu
   let p22:=fun hu=>k173 p7 hu
   let p23:=nn (fun hu=>k19 p3 p22 hu)
   let p24:=fun hu=>k114 p23 hu
   let p25:=nn (fun hu=>k30 p21 hu p24)
   let p26:=fun hu=>k206 p20 hu
   let p27:=fun hu=>k580 hu p17 p26 p16
   let p28:=nn (fun hu=>k48 p18 hu p27)
   k233 p25 p28
  have k592:c 15 ≠ 0 → c 0 ≠ 1 → c 15 ≠ 1 → c 5 ≠ 2 → c 37 ≠ 1 → c 3 ≠ 1 → c 20 ≠ 0 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k25 a0 a2 hu)
   let p1:=fun hu=>k300 p0 hu
   let p2:=nn (fun hu=>k55 hu a8 p1)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k58 p3 a4 hu)
   let p5:=nn (fun hu=>k573 p4 a6 hu a8)
   let p6:=fun hu=>k311 hu p5
   let p7:=nn (fun hu=>k2 hu a1 p6)
   let p8:=fun hu=>k197 p7 hu
   let p9:=fun hu=>k242 hu p4
   let p10:=nn (fun hu=>k33 a6 hu p9)
   let p11:=fun hu=>k204 p10 hu
   let p12:=nn (fun hu=>k48 p8 p11 hu)
   let p13:=fun hu=>k293 hu p0
   let p14:=fun hu=>k584 hu p13 a0 a1 p8 a7
   let p15:=nn (fun hu=>k8 hu a5 p14)
   let p16:=fun hu=>k206 p15 hu
   k580 p12 p13 p16 a1
  have k593:c 3 = 0 → c 45 ≠ 2 → c 50 ≠ 2 → c 49 ≠ 0 → c 0 ≠ 1 → c 15 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k79 p0 hu a2)
   let p2:=nn (fun hu=>k492 p1 hu a5 a3)
   let p3:=fun hu=>k358 hu p2
   let p4:=nn (fun hu=>k2 hu a4 p3)
   let p5:=fun hu=>k206 a0 hu
   let p6:=fun hu=>k267 p2 hu
   let p7:=nn (fun hu=>k62 p5 hu p6)
   let p8:=fun hu=>k302 hu p7
   k491 p4 a6 p8 a1
  have k594:c 5 ≠ 2 → c 2 = 1 → c 3 ≠ 1 → c 20 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 0 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k12 a4 hu a0)
   let p1:=fun hu=>k216 hu p0
   let p2:=fun hu=>k151 p0 hu
   let p3:=fun hu=>k272 a1 hu
   let p4:=nn (fun hu=>k592 hu p1 p2 a0 p3 a2 a3 a6 a7)
   let p5:=fun hu=>k298 p4 hu
   let p6:=nn (fun hu=>k55 p5 a7 hu)
   let p7:=fun hu=>k341 p6 hu
   let p8:=fun hu=>k153 p4 hu
   let p9:=nn (fun hu=>k78 p8 a6 hu)
   let p10:=fun hu=>k92 p9 hu
   let p11:=fun hu=>k593 hu p7 p10 p8 p1 p2 a3
   let p12:=nn (fun hu=>k8 p11 a2 hu)
   let p13:=fun hu=>k173 a1 hu
   let p14:=nn (fun hu=>k74 a5 hu p7)
   let p15:=fun hu=>k100 hu p14
   let p16:=nn (fun hu=>k33 a3 p15 hu)
   let p17:=fun hu=>k354 hu p16
   let p18:=nn (fun hu=>k19 hu p13 p17)
   let p19:=fun hu=>k112 p18 hu
   let p20:=fun hu=>k158 p12 hu
   let p21:=nn (fun hu=>k30 p19 hu p20)
   let p22:=fun hu=>k233 p21 hu
   let p23:=fun hu=>k491 hu a3 p22 p7
   let p24:=nn (fun hu=>k2 p23 p1 hu)
   let p25:=fun hu=>k358 p24 hu
   let p26:=fun hu=>k492 hu p25 p2 p8
   let p27:=fun hu=>k205 p16 hu
   let p28:=nn (fun hu=>k48 hu p22 p27)
   let p29:=fun hu=>k301 p28 hu
   k494 p12 p26 p29 p25
  have k595:c 2 = 1 → c 3 ≠ 1 → c 20 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k594 hu a0 a1 a2 a3 a4 a6 a7)
   let p2:=fun hu=>k297 p1 hu
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k336 hu p3
   let p5:=nn (fun hu=>k55 p4 a7 hu)
   let p6:=fun hu=>k341 p5 hu
   let p7:=nn (fun hu=>k74 a4 hu p6)
   let p8:=fun hu=>k13 hu p1
   let p9:=nn (fun hu=>k413 p7 hu p8 a5)
   let p10:=fun hu=>k356 p9 hu
   let p11:=fun hu=>k173 a0 hu
   let p12:=fun hu=>k100 hu p7
   let p13:=nn (fun hu=>k33 a2 p12 hu)
   let p14:=fun hu=>k354 hu p13
   let p15:=nn (fun hu=>k19 hu p11 p14)
   let p16:=fun hu=>k112 p15 hu
   let p17:=nn (fun hu=>k491 p9 a2 hu p6)
   let p18:=fun hu=>k233 hu p17
   let p19:=nn (fun hu=>k30 p16 p18 hu)
   let p20:=fun hu=>k158 hu p19
   let p21:=nn (fun hu=>k8 hu a1 p20)
   let p22:=fun hu=>k206 p21 hu
   let p23:=fun hu=>k302 p17 hu
   let p24:=nn (fun hu=>k62 p22 p23 hu)
   let p25:=fun hu=>k267 hu p24
   let p26:=nn (fun hu=>k10 p10 hu p25)
   let p27:=fun hu=>k292 p26 hu
   let p28:=fun hu=>k152 p1 hu
   let p29:=nn (fun hu=>k25 hu p27 p28)
   let p30:=fun hu=>k153 p29 hu
   let p31:=fun hu=>k191 p21 hu
   let p32:=fun hu=>k116 p26 hu
   let p33:=nn (fun hu=>k79 p31 p32 hu)
   let p34:=fun hu=>k92 hu p33
   k78 p30 a6 p34
  have k596:c 15 = 0 → c 36 ≠ 0 → c 25 ≠ 2 → c 10 ≠ 2 → c 3 ≠ 1 → c 20 ≠ 0 → c 45 ≠ 0 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k55 p0 a8 hu)
   let p2:=fun hu=>k341 p1 hu
   let p3:=fun hu=>k153 a0 hu
   let p4:=nn (fun hu=>k78 p3 a7 hu)
   let p5:=fun hu=>k92 p4 hu
   let p6:=nn (fun hu=>k74 a6 hu p2)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k26 a0 hu
   let p9:=fun hu=>k593 hu p2 p5 p3 p7 p8 a5
   let p10:=nn (fun hu=>k8 p9 a4 hu)
   let p11:=fun hu=>k208 p10 hu
   let p12:=fun hu=>k432 hu p11 a3 a4 a1 a2
   let p13:=fun hu=>k491 hu a5 p12 p2
   let p14:=nn (fun hu=>k2 p13 p7 hu)
   let p15:=fun hu=>k358 p14 hu
   let p16:=fun hu=>k492 hu p15 p8 p3
   let p17:=fun hu=>k100 hu p6
   let p18:=nn (fun hu=>k33 a5 p17 hu)
   let p19:=fun hu=>k205 p18 hu
   let p20:=nn (fun hu=>k48 hu p12 p19)
   let p21:=fun hu=>k301 p20 hu
   k494 p10 p16 p21 p15
  have k597:c 35 = 2 → c 0 ≠ 0 → c 15 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=nn (fun hu=>k74 a3 hu p0)
   let p2:=fun hu=>k300 hu a0
   let p3:=nn (fun hu=>k25 a2 hu p2)
   let p4:=fun hu=>k151 hu p3
   k413 p1 a1 p4 a4
  have k598:c 0 ≠ 0 → c 15 ≠ 0 → c 37 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k597 hu a0 a1 a4 a5
   let p1:=nn (fun hu=>k55 hu a6 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=nn (fun hu=>k58 p2 hu a2)
   let p4:=fun hu=>k241 hu p3
   let p5:=nn (fun hu=>k33 a3 p4 hu)
   let p6:=fun hu=>k296 hu p3
   let p7:=fun hu=>k413 hu a0 p6 a5
   let p8:=nn (fun hu=>k74 a4 p7 hu)
   k101 p5 p8
  have k599:c 35 ≠ 2 → c 0 = 0 → c 36 ≠ 0 → c 37 ≠ 2 → c 25 ≠ 2 → c 10 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 1 → c 5 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k55 hu a9 a0)
   let p1:=fun hu=>k336 p0 hu
   let p2:=nn (fun hu=>k58 p1 hu a3)
   let p3:=fun hu=>k241 hu p2
   let p4:=nn (fun hu=>k435 p1 a3 hu a8 a0)
   let p5:=fun hu=>k292 hu p4
   k433 a1 a5 a7 a6 p3 a2 p5 a4
  have k600:c 3 ≠ 1 → c 20 ≠ 0 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k595 hu a0 a1 a2 a4 a5 a6 a7
   let p1:=nn (fun hu=>k5 a3 p0 hu)
   let p2:=fun hu=>k185 p1 hu
   let p3:=nn (fun hu=>k41 hu a8 p2)
   let p4:=fun hu=>k118 p3 hu
   let p5:=fun hu=>k174 p1 hu
   let p6:=fun hu=>k596 hu p4 p2 p5 a0 a1 a4 a6 a7
   let p7:=fun hu=>k273 p1 hu
   let p8:=nn (fun hu=>k598 hu p6 p7 a1 a4 a5 a7)
   let p9:=nn (fun hu=>k599 hu p8 p4 p7 p2 p5 p0 a0 a2 a7)
   let p10:=fun hu=>k341 p9 hu
   let p11:=nn (fun hu=>k74 a4 hu p10)
   let p12:=fun hu=>k100 hu p11
   let p13:=fun hu=>k300 hu p9
   let p14:=nn (fun hu=>k25 p6 hu p13)
   let p15:=fun hu=>k292 hu p14
   k433 p8 p5 a0 p0 p12 p4 p15 p2
  have k601:c 35 = 2 → c 15 ≠ 0 → c 50 ≠ 1 → c 21 ≠ 1 → c 36 ≠ 1 → c 20 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k597 a0 hu a1 a7 a8)
   let p1:=fun hu=>k356 p0 hu
   let p2:=fun hu=>k300 hu a0
   let p3:=nn (fun hu=>k25 a1 hu p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=nn (fun hu=>k10 p1 p4 hu)
   let p6:=fun hu=>k117 p5 hu
   let p7:=nn (fun hu=>k79 hu a2 p6)
   let p8:=fun hu=>k90 hu p7
   let p9:=nn (fun hu=>k78 p8 a9 hu)
   let p10:=fun hu=>k369 hu p9
   let p11:=nn (fun hu=>k56 hu a4 p10)
   let p12:=fun hu=>k118 hu p11
   let p13:=nn (fun hu=>k41 p12 a10 hu)
   let p14:=fun hu=>k344 hu p13
   let p15:=nn (fun hu=>k36 hu a3 p14)
   let p16:=fun hu=>k180 hu p15
   let p17:=fun hu=>k185 hu p13
   let p18:=nn (fun hu=>k5 a6 hu p17)
   let p19:=fun hu=>k173 p18 hu
   let p20:=fun hu=>k341 a0 hu
   let p21:=nn (fun hu=>k74 a7 hu p20)
   let p22:=fun hu=>k100 hu p21
   let p23:=nn (fun hu=>k33 a5 p22 hu)
   let p24:=fun hu=>k354 hu p23
   k19 p16 p19 p24
  have k602:c 25 = 2 → c 10 ≠ 2 → c 21 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a0
   let p1:=nn (fun hu=>k36 hu a2 p0)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k5 a3 hu p3)
   let p5:=fun hu=>k173 p4 hu
   k19 p2 p5 a1
  have k603:c 25 ≠ 2 → c 4 ≠ 0 → c 35 ≠ 2 → c 20 ≠ 0 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k600 hu a3 a4 a5 a6 a7 a8 a9 a10)
   let p1:=nn (fun hu=>k41 hu a10 a0)
   let p2:=fun hu=>k118 p1 hu
   let p3:=fun hu=>k170 p0 hu
   let p4:=nn (fun hu=>k56 p2 p3 hu)
   let p5:=fun hu=>k369 p4 hu
   let p6:=nn (fun hu=>k78 hu a8 p5)
   let p7:=fun hu=>k90 p6 hu
   let p8:=fun hu=>k192 p0 hu
   let p9:=nn (fun hu=>k79 p7 p8 hu)
   let p10:=fun hu=>k117 hu p9
   let p11:=nn (fun hu=>k10 a1 hu p10)
   let p12:=fun hu=>k292 p11 hu
   let p13:=fun hu=>k436 hu p12 a4 a5 a6 a2
   let p14:=nn (fun hu=>k402 p0 a5 p13 hu a0)
   let p15:=nn (fun hu=>k55 hu a9 a2)
   let p16:=fun hu=>k336 p15 hu
   let p17:=nn (fun hu=>k435 p16 hu p12 a4 a2)
   let p18:=nn (fun hu=>k573 p17 a3 hu a9)
   let p19:=fun hu=>k9 p0 hu
   let p20:=nn (fun hu=>k398 p17 hu p18 p19 a7 a0)
   k234 p14 p20
  have k604:c 0 = 0 → c 15 ≠ 0 → c 20 ≠ 0 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=nn (fun hu=>k600 hu a2 a3 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k192 p1 hu
   let p4:=fun hu=>k189 p1 hu
   let p5:=fun hu=>k601 hu a1 p3 p4 p2 a2 a4 a5 a6 a7 a9
   let p6:=nn (fun hu=>k603 hu p0 p5 a2 a3 a4 a5 a6 a7 a8 a9)
   let p7:=fun hu=>k120 p6 hu
   let p8:=nn (fun hu=>k56 hu p2 p7)
   let p9:=fun hu=>k367 p8 hu
   let p10:=nn (fun hu=>k78 p9 a7 hu)
   let p11:=fun hu=>k92 p10 hu
   let p12:=fun hu=>k583 hu p11 a1 a7
   let p13:=fun hu=>k3 a0 hu
   let p14:=nn (fun hu=>k55 hu a8 p5)
   let p15:=fun hu=>k336 p14 hu
   let p16:=fun hu=>k185 hu p6
   let p17:=nn (fun hu=>k5 a4 hu p16)
   let p18:=fun hu=>k272 p17 hu
   let p19:=nn (fun hu=>k58 p15 p18 hu)
   let p20:=fun hu=>k297 hu p19
   let p21:=fun hu=>k448 hu a1 p13 p20
   k10 p0 p12 p21
  have k605:c 15 ≠ 0 → c 25 ≠ 1 → c 20 ≠ 0 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k604 hu a0 a2 a3 a4 a5 a6 a7 a8 a1
   let p1:=nn (fun hu=>k598 p0 a0 hu a2 a5 a6 a8)
   let p2:=fun hu=>k297 hu p1
   let p3:=nn (fun hu=>k12 a3 hu p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k573 p1 a2 hu a8)
   let p6:=fun hu=>k311 hu p5
   k2 p0 p4 p6
  have k606:c 20 ≠ 0 → c 25 ≠ 1 → c 5 ≠ 0 → c 2 ≠ 0 → c 45 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k600 hu a0 a2 a3 a4 a5 a6 a7 a1)
   let p1:=fun hu=>k170 p0 hu
   let p2:=nn (fun hu=>k605 hu a1 a0 a2 a3 a4 a5 a6 a7)
   let p3:=fun hu=>k153 p2 hu
   let p4:=nn (fun hu=>k78 p3 a6 hu)
   let p5:=fun hu=>k369 hu p4
   let p6:=nn (fun hu=>k56 hu p1 p5)
   let p7:=fun hu=>k118 hu p6
   let p8:=nn (fun hu=>k41 p7 a1 hu)
   let p9:=fun hu=>k298 p2 hu
   let p10:=nn (fun hu=>k55 p9 a7 hu)
   let p11:=fun hu=>k341 p10 hu
   let p12:=nn (fun hu=>k74 a4 hu p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=nn (fun hu=>k33 a0 p13 hu)
   let p15:=fun hu=>k354 hu p14
   let p16:=fun hu=>k189 p0 hu
   k602 p8 p15 p16 a3
  have k607:c 51 = 1 → c 26 ≠ 0 → c 41 ≠ 1 → c 40 ≠ 2 → c 19 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k131 hu a0
   let p1:=fun hu=>k148 hu a0
   let p2:=nn (fun hu=>k31 hu p1 a4)
   let p3:=fun hu=>k159 p2 hu
   let p4:=nn (fun hu=>k66 p3 a2 hu)
   let p5:=fun hu=>k129 p4 hu
   let p6:=nn (fun hu=>k77 hu p0 p5)
   let p7:=fun hu=>k252 p6 hu
   let p8:=fun hu=>k478 a2 hu
   let p9:=nn (fun hu=>k86 p7 hu p8)
   let p10:=fun hu=>k286 hu p9
   let p11:=nn (fun hu=>k546 p4 hu p0)
   let p12:=fun hu=>k196 hu p11
   let p13:=nn (fun hu=>k61 hu p10 p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k373 hu
   let p16:=fun hu=>k201 hu p11
   let p17:=nn (fun hu=>k21 p15 hu p16)
   let p18:=fun hu=>k304 p17 hu
   let p19:=nn (fun hu=>k39 p14 p18 hu)
   let p20:=fun hu=>k364 hu p19
   let p21:=fun hu=>k218 hu p13
   let p22:=fun hu=>k567 hu p20 p21 a1
   let p23:=nn (fun hu=>k76 a5 hu p22)
   let p24:=fun hu=>k307 hu p23
   let p25:=nn (fun hu=>k63 hu p24 a3)
   let p26:=fun hu=>k229 p25 hu
   let p27:=fun hu=>k96 hu p23
   let p28:=nn (fun hu=>k16 p21 p27 hu)
   let p29:=fun hu=>k107 p28 hu
   let p30:=nn (fun hu=>k72 p26 hu p29)
   let p31:=fun hu=>k334 hu p30
   let p32:=fun hu=>k587 hu p9
   let p33:=nn (fun hu=>k37 hu p31 p32)
   let p34:=fun hu=>k371 hu p9
   let p35:=fun hu=>k350 hu p9
   let p36:=fun hu=>k331 hu p9
   let p37:=fun hu=>k591 hu p33 p34 p35 p36
   let p38:=fun hu=>k246 hu p33
   let p39:=fun hu=>k177 hu p33
   let p40:=fun hu=>k162 p33 hu
   k606 p37 p36 p38 p39 p40 p32 p34 p35
  have k608:c 9 ≠ 2 → c 42 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k563 hu a2
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k564 hu a0 p2 a1
   let p4:=fun hu=>k376 hu
   let p5:=fun hu=>k312 hu p1
   let p6:=nn (fun hu=>k54 p5 a2 hu)
   let p7:=fun hu=>k222 hu p6
   let p8:=nn (fun hu=>k4 p4 hu p7)
   let p9:=fun hu=>k258 p8 hu
   let p10:=nn (fun hu=>k391 p6 p0 hu)
   let p11:=fun hu=>k270 p10 hu
   let p12:=fun hu=>k326 hu p6
   let p13:=fun hu=>k607 hu p3 p9 p11 p12 p2
   let p14:=nn (fun hu=>k566 p13 hu p3 a0 p10)
   let p15:=fun hu=>k243 p14 hu
   let p16:=fun hu=>k482 hu
   let p17:=nn (fun hu=>k86 p15 hu p16)
   let p18:=fun hu=>k286 hu p17
   let p19:=fun hu=>k253 hu p17
   let p20:=fun hu=>k223 p14 hu
   let p21:=nn (fun hu=>k80 p20 p13 hu)
   let p22:=fun hu=>k132 hu p21
   let p23:=nn (fun hu=>k77 hu p19 p22)
   let p24:=fun hu=>k127 hu p23
   let p25:=nn (fun hu=>k66 p24 p9 hu)
   let p26:=nn (fun hu=>k546 p25 hu p19)
   let p27:=fun hu=>k196 hu p26
   let p28:=nn (fun hu=>k61 hu p18 p27)
   let p29:=fun hu=>k218 hu p28
   let p30:=fun hu=>k235 hu p28
   let p31:=fun hu=>k373 hu
   let p32:=fun hu=>k201 hu p26
   let p33:=nn (fun hu=>k21 p31 hu p32)
   let p34:=fun hu=>k304 p33 hu
   let p35:=nn (fun hu=>k39 p30 p34 hu)
   let p36:=fun hu=>k364 hu p35
   let p37:=fun hu=>k567 hu p36 p29 p3
   let p38:=nn (fun hu=>k76 p2 hu p37)
   let p39:=fun hu=>k96 hu p38
   let p40:=nn (fun hu=>k16 p29 p39 hu)
   let p41:=fun hu=>k121 p14 hu
   let p42:=nn (fun hu=>k450 p0 a1 a2 p41 p39 hu)
   k107 p40 p42
  have k609:c 42 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k563 hu a1
   let p1:=nn (fun hu=>k68 hu p0 a0)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k211 hu p1
   let p4:=nn (fun hu=>k608 hu a0 a1)
   let p5:=fun hu=>k320 p4 hu
   let p6:=nn (fun hu=>k53 p3 hu p5)
   let p7:=fun hu=>k360 hu p6
   let p8:=fun hu=>k312 hu p1
   let p9:=nn (fun hu=>k54 p8 a1 hu)
   let p10:=fun hu=>k326 hu p9
   let p11:=nn (fun hu=>k31 hu p7 p10)
   let p12:=fun hu=>k147 p11 hu
   let p13:=fun hu=>k110 p4 hu
   let p14:=nn (fun hu=>k80 p12 hu p13)
   let p15:=fun hu=>k376 hu
   let p16:=fun hu=>k222 hu p9
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k258 p17 hu
   let p19:=nn (fun hu=>k391 p9 p0 hu)
   let p20:=fun hu=>k270 p19 hu
   let p21:=nn (fun hu=>k607 p14 hu p18 p20 p10 p2)
   let p22:=fun hu=>k288 p21 hu
   let p23:=fun hu=>k88 p6 hu
   let p24:=nn (fun hu=>k70 p22 p23 hu)
   let p25:=fun hu=>k168 p24 hu
   let p26:=nn (fun hu=>k76 p2 hu p25)
   let p27:=fun hu=>k307 hu p26
   let p28:=nn (fun hu=>k63 hu p27 p20)
   let p29:=fun hu=>k229 p28 hu
   let p30:=fun hu=>k131 hu p14
   let p31:=fun hu=>k159 p11 hu
   let p32:=nn (fun hu=>k66 p31 p18 hu)
   let p33:=fun hu=>k129 p32 hu
   let p34:=nn (fun hu=>k77 hu p30 p33)
   let p35:=fun hu=>k252 p34 hu
   let p36:=fun hu=>k482 hu
   let p37:=nn (fun hu=>k86 p35 hu p36)
   let p38:=fun hu=>k286 hu p37
   let p39:=nn (fun hu=>k546 p32 hu p30)
   let p40:=fun hu=>k196 hu p39
   let p41:=nn (fun hu=>k61 hu p38 p40)
   let p42:=fun hu=>k218 hu p41
   let p43:=fun hu=>k96 hu p26
   let p44:=nn (fun hu=>k16 p42 p43 hu)
   let p45:=fun hu=>k107 p44 hu
   let p46:=nn (fun hu=>k72 p29 hu p45)
   let p47:=fun hu=>k334 hu p46
   let p48:=fun hu=>k587 hu p37
   let p49:=nn (fun hu=>k37 hu p47 p48)
   let p50:=fun hu=>k371 hu p37
   let p51:=fun hu=>k350 hu p37
   let p52:=fun hu=>k331 hu p37
   let p53:=fun hu=>k591 hu p49 p50 p51 p52
   let p54:=fun hu=>k246 hu p49
   let p55:=fun hu=>k177 hu p49
   let p56:=fun hu=>k162 p49 hu
   k606 p53 p52 p54 p55 p56 p48 p50 p51
  have k610:c 41 = 2 → c 51 ≠ 2 → c 48 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k77 hu a2 p0)
   let p2:=fun hu=>k67 hu a0
   let p3:=fun hu=>k456 hu a3 p2 p0
   let p4:=nn (fun hu=>k80 hu p3 a1)
   k130 p1 p4
  have k611:c 40 = 0 → c 30 ≠ 2 → c 52 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k380 hu
   let p2:=fun hu=>k268 hu a0
   let p3:=nn (fun hu=>k28 p2 hu a3)
   let p4:=fun hu=>k186 hu p3
   let p5:=nn (fun hu=>k20 p1 p4 hu)
   let p6:=fun hu=>k140 hu p5
   let p7:=nn (fun hu=>k15 p0 hu p6)
   let p8:=fun hu=>k517 hu p6 a2
   let p9:=nn (fun hu=>k50 p8 hu a1)
   k227 p7 p9
  have k612:c 30 ≠ 2 → c 40 ≠ 1 → c 44 ≠ 0 → c 52 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k611 hu a0 a3 a4
   let p1:=nn (fun hu=>k63 p0 a1 hu)
   let p2:=fun hu=>k329 hu p1
   let p3:=fun hu=>k517 hu p2 a3
   let p4:=nn (fun hu=>k50 p3 hu a0)
   let p5:=fun hu=>k231 p1 hu
   let p6:=nn (fun hu=>k72 a2 hu p5)
   k103 p4 p6
  have k613:c 22 = 0 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k371 hu a1
   let p1:=fun hu=>k350 hu a1
   let p2:=fun hu=>k331 hu a1
   let p3:=fun hu=>k591 hu a0 p0 p1 p2
   let p4:=fun hu=>k246 hu a0
   let p5:=fun hu=>k177 hu a0
   let p6:=fun hu=>k162 a0 hu
   let p7:=fun hu=>k38 a0 hu
   k606 p3 p2 p4 p5 p6 p7 p0 p1
  have k614:c 43 ≠ 0 → c 41 ≠ 2 → c 52 ≠ 1 → c 26 ≠ 2 → c 56 = 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k286 hu a4
   let p1:=fun hu=>k527 hu a3 a0
   let p2:=nn (fun hu=>k523 p0 p1 hu a1)
   let p3:=nn (fun hu=>k526 p2 a3 a0 hu)
   let p4:=fun hu=>k307 hu p3
   let p5:=fun hu=>k105 p2 hu
   let p6:=nn (fun hu=>k612 hu p4 p5 a2 a5)
   let p7:=fun hu=>k613 hu a4
   let p8:=fun hu=>k587 hu a4
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k334 p9 hu
   let p11:=nn (fun hu=>k72 p5 p10 hu)
   k104 p6 p11
  have k615:c 8 ≠ 0 → c 8 ≠ 1 → c 41 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k16 a0 a1 hu)
   let p1:=fun hu=>k146 p0 hu
   k523 a3 p1 a0 a2
  have k616:c 9 = 2 → c 56 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=fun hu=>k253 hu a1
   let p2:=nn (fun hu=>k609 hu a2)
   let p3:=fun hu=>k314 hu p2
   let p4:=nn (fun hu=>k54 hu a2 p3)
   let p5:=fun hu=>k324 hu p4
   let p6:=fun hu=>k610 hu p0 p1 p5
   let p7:=fun hu=>k138 a0 hu
   let p8:=fun hu=>k524 hu p7
   let p9:=fun hu=>k257 a0 hu
   let p10:=fun hu=>k317 hu p2
   let p11:=nn (fun hu=>k614 hu p6 p8 p9 a1 p10)
   let p12:=fun hu=>k166 p11 hu
   let p13:=fun hu=>k126 p2 hu
   let p14:=nn (fun hu=>k76 p12 hu p13)
   let p15:=fun hu=>k307 hu p14
   let p16:=fun hu=>k96 hu p14
   let p17:=fun hu=>k286 hu a1
   let p18:=nn (fun hu=>k615 hu p16 p6 p17)
   let p19:=fun hu=>k105 p18 hu
   let p20:=nn (fun hu=>k612 hu p15 p19 p8 p10)
   let p21:=fun hu=>k613 hu a1
   let p22:=fun hu=>k587 hu a1
   let p23:=nn (fun hu=>k37 p21 hu p22)
   let p24:=fun hu=>k334 p23 hu
   let p25:=nn (fun hu=>k72 p19 p24 hu)
   k104 p20 p25
  have k617:c 8 = 0 → c 56 = 1 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=fun hu=>k613 hu a1
   let p2:=fun hu=>k587 hu a1
   let p3:=nn (fun hu=>k37 p1 hu p2)
   let p4:=fun hu=>k334 p3 hu
   let p5:=nn (fun hu=>k72 p0 p4 hu)
   let p6:=fun hu=>k104 hu p5
   let p7:=fun hu=>k95 a0 hu
   let p8:=fun hu=>k126 a2 hu
   let p9:=nn (fun hu=>k76 p7 hu p8)
   let p10:=fun hu=>k307 hu p9
   let p11:=fun hu=>k317 hu a2
   let p12:=nn (fun hu=>k612 p6 p10 p0 hu p11)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k50 hu p13 p6)
   let p15:=fun hu=>k121 hu p14
   let p16:=fun hu=>k244 hu a1
   let p17:=nn (fun hu=>k524 p12 hu)
   let p18:=fun hu=>k264 hu p17
   k45 p15 p16 p18
  have k618:c 46 = 1 → c 56 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k609 hu a2)
   let p1:=fun hu=>k314 hu p0
   let p2:=nn (fun hu=>k54 hu a2 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k616 hu a1 a2
   let p5:=fun hu=>k286 hu a1
   let p6:=fun hu=>k617 hu a1 p0
   let p7:=fun hu=>k96 hu a0
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k146 p8 hu
   let p10:=nn (fun hu=>k523 p5 p9 p6 hu)
   let p11:=fun hu=>k67 hu p10
   let p12:=fun hu=>k129 p10 hu
   let p13:=fun hu=>k395 hu p3 p4 p11 p12
   let p14:=fun hu=>k213 hu p0
   let p15:=nn (fun hu=>k53 hu p13 p14)
   let p16:=fun hu=>k318 hu p15
   let p17:=nn (fun hu=>k18 p16 hu p4)
   let p18:=fun hu=>k256 p17 hu
   let p19:=fun hu=>k87 p15 hu
   let p20:=fun hu=>k167 hu a0
   let p21:=nn (fun hu=>k70 p19 p20 hu)
   let p22:=fun hu=>k290 hu p21
   let p23:=nn (fun hu=>k42 hu p18 p22)
   let p24:=fun hu=>k365 hu p23
   let p25:=fun hu=>k378 hu
   let p26:=fun hu=>k456 hu p3 p11 p12
   let p27:=nn (fun hu=>k529 a1 p12 hu p26)
   let p28:=fun hu=>k262 p27 hu
   let p29:=fun hu=>k137 p17 hu
   let p30:=nn (fun hu=>k82 p28 p29 hu)
   let p31:=fun hu=>k279 hu p30
   k40 p24 p25 p31
  have k619:c 41 = 2 → c 53 = 2 → c 56 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k618 hu a2 a3
   let p1:=nn (fun hu=>k609 hu a3)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k76 hu p0 p2)
   let p4:=fun hu=>k161 hu a0
   let p5:=fun hu=>k138 hu a1
   let p6:=fun hu=>k378 hu
   let p7:=fun hu=>k279 hu a1
   let p8:=nn (fun hu=>k40 hu p6 p7)
   let p9:=fun hu=>k365 p8 hu
   let p10:=nn (fun hu=>k390 p3 hu a3 p4 p5 p9)
   let p11:=fun hu=>k253 hu a2
   let p12:=nn (fun hu=>k546 a0 hu p11)
   let p13:=fun hu=>k83 hu a1
   let p14:=fun hu=>k286 hu a2
   let p15:=fun hu=>k314 hu p1
   let p16:=nn (fun hu=>k54 hu a3 p15)
   let p17:=fun hu=>k324 hu p16
   let p18:=fun hu=>k67 hu a0
   let p19:=fun hu=>k129 a0 hu
   let p20:=fun hu=>k456 hu p17 p18 p19
   let p21:=fun hu=>k306 hu p3
   let p22:=nn (fun hu=>k545 p12 p13 p14 p20 hu p21 p0)
   k71 p10 p22
  have k620:c 53 = 2 → c 56 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 hu a1
   let p1:=fun hu=>k264 hu a0
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k619 hu a0 a1 a2
   let p4:=nn (fun hu=>k609 hu a2)
   let p5:=fun hu=>k314 hu p4
   let p6:=nn (fun hu=>k54 hu a2 p5)
   let p7:=fun hu=>k324 hu p6
   let p8:=nn (fun hu=>k537 p2 p3 hu p7)
   let p9:=fun hu=>k286 hu a1
   let p10:=fun hu=>k617 hu a1 p4
   let p11:=nn (fun hu=>k523 p9 hu p10 p3)
   let p12:=nn (fun hu=>k556 p8 p11 p7 hu)
   let p13:=fun hu=>k618 hu a1 a2
   let p14:=fun hu=>k126 p4 hu
   let p15:=nn (fun hu=>k76 hu p13 p14)
   let p16:=fun hu=>k166 hu p15
   let p17:=fun hu=>k282 p11 hu
   let p18:=nn (fun hu=>k70 p16 hu p17)
   k88 p12 p18
  have k621:c 41 ≠ 2 → c 53 ≠ 2 → c 40 ≠ 0 → c 43 ≠ 0 → c 8 ≠ 0 → c 9 ≠ 2 → c 38 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k521 hu a4 a0 a1 a2
   let p1:=fun hu=>k453 hu a5 p0
   let p2:=nn (fun hu=>k82 p1 hu a1)
   let p3:=fun hu=>k137 hu p2
   let p4:=nn (fun hu=>k18 hu p3 a5)
   let p5:=nn (fun hu=>k523 a6 hu a4 a0)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k70 a3 hu p6)
   let p8:=fun hu=>k88 hu p7
   let p9:=nn (fun hu=>k53 hu p8 a7)
   k318 p4 p9
  have k622:c 56 = 1 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k609 hu a1)
   let p1:=fun hu=>k314 hu p0
   let p2:=nn (fun hu=>k54 hu a1 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k616 hu a0 a1
   let p5:=fun hu=>k620 hu a0 a1
   let p6:=fun hu=>k618 hu a0 a1
   let p7:=fun hu=>k126 p0 hu
   let p8:=nn (fun hu=>k76 hu p6 p7)
   let p9:=fun hu=>k306 hu p8
   let p10:=fun hu=>k166 hu p8
   let p11:=fun hu=>k617 hu a0 p0
   let p12:=fun hu=>k286 hu a0
   let p13:=fun hu=>k213 hu p0
   let p14:=nn (fun hu=>k621 hu p5 p9 p10 p11 p4 p12 p13)
   let p15:=fun hu=>k67 hu p14
   let p16:=fun hu=>k129 p14 hu
   let p17:=fun hu=>k395 hu p3 p4 p15 p16
   let p18:=nn (fun hu=>k53 hu p17 p13)
   let p19:=fun hu=>k318 hu p18
   let p20:=nn (fun hu=>k18 p19 hu p4)
   let p21:=fun hu=>k456 hu p3 p15 p16
   let p22:=nn (fun hu=>k529 a0 p16 hu p21)
   let p23:=fun hu=>k262 p22 hu
   let p24:=nn (fun hu=>k82 p23 hu p5)
   k137 p20 p24
  have k623:c 8 = 1 → c 33 = 0 → c 14 ≠ 0 → c 53 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a1
   let p1:=fun hu=>k145 a0 hu
   let p2:=nn (fun hu=>k23 a2 p1 hu)
   let p3:=fun hu=>k87 a1 hu
   let p4:=nn (fun hu=>k527 p2 hu p3)
   let p5:=fun hu=>k257 hu p4
   let p6:=nn (fun hu=>k18 p0 hu p5)
   let p7:=fun hu=>k44 hu p4
   let p8:=fun hu=>k453 hu p5 p7
   let p9:=nn (fun hu=>k82 p8 hu a3)
   k137 p6 p9
  have k624:c 30 = 2 → c 53 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k524 hu a1
   let p1:=fun hu=>k143 a0 hu
   let p2:=nn (fun hu=>k81 hu p0 p1)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k123 hu a0
   let p5:=nn (fun hu=>k45 a2 hu p4)
   let p6:=fun hu=>k263 p5 hu
   k82 p3 p6 a1
  have k625:c 38 ≠ 1 → c 53 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k622 hu a2
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k624 hu a1 p3
   let p5:=nn (fun hu=>k534 p2 hu)
   let p6:=fun hu=>k333 p5 hu
   let p7:=fun hu=>k524 hu a1
   let p8:=nn (fun hu=>k609 hu a2)
   let p9:=fun hu=>k317 hu p8
   let p10:=nn (fun hu=>k612 p4 hu p6 p7 p9)
   let p11:=fun hu=>k307 p10 hu
   let p12:=fun hu=>k126 p8 hu
   let p13:=nn (fun hu=>k76 hu p11 p12)
   let p14:=fun hu=>k95 hu p13
   let p15:=fun hu=>k285 hu p2
   let p16:=nn (fun hu=>k61 p15 a0 hu)
   let p17:=fun hu=>k220 hu p16
   let p18:=nn (fun hu=>k16 p14 hu p17)
   let p19:=fun hu=>k236 hu p16
   let p20:=fun hu=>k522 hu p19
   let p21:=fun hu=>k623 p18 hu p20 a1 a2
   let p22:=fun hu=>k314 hu p8
   let p23:=nn (fun hu=>k54 hu a2 p22)
   let p24:=fun hu=>k324 hu p23
   let p25:=fun hu=>k166 hu p13
   let p26:=fun hu=>k611 hu p4 p7 p9
   let p27:=fun hu=>k528 hu p25 p26 p24 p11
   let p28:=fun hu=>k213 hu p8
   let p29:=nn (fun hu=>k621 hu a1 p26 p25 p14 p27 a0 p28)
   let p30:=fun hu=>k67 hu p29
   let p31:=fun hu=>k129 p29 hu
   let p32:=fun hu=>k395 hu p24 p27 p30 p31
   k53 p21 p32 p28
  have k626:c 53 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k625 hu a0 a1)
   let p1:=fun hu=>k524 hu a0
   let p2:=fun hu=>k622 hu a1
   let p3:=fun hu=>k482 hu
   let p4:=nn (fun hu=>k86 hu p2 p3)
   let p5:=fun hu=>k243 hu p4
   let p6:=fun hu=>k624 hu a0 p5
   let p7:=nn (fun hu=>k609 hu a1)
   let p8:=fun hu=>k317 hu p7
   let p9:=fun hu=>k611 hu p6 p1 p8
   let p10:=nn (fun hu=>k519 p0 p1 hu a0 p9)
   let p11:=nn (fun hu=>k534 p4 hu)
   let p12:=fun hu=>k333 p11 hu
   let p13:=nn (fun hu=>k612 p6 hu p12 p1 p8)
   let p14:=fun hu=>k307 p13 hu
   let p15:=fun hu=>k126 p7 hu
   let p16:=nn (fun hu=>k76 hu p14 p15)
   k95 p10 p16
  have k627:c 9 = 0 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k609 hu a1)
   let p1:=fun hu=>k314 hu p0
   let p2:=nn (fun hu=>k54 hu a1 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k318 a0 hu
   let p5:=fun hu=>k213 hu p0
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k360 hu p6
   let p8:=nn (fun hu=>k31 p3 p7 hu)
   let p9:=fun hu=>k108 a0 hu
   let p10:=fun hu=>k622 hu a1
   let p11:=fun hu=>k482 hu
   let p12:=nn (fun hu=>k86 hu p10 p11)
   let p13:=fun hu=>k243 hu p12
   let p14:=nn (fun hu=>k626 hu a1)
   let p15:=fun hu=>k264 hu p14
   let p16:=nn (fun hu=>k45 p13 hu p15)
   let p17:=fun hu=>k224 p16 hu
   let p18:=nn (fun hu=>k80 p9 p17 hu)
   k149 p8 p18
  have k628:c 34 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k622 hu a0
   let p1:=fun hu=>k482 hu
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=nn (fun hu=>k534 p2 hu)
   let p4:=fun hu=>k333 p3 hu
   let p5:=fun hu=>k627 hu a0
   let p6:=nn (fun hu=>k626 hu a0)
   let p7:=fun hu=>k138 hu p6
   let p8:=nn (fun hu=>k18 p5 hu p7)
   let p9:=fun hu=>k319 p8 hu
   let p10:=nn (fun hu=>k609 hu a0)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k53 hu p9 p11)
   let p13:=fun hu=>k87 p12 hu
   let p14:=fun hu=>k378 hu
   let p15:=fun hu=>k279 hu p6
   let p16:=nn (fun hu=>k40 hu p14 p15)
   let p17:=fun hu=>k365 p16 hu
   let p18:=fun hu=>k256 p8 hu
   let p19:=nn (fun hu=>k42 p17 p18 hu)
   let p20:=fun hu=>k290 p19 hu
   let p21:=nn (fun hu=>k70 p13 hu p20)
   let p22:=fun hu=>k126 p10 hu
   let p23:=fun hu=>k375 hu
   let p24:=fun hu=>k275 p19 hu
   let p25:=nn (fun hu=>k52 hu p23 p24)
   let p26:=fun hu=>k347 hu p25
   let p27:=nn (fun hu=>k389 p21 p22 hu p26)
   let p28:=fun hu=>k106 p27 hu
   let p29:=nn (fun hu=>k72 p4 p28 hu)
   let p30:=fun hu=>k243 hu p2
   let p31:=fun hu=>k264 hu p6
   let p32:=nn (fun hu=>k45 p30 hu p31)
   let p33:=fun hu=>k122 p32 hu
   let p34:=fun hu=>k323 hu p6
   let p35:=nn (fun hu=>k532 p29 p4 p33 p34 hu)
   let p36:=fun hu=>k167 p21 hu
   let p37:=nn (fun hu=>k76 hu p36 p22)
   let p38:=fun hu=>k306 hu p37
   let p39:=fun hu=>k231 hu p29
   let p40:=nn (fun hu=>k63 p38 hu p39)
   k269 p35 p40
  have k629:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k175 a0 hu
   k628 p0
  have k630:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k313 hu a0
   k563 a0 p0
  have k631:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k325 a0 hu
   k628 p0
  have k632:c 28 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k629 hu
   k47 p0 p1 a0
  have k633:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k346 a0 hu
   k632 p0
  have k634:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k67 hu a0
   let p2:=fun hu=>k383 hu p0 p1
   k628 p2
  have k635:c 40 = 2 → c 44 ≠ 1 → c 38 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k72 hu a1 p0)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k308 a0 hu
   let p4:=nn (fun hu=>k76 a3 hu p3)
   let p5:=fun hu=>k96 hu p4
   let p6:=fun hu=>k634 hu
   k615 p2 p5 p6 a2
  have k636:c 19 ≠ 2 → c 9 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k628 hu)
   let p1:=nn (fun hu=>k383 p0 a0 hu)
   let p2:=fun hu=>k128 p1 hu
   let p3:=fun hu=>k631 hu
   let p4:=nn (fun hu=>k31 hu p3 a0)
   let p5:=fun hu=>k147 p4 hu
   let p6:=fun hu=>k109 a1 hu
   let p7:=nn (fun hu=>k80 p5 p6 hu)
   let p8:=fun hu=>k132 hu p7
   let p9:=nn (fun hu=>k77 hu p2 p8)
   let p10:=fun hu=>k252 p9 hu
   let p11:=fun hu=>k482 hu
   let p12:=nn (fun hu=>k86 p10 hu p11)
   let p13:=nn (fun hu=>k529 p12 p8 hu p6)
   let p14:=fun hu=>k121 p13 hu
   let p15:=fun hu=>k630 hu
   let p16:=fun hu=>k359 p4 hu
   let p17:=fun hu=>k319 a1 hu
   let p18:=nn (fun hu=>k53 p16 p17 hu)
   let p19:=fun hu=>k213 p18 hu
   let p20:=nn (fun hu=>k68 hu p15 p19)
   let p21:=fun hu=>k315 hu p20
   let p22:=fun hu=>k633 hu
   let p23:=nn (fun hu=>k28 p21 hu p22)
   let p24:=fun hu=>k269 p23 hu
   let p25:=fun hu=>k613 hu p12
   let p26:=fun hu=>k587 hu p12
   let p27:=nn (fun hu=>k37 p25 hu p26)
   let p28:=fun hu=>k334 p27 hu
   let p29:=fun hu=>k133 p9 hu
   let p30:=fun hu=>k377 hu
   let p31:=fun hu=>k260 hu p1
   let p32:=nn (fun hu=>k14 p30 p31 hu)
   let p33:=fun hu=>k238 p32 hu
   let p34:=nn (fun hu=>k85 p29 hu p33)
   let p35:=fun hu=>k195 hu p34
   let p36:=fun hu=>k124 p20 hu
   let p37:=fun hu=>k635 hu p28 p35 p36
   let p38:=nn (fun hu=>k63 hu p24 p37)
   let p39:=fun hu=>k327 hu p38
   let p40:=fun hu=>k380 hu
   let p41:=fun hu=>k186 hu p23
   let p42:=nn (fun hu=>k20 p40 p41 hu)
   let p43:=fun hu=>k140 hu p42
   let p44:=nn (fun hu=>k15 p39 hu p43)
   let p45:=fun hu=>k227 p44 hu
   let p46:=fun hu=>k229 p38 hu
   let p47:=nn (fun hu=>k72 p46 p28 hu)
   let p48:=fun hu=>k104 hu p47
   k50 p14 p45 p48
  have k637:c 40 = 0 → c 9 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k256 a1 hu
   let p1:=fun hu=>k319 a1 hu
   let p2:=nn (fun hu=>k636 hu a1)
   let p3:=fun hu=>k361 p2 hu
   let p4:=nn (fun hu=>k53 hu p1 p3)
   let p5:=fun hu=>k87 p4 hu
   let p6:=fun hu=>k306 a0 hu
   let p7:=fun hu=>k211 p4 hu
   let p8:=fun hu=>k630 hu
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k126 p9 hu
   let p11:=nn (fun hu=>k76 p6 hu p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k70 p5 p12 hu)
   let p14:=fun hu=>k290 hu p13
   let p15:=nn (fun hu=>k42 hu p0 p14)
   let p16:=fun hu=>k365 hu p15
   let p17:=fun hu=>k378 hu
   let p18:=nn (fun hu=>k40 p16 p17 hu)
   let p19:=fun hu=>k279 p18 hu
   let p20:=fun hu=>k524 hu p19
   let p21:=fun hu=>k633 hu
   let p22:=nn (fun hu=>k611 a0 hu p20 p21)
   let p23:=fun hu=>k634 hu
   let p24:=fun hu=>k109 a1 hu
   let p25:=fun hu=>k32 hu p2
   let p26:=fun hu=>k537 hu p23 p24 p25
   k624 p22 p19 p26
  have k638:c 46 = 1 → c 9 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k256 a1 hu
   let p1:=fun hu=>k319 a1 hu
   let p2:=nn (fun hu=>k636 hu a1)
   let p3:=fun hu=>k361 p2 hu
   let p4:=nn (fun hu=>k53 hu p1 p3)
   let p5:=fun hu=>k87 p4 hu
   let p6:=fun hu=>k167 hu a0
   let p7:=nn (fun hu=>k70 p5 p6 hu)
   let p8:=fun hu=>k290 hu p7
   let p9:=nn (fun hu=>k42 hu p0 p8)
   let p10:=fun hu=>k365 hu p9
   let p11:=fun hu=>k378 hu
   let p12:=nn (fun hu=>k40 p10 p11 hu)
   let p13:=fun hu=>k279 p12 hu
   let p14:=fun hu=>k634 hu
   let p15:=fun hu=>k109 a1 hu
   let p16:=fun hu=>k32 hu p2
   let p17:=fun hu=>k537 hu p14 p15 p16
   let p18:=fun hu=>k624 hu p13 p17
   let p19:=fun hu=>k307 hu a0
   let p20:=fun hu=>k637 hu a1
   let p21:=nn (fun hu=>k521 p9 hu p14 p13 p20)
   let p22:=fun hu=>k105 p21 hu
   let p23:=fun hu=>k524 hu p13
   let p24:=fun hu=>k633 hu
   k612 p18 p19 p22 p23 p24
  have k639:c 9 = 1 → c 9 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k634 hu
   let p1:=fun hu=>k109 a0 hu
   let p2:=nn (fun hu=>k636 hu a0)
   let p3:=fun hu=>k32 hu p2
   let p4:=fun hu=>k537 hu p0 p1 p3
   let p5:=fun hu=>k256 a0 hu
   let p6:=fun hu=>k638 hu a0
   let p7:=fun hu=>k137 a0 hu
   let p8:=fun hu=>k319 a0 hu
   let p9:=fun hu=>k361 p2 hu
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k87 p10 hu
   let p12:=fun hu=>k637 hu a0
   let p13:=nn (fun hu=>k531 hu p5 p6 p7 p1 p11 p12)
   let p14:=nn (fun hu=>k527 p13 hu p11)
   let p15:=fun hu=>k44 hu p14
   let p16:=fun hu=>k453 hu a1 p15
   let p17:=nn (fun hu=>k82 p16 p7 hu)
   let p18:=fun hu=>k264 hu p17
   let p19:=nn (fun hu=>k45 p4 hu p18)
   let p20:=fun hu=>k244 p19 hu
   let p21:=fun hu=>k482 hu
   let p22:=nn (fun hu=>k86 hu p20 p21)
   let p23:=nn (fun hu=>k534 p22 hu)
   let p24:=fun hu=>k333 p23 hu
   let p25:=fun hu=>k282 p13 hu
   let p26:=nn (fun hu=>k70 p11 hu p25)
   let p27:=fun hu=>k211 p10 hu
   let p28:=fun hu=>k630 hu
   let p29:=nn (fun hu=>k68 p27 p28 hu)
   let p30:=fun hu=>k126 p29 hu
   let p31:=fun hu=>k24 hu p13
   let p32:=nn (fun hu=>k389 p26 p30 hu p31)
   let p33:=fun hu=>k106 p32 hu
   let p34:=nn (fun hu=>k72 p24 p33 hu)
   let p35:=fun hu=>k122 p19 hu
   let p36:=fun hu=>k323 hu p17
   let p37:=nn (fun hu=>k532 p34 p24 p35 p36 hu)
   let p38:=fun hu=>k231 hu p34
   let p39:=nn (fun hu=>k63 p12 hu p38)
   k269 p37 p39
  have k640:c 51 = 2 → c 43 ≠ 1 → c 46 = 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k473 a0 a2 a1 a3 hu)
   let p1:=fun hu=>k128 p0 hu
   let p2:=fun hu=>k132 hu a0
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k133 p3 hu
   let p5:=fun hu=>k166 hu a2
   let p6:=nn (fun hu=>k70 p5 a1 hu)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k95 hu a2
   let p9:=fun hu=>k634 hu
   let p10:=nn (fun hu=>k523 hu p7 p8 p9)
   let p11:=fun hu=>k195 p10 hu
   let p12:=fun hu=>k377 hu
   let p13:=fun hu=>k260 hu p0
   let p14:=nn (fun hu=>k14 p12 p13 hu)
   let p15:=fun hu=>k238 p14 hu
   k85 p4 p11 p15
  have k641:c 46 = 0 → c 9 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k166 hu a0
   let p1:=fun hu=>k318 a1 hu
   let p2:=fun hu=>k124 hu a0
   let p3:=fun hu=>k630 hu
   let p4:=nn (fun hu=>k68 p2 p3 hu)
   let p5:=fun hu=>k213 hu p4
   let p6:=nn (fun hu=>k53 p1 hu p5)
   let p7:=fun hu=>k88 p6 hu
   let p8:=nn (fun hu=>k70 p0 p7 hu)
   let p9:=fun hu=>k282 hu p8
   let p10:=fun hu=>k95 hu a0
   let p11:=fun hu=>k634 hu
   let p12:=nn (fun hu=>k523 hu p9 p10 p11)
   let p13:=fun hu=>k286 p12 hu
   let p14:=fun hu=>k480 a0 hu
   let p15:=nn (fun hu=>k86 hu p13 p14)
   let p16:=fun hu=>k243 hu p15
   let p17:=fun hu=>k108 a1 hu
   let p18:=fun hu=>k255 a1 hu
   let p19:=fun hu=>k640 hu p7 a0 p18
   let p20:=nn (fun hu=>k80 p17 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=nn (fun hu=>k45 p16 p21 hu)
   let p23:=fun hu=>k264 p22 hu
   let p24:=fun hu=>k306 hu a0
   let p25:=nn (fun hu=>k519 p12 hu p10 p23 p24)
   k524 p25 p23
  have k642:c 27 = 2 → c 40 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=fun hu=>k264 a0 hu
   let p2:=fun hu=>k524 hu p1
   let p3:=nn (fun hu=>k612 p0 a1 a2 p2 hu)
   k633 p3
  have k643:c 40 ≠ 1 → c 44 ≠ 0 → c 27 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k642 hu a0 a1
   let p1:=nn (fun hu=>k45 hu a2 p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k482 hu
   let p4:=nn (fun hu=>k86 p2 hu p3)
   let p5:=fun hu=>k613 hu p4
   let p6:=nn (fun hu=>k63 a3 a0 hu)
   let p7:=fun hu=>k231 p6 hu
   let p8:=nn (fun hu=>k72 a1 hu p7)
   let p9:=fun hu=>k334 hu p8
   let p10:=fun hu=>k587 hu p4
   k37 p5 p9 p10
  have k644:c 40 = 1 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k269 hu a0
   let p1:=fun hu=>k633 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k315 p2 hu
   let p4:=fun hu=>k630 hu
   let p5:=fun hu=>k307 a0 hu
   let p6:=nn (fun hu=>k76 a1 p5 hu)
   let p7:=fun hu=>k126 hu p6
   k68 p3 p4 p7
  have k645:c 44 = 0 → c 40 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k73 a0 hu
   let p1:=nn (fun hu=>k635 a1 p0 hu a2)
   let p2:=fun hu=>k333 hu a0
   let p3:=fun hu=>k534 hu p2
   let p4:=fun hu=>k482 hu
   let p5:=nn (fun hu=>k86 p3 hu p4)
   k286 p1 p5
  have k646:c 27 = 1 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k628 hu)
   let p1:=fun hu=>k224 a0 hu
   let p2:=nn (fun hu=>k80 a1 p1 hu)
   let p3:=fun hu=>k149 hu p2
   let p4:=nn (fun hu=>k383 p0 p3 hu)
   let p5:=fun hu=>k244 a0 hu
   let p6:=fun hu=>k482 hu
   let p7:=nn (fun hu=>k86 hu p5 p6)
   let p8:=fun hu=>k252 hu p7
   let p9:=fun hu=>k132 hu p2
   let p10:=nn (fun hu=>k77 p8 hu p9)
   k128 p4 p10
  have k647:c 44 ≠ 0 → c 27 ≠ 1 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k642 hu a2 a0
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k121 p1 hu
   let p3:=nn (fun hu=>k643 a2 a0 a1 hu)
   let p4:=fun hu=>k327 hu p3
   let p5:=fun hu=>k380 hu
   let p6:=fun hu=>k268 hu p3
   let p7:=fun hu=>k633 hu
   let p8:=nn (fun hu=>k28 p6 hu p7)
   let p9:=fun hu=>k186 hu p8
   let p10:=nn (fun hu=>k20 p5 p9 hu)
   let p11:=fun hu=>k140 hu p10
   let p12:=nn (fun hu=>k15 p4 hu p11)
   let p13:=fun hu=>k227 p12 hu
   let p14:=fun hu=>k243 p1 hu
   let p15:=fun hu=>k482 hu
   let p16:=nn (fun hu=>k86 p14 hu p15)
   let p17:=fun hu=>k613 hu p16
   let p18:=fun hu=>k587 hu p16
   let p19:=nn (fun hu=>k37 p17 hu p18)
   let p20:=fun hu=>k334 p19 hu
   let p21:=nn (fun hu=>k72 a0 p20 hu)
   let p22:=fun hu=>k104 hu p21
   k50 p2 p13 p22
  have k648:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=fun hu=>k646 hu p0
   let p2:=fun hu=>k641 hu a0
   let p3:=fun hu=>k644 hu p2
   let p4:=nn (fun hu=>k647 hu p1 p3)
   let p5:=fun hu=>k229 hu p4
   let p6:=fun hu=>k645 p4 hu p2
   k63 p5 p3 p6
  have k649:c 9 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k648 hu
   let p1:=fun hu=>k639 hu a0
   k18 p0 p1 a0
  have k650:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k138 hu a0
   k649 p0
  have k651:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k257 hu a0
   k649 p0
  have k652:c 52 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k524 a0 hu)
   k650 p0
  have k653:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k333 hu a0
   let p2:=fun hu=>k534 hu p1
   let p3:=fun hu=>k482 hu
   let p4:=nn (fun hu=>k86 p2 hu p3)
   let p5:=fun hu=>k286 hu p4
   let p6:=fun hu=>k105 hu a0
   let p7:=fun hu=>k634 hu
   let p8:=nn (fun hu=>k523 p5 hu p6 p7)
   let p9:=fun hu=>k651 hu
   let p10:=nn (fun hu=>k527 p8 p9 hu)
   let p11:=fun hu=>k166 p10 hu
   let p12:=fun hu=>k644 hu p11
   let p13:=fun hu=>k73 a0 hu
   let p14:=fun hu=>k635 hu p13 p5 p11
   k63 p0 p12 p14
  have k654:c 40 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k653 hu
   let p1:=fun hu=>k652 hu
   let p2:=fun hu=>k633 hu
   let p3:=nn (fun hu=>k612 hu a0 p0 p1 p2)
   let p4:=fun hu=>k650 hu
   let p5:=nn (fun hu=>k624 p3 p4 hu)
   let p6:=nn (fun hu=>k647 p0 hu a0)
   k46 p5 p6
  have k655:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k64 a0 hu
   k654 p0
  have k656:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k230 hu a0
   k654 p0
  have k657:c 44 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k653 hu
   let p1:=fun hu=>k656 hu
   k72 p0 p1 a0
  have k658:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=fun hu=>k644 hu p0
   k654 p1
  have k659:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=fun hu=>k644 hu p0
   k654 p1
  have k660:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   k657 p0
  have k661:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k658 hu
   let p1:=fun hu=>k634 hu
   let p2:=fun hu=>k650 hu
   let p3:=fun hu=>k655 hu
   k521 a0 p0 p1 p2 p3
  have k662:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k658 hu
   let p1:=fun hu=>k219 hu a0
   let p2:=fun hu=>k660 hu
   k16 p0 p1 p2
  have k663:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k661 hu
   let p1:=fun hu=>k651 hu
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k659 hu
   let p4:=fun hu=>k282 a0 hu
   let p5:=nn (fun hu=>k70 p3 hu p4)
   k289 p2 p5
  have k664:False :=
   let p0:=fun hu=>k662 hu
   let p1:=fun hu=>k663 hu
   let p2:=fun hu=>k658 hu
   let p3:=fun hu=>k634 hu
   k523 p0 p1 p2 p3
  exact k664
