import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27832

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

end PEqualNP.Outside.L_lib_27832

open PEqualNP.Outside.L_lib_27832 in
theorem PEqualNP.Outside.L_lib_27832 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 14), (0, 38), (0, 47), (0, 50), (0, 59), (1, 27), (1, 29), (1, 45), (1, 53), (2, 28), (2, 32), (2, 55), (2, 58), (3, 18), (3, 46), (3, 55), (3, 58), (4, 9), (4, 49), (4, 55), (5, 8), (5, 14), (5, 53), (5, 59), (6, 11), (6, 35), (6, 36), (7, 8), (7, 12), (7, 49), (8, 15), (8, 30), (9, 16), (9, 23), (9, 25), (9, 56), (10, 32), (10, 37), (10, 52), (10, 57), (11, 46), (11, 51), (11, 58), (12, 16), (12, 18), (12, 20), (12, 21), (12, 22), (12, 24), (12, 30), (12, 41), (13, 23), (13, 27), (13, 53), (13, 59), (14, 22), (14, 30), (15, 29), (15, 49), (15, 53), (16, 33), (17, 21), (17, 24), (17, 35), (18, 44), (18, 52), (19, 24), (19, 28), (19, 42), (19, 55), (20, 31), (20, 50), (21, 47), (21, 52), (21, 57), (22, 50), (23, 33), (23, 43), (24, 40), (24, 48), (25, 42), (25, 58), (26, 28), (26, 39), (26, 42), (26, 44), (27, 31), (27, 33), (28, 48), (28, 54), (29, 36), (29, 38), (29, 56), (31, 41), (31, 45), (32, 36), (32, 54), (33, 41), (34, 35), (34, 39), (34, 42), (35, 37), (35, 40), (35, 51), (35, 57), (36, 37), (36, 58), (38, 43), (38, 45), (39, 46), (39, 51), (40, 42), (43, 56), (43, 59), (44, 46), (44, 54), (45, 50), (47, 58), (49, 56), (52, 54)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 12) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 14), (0, 38), (0, 47), (0, 50), (0, 59), (1, 27), (1, 29), (1, 45), (1, 53), (2, 28), (2, 32), (2, 55), (2, 58), (3, 18), (3, 46), (3, 55), (3, 58), (4, 9), (4, 49), (4, 55), (5, 8), (5, 14), (5, 53), (5, 59), (6, 11), (6, 35), (6, 36), (7, 8), (7, 12), (7, 49), (8, 15), (8, 30), (9, 16), (9, 23), (9, 25), (9, 56), (10, 32), (10, 37), (10, 52), (10, 57), (11, 46), (11, 51), (11, 58), (12, 16), (12, 18), (12, 20), (12, 21), (12, 22), (12, 24), (12, 30), (12, 41), (13, 23), (13, 27), (13, 53), (13, 59), (14, 22), (14, 30), (15, 29), (15, 49), (15, 53), (16, 33), (17, 21), (17, 24), (17, 35), (18, 44), (18, 52), (19, 24), (19, 28), (19, 42), (19, 55), (20, 31), (20, 50), (21, 47), (21, 52), (21, 57), (22, 50), (23, 33), (23, 43), (24, 40), (24, 48), (25, 42), (25, 58), (26, 28), (26, 39), (26, 42), (26, 44), (27, 31), (27, 33), (28, 48), (28, 54), (29, 36), (29, 38), (29, 56), (31, 41), (31, 45), (32, 36), (32, 54), (33, 41), (34, 35), (34, 39), (34, 42), (35, 37), (35, 40), (35, 51), (35, 57), (36, 37), (36, 58), (38, 43), (38, 45), (39, 46), (39, 51), (40, 42), (43, 56), (43, 59), (44, 46), (44, 54), (45, 50), (47, 58), (49, 56), (52, 54)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 12) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 12 = 0 := perm_left (col0 12) (col0 24)
  have cv0 : c 24 = 1 := perm_right (col0 12) (col0 24) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨e84, h⟩ := peel h
  have ⟨e85, h⟩ := peel h
  have ⟨e86, h⟩ := peel h
  have ⟨e87, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e119 := (peel h).1
  have k0 : c 12 ≠ 0 → False := fun h => h cu0
  have k1 : c 24 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k5 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k19 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k25 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k32 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k36 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k37 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k38 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k40 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k41 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k42 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k44 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k46 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k47 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k50 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k51 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k52 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k55 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k57 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k58 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k59 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k62 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k63 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k65 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k67 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k68 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k69 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k70 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k71 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k72 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k73 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k74 : c 53 = 0 → c 53 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k75 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k76 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k78 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k79 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k80 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k81 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k82 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k84 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k85 : c 26 = 0 → c 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k86 : c 26 = 1 → c 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k87 : c 26 = 2 → c 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k88 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k89 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k90 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k91 : c 44 = 0 → c 46 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k92 : c 44 = 1 → c 46 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k93 : c 44 = 2 → c 46 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k94 : c 29 = 0 → c 56 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k95 : c 29 = 1 → c 56 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k96 : c 29 = 2 → c 56 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k97 : c 8 = 0 → c 15 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k98 : c 8 = 1 → c 15 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k99 : c 8 = 2 → c 15 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k100 : c 31 = 1 → c 41 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k101 : c 31 = 2 → c 41 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k102 : c 27 = 0 → c 33 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k103 : c 27 = 1 → c 33 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k104 : c 27 = 2 → c 33 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k105 : c 32 = 0 → c 54 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k106 : c 32 = 1 → c 54 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k107 : c 32 = 2 → c 54 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k108 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k109 : c 39 = 1 → c 46 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k110 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k111 : c 12 = 0 → c 22 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k112 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k113 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k114 : c 3 = 0 → c 58 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k115 : c 3 = 1 → c 58 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 3 = 2 → c 58 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k117 : c 17 = 1 → c 24 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k118 : c 26 = 0 → c 28 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k119 : c 26 = 1 → c 28 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k120 : c 26 = 2 → c 28 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k121 : c 33 = 1 → c 41 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k122 : c 33 = 2 → c 41 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k123 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k124 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k125 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k126 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k127 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k128 : c 1 = 0 → c 53 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k129 : c 1 = 1 → c 53 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k130 : c 1 = 2 → c 53 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k131 : c 17 = 2 → c 21 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k132 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k133 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k134 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k135 : c 38 = 0 → c 45 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k136 : c 38 = 1 → c 45 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k137 : c 38 = 2 → c 45 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k138 : c 1 = 0 → c 45 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k139 : c 1 = 1 → c 45 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k140 : c 1 = 2 → c 45 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k141 : c 0 = 0 → c 38 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k142 : c 0 = 1 → c 38 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k143 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k144 : c 24 = 1 → c 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k145 : c 20 = 1 → c 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k146 : c 20 = 2 → c 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k147 : c 6 = 0 → c 36 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k148 : c 6 = 1 → c 36 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k149 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k150 : c 25 = 0 → c 42 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k151 : c 25 = 1 → c 42 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k152 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k153 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k154 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k155 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k156 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k157 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k158 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k159 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k160 : c 11 = 1 → c 51 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k162 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k163 : c 19 = 1 → c 24 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k164 : c 10 = 0 → c 57 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k165 : c 10 = 2 → c 57 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k166 : c 19 = 0 → c 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k167 : c 19 = 2 → c 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k168 : c 9 = 1 → c 25 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k169 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k170 : c 16 = 1 → c 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k171 : c 16 = 2 → c 33 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k172 : c 10 = 0 → c 52 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k173 : c 10 = 1 → c 52 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k174 : c 10 = 2 → c 52 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k175 : c 15 = 0 → c 53 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k176 : c 15 = 1 → c 53 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k177 : c 15 = 2 → c 53 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k178 : c 14 = 1 → c 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k179 : c 14 = 2 → c 22 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k180 : c 23 = 0 → c 33 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k181 : c 23 = 1 → c 33 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k182 : c 23 = 2 → c 33 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k183 : c 5 = 0 → c 53 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k184 : c 5 = 1 → c 53 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k185 : c 5 = 2 → c 53 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k186 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k187 : c 18 = 1 → c 52 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k188 : c 18 = 2 → c 52 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k189 : c 5 = 0 → c 59 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k190 : c 5 = 1 → c 59 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k191 : c 5 = 2 → c 59 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k192 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k193 : c 11 = 1 → c 46 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k194 : c 11 = 2 → c 46 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k195 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k196 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k197 : c 43 = 0 → c 56 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k198 : c 43 = 1 → c 56 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k199 : c 43 = 2 → c 56 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k200 : c 6 = 0 → c 11 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k201 : c 6 = 1 → c 11 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k202 : c 6 = 2 → c 11 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k203 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k204 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k205 : c 1 = 2 → c 29 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k206 : c 14 = 1 → c 30 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k207 : c 14 = 2 → c 30 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k208 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k209 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k210 : c 4 = 1 → c 49 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k211 : c 4 = 2 → c 49 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k212 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k213 : c 49 = 0 → c 56 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k214 : c 49 = 1 → c 56 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k215 : c 49 = 2 → c 56 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k216 : c 11 = 0 → c 58 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k217 : c 11 = 1 → c 58 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k218 : c 11 = 2 → c 58 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k219 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k220 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k221 : c 35 = 0 → c 51 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k222 : c 35 = 1 → c 51 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k223 : c 35 = 2 → c 51 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k224 : c 21 = 1 → c 47 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k225 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k226 : c 21 = 1 → c 52 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k227 : c 21 = 2 → c 52 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k228 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k229 : c 10 = 1 → c 32 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k230 : c 10 = 2 → c 32 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k231 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k232 : c 10 = 0 → c 37 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k233 : c 10 = 1 → c 37 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k234 : c 10 = 2 → c 37 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k235 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k236 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k237 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k238 : c 21 = 1 → c 57 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 21 = 2 → c 57 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 3 = 1 → c 55 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k241 : c 3 = 2 → c 55 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k242 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k243 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k244 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k245 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k246 : c 1 = 1 → c 27 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k247 : c 1 = 2 → c 27 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k248 : c 9 = 0 → c 23 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k249 : c 9 = 1 → c 23 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k250 : c 9 = 2 → c 23 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k251 : c 12 = 0 → c 18 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k252 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k253 : c 2 = 0 → c 58 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k254 : c 2 = 1 → c 58 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k255 : c 2 = 2 → c 58 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k256 : c 35 = 0 → c 37 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k257 : c 35 = 1 → c 37 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k258 : c 35 = 2 → c 37 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k259 : c 39 = 0 → c 51 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k260 : c 39 = 1 → c 51 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k261 : c 39 = 2 → c 51 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k262 : c 52 = 0 → c 54 = 0 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k263 : c 52 = 1 → c 54 = 1 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k264 : c 52 = 2 → c 54 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k265 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k266 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k267 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k268 : c 4 = 0 → c 55 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k269 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k270 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k271 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k272 : c 12 = 0 → c 16 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k273 : c 35 = 0 → c 57 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k274 : c 35 = 1 → c 57 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k275 : c 35 = 2 → c 57 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k276 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k277 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k278 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k279 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k280 : c 0 = 1 → c 14 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k281 : c 0 = 2 → c 14 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k282 : c 44 = 0 → c 54 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k283 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k284 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k285 : c 36 = 0 → c 37 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k286 : c 36 = 1 → c 37 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k287 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k288 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k289 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k290 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k291 : c 43 = 0 → c 59 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k292 : c 43 = 1 → c 59 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k293 : c 43 = 2 → c 59 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k294 : c 13 = 0 → c 53 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k295 : c 13 = 1 → c 53 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k296 : c 13 = 2 → c 53 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k297 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k298 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k299 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k300 : c 28 = 0 → c 54 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k301 : c 28 = 1 → c 54 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k302 : c 28 = 2 → c 54 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k303 : c 26 = 0 → c 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k304 : c 26 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k305 : c 26 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k306 : c 29 = 0 → c 38 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k307 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k308 : c 29 = 2 → c 38 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k309 : c 6 = 0 → c 35 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k310 : c 6 = 1 → c 35 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k311 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k312 : c 20 = 1 → c 50 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k313 : c 20 = 2 → c 50 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k314 : c 35 = 0 → c 40 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k315 : c 35 = 2 → c 40 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k316 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k317 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k318 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k319 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k320 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k321 : c 7 = 1 → c 49 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k322 : c 7 = 2 → c 49 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k323 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k324 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k325 : c 36 = 0 → c 58 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k326 : c 36 = 1 → c 58 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k327 : c 36 = 2 → c 58 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k328 : c 47 = 0 → c 58 = 0 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k329 : c 47 = 1 → c 58 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k330 : c 47 = 2 → c 58 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k331 : c 0 = 0 → c 59 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k332 : c 0 = 1 → c 59 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k333 : c 0 = 2 → c 59 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k334 : c 13 = 0 → c 59 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k335 : c 13 = 1 → c 59 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k336 : c 13 = 2 → c 59 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k337 : c 22 = 1 → c 50 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k338 : c 22 = 2 → c 50 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k339 : c 2 = 1 → c 55 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k340 : c 2 = 2 → c 55 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k341 : c 19 = 2 → c 55 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k342 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k343 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k344 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k345 : c 27 = 1 → c 31 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k346 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k347 : c 3 = 1 → c 18 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k348 : c 3 = 2 → c 18 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k349 : c 45 = 0 → c 50 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k350 : c 45 = 1 → c 50 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k351 : c 45 = 2 → c 50 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k352 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k353 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k354 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k355 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k356 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k357 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k358 : c 9 = 0 → c 56 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k359 : c 9 = 1 → c 56 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k360 : c 9 = 2 → c 56 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k361 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k362 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k363 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k364 : c 0 = 0 → c 50 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k365 : c 0 = 1 → c 50 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k366 : c 0 = 2 → c 50 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k367 : c 3 = 0 → c 46 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k368 : c 3 = 1 → c 46 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k369 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k370 : c 25 = 0 → c 58 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k371 : c 25 = 1 → c 58 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k372 : c 25 = 2 → c 58 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k373:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k111 p0 a0
  have k374:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k117 a0 p0
  have k375:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k144 p0 a0
  have k376:c 41 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k162 p0 a0
  have k377:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k163 a0 p0
  have k378:c 30 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k212 p0 a0
  have k379:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k231 p0 a0
  have k380:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k251 p0 a0
  have k381:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k252 p0 a0
  have k382:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k272 p0 a0
  have k383:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k355 a0 p0
  have k384:c 54 = 2 → c 28 ≠ 0 → c 57 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k239 hu a2
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k226 p2 hu
   let p4:=fun hu=>k264 hu a0
   let p5:=nn (fun hu=>k72 hu p3 p4)
   let p6:=fun hu=>k172 hu p5
   let p7:=fun hu=>k165 hu a2
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k302 hu a0
   let p10:=nn (fun hu=>k36 a1 hu p9)
   let p11:=fun hu=>k83 hu p10
   let p12:=nn (fun hu=>k6 hu p11 a3)
   let p13:=fun hu=>k235 p12 hu
   let p14:=fun hu=>k107 hu a0
   let p15:=nn (fun hu=>k41 p13 hu p14)
   k229 p8 p15
  have k385:c 53 = 1 → c 15 ≠ 0 → c 14 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k184 hu a0
   let p2:=nn (fun hu=>k11 hu p1 a3)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k176 hu a0
   let p5:=nn (fun hu=>k23 a1 p4 hu)
   let p6:=fun hu=>k99 hu p5
   let p7:=nn (fun hu=>k14 p3 hu p6)
   let p8:=fun hu=>k356 p7 hu
   let p9:=fun hu=>k153 p2 hu
   let p10:=nn (fun hu=>k22 p9 a2 hu)
   let p11:=fun hu=>k207 p10 hu
   k39 p0 p8 p11
  have k386:c 31 = 2 → c 33 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k35 hu a2 p0)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k376 hu
   let p4:=fun hu=>k101 a0 hu
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k121 hu p5
   k43 p2 p6 a1
  have k387:c 31 = 0 → c 27 ≠ 1 → c 45 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k361 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a2)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k344 hu a0
   let p4:=nn (fun hu=>k35 p3 a1 hu)
   let p5:=fun hu=>k247 hu p4
   k3 a3 p2 p5
  have k388:c 33 = 2 → c 23 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k382 hu
   let p4:=fun hu=>k171 hu a0
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k112 hu p5
   k15 p2 p6 a2
  have k389:c 8 = 1 → c 14 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu a0
   let p1:=nn (fun hu=>k11 hu p0 a2)
   let p2:=fun hu=>k153 p1 hu
   let p3:=fun hu=>k378 hu
   let p4:=fun hu=>k356 a0 hu
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k207 hu p5
   k22 p2 a1 p6
  have k390:c 1 ≠ 0 → c 27 ≠ 1 → c 31 ≠ 2 → c 1 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k3 a0 a3 hu)
   let p1:=fun hu=>k140 p0 hu
   let p2:=fun hu=>k387 hu a1 p1 a0
   let p3:=nn (fun hu=>k40 p2 hu a2)
   let p4:=fun hu=>k362 p3 hu
   let p5:=nn (fun hu=>k64 hu p4 p1)
   let p6:=fun hu=>k349 p5 hu
   let p7:=fun hu=>k381 hu
   let p8:=fun hu=>k145 hu p3
   let p9:=nn (fun hu=>k28 p7 p8 hu)
   let p10:=fun hu=>k313 p9 hu
   k70 p6 a4 p10
  have k391:c 15 = 0 → c 49 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k383 hu
   let p1:=fun hu=>k242 a0 hu
   let p2:=nn (fun hu=>k69 p1 hu a1)
   let p3:=fun hu=>k321 hu p2
   let p4:=fun hu=>k97 hu a0
   let p5:=nn (fun hu=>k14 p4 a2 hu)
   let p6:=fun hu=>k324 hu p5
   k13 p0 p3 p6
  have k392:c 29 = 1 → c 53 ≠ 1 → c 15 ≠ 0 → c 9 ≠ 2 → c 50 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k23 a2 p0 hu)
   let p2:=fun hu=>k177 p1 hu
   let p3:=nn (fun hu=>k73 hu a1 p2)
   let p4:=fun hu=>k128 hu p3
   let p5:=fun hu=>k294 hu p3
   let p6:=nn (fun hu=>k21 p5 hu a5)
   let p7:=fun hu=>k157 p6 hu
   let p8:=fun hu=>k204 hu a0
   let p9:=nn (fun hu=>k390 p4 p7 hu p8 a4)
   let p10:=fun hu=>k124 p6 hu
   let p11:=fun hu=>k388 hu p10 a3
   k386 p9 p11 p7
  have k393:c 31 = 1 → c 45 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a1)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k381 hu
   let p4:=fun hu=>k145 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k313 p5 hu
   k70 p2 a2 p6
  have k394:c 27 = 1 → c 1 ≠ 0 → c 53 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a3)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k246 hu a0
   let p4:=nn (fun hu=>k3 a1 p3 hu)
   let p5:=fun hu=>k130 p4 hu
   k73 p2 a2 p5
  have k395:c 56 = 2 → c 0 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k215 hu a0
   let p1:=fun hu=>k280 a1 hu
   let p2:=fun hu=>k191 hu a2
   let p3:=fun hu=>k389 hu p1 p2
   let p4:=fun hu=>k391 hu p0 p3
   let p5:=fun hu=>k385 hu p4 p1 p2
   let p6:=fun hu=>k360 hu a0
   let p7:=fun hu=>k365 a1 hu
   let p8:=fun hu=>k336 hu a2
   let p9:=fun hu=>k392 hu p5 p4 p6 p7 p8
   let p10:=fun hu=>k96 hu a0
   let p11:=nn (fun hu=>k37 hu p9 p10)
   let p12:=fun hu=>k203 hu p11
   let p13:=fun hu=>k394 hu p12 p5 p8
   let p14:=fun hu=>k306 p11 hu
   let p15:=fun hu=>k142 a1 hu
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=fun hu=>k137 p16 hu
   let p18:=fun hu=>k387 hu p13 p17 p12
   let p19:=fun hu=>k393 hu p17 p7
   let p20:=nn (fun hu=>k40 p18 p19 hu)
   let p21:=fun hu=>k346 hu p20
   let p22:=nn (fun hu=>k35 hu p13 p21)
   let p23:=fun hu=>k156 hu p22
   let p24:=nn (fun hu=>k386 p20 hu p13)
   let p25:=nn (fun hu=>k388 p24 hu p6)
   let p26:=fun hu=>k124 hu p25
   k21 p23 p26 p8
  have k396:c 26 = 1 → c 39 ≠ 2 → c 42 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k86 a0 hu
   let p2:=nn (fun hu=>k58 a2 p1 hu)
   let p3:=fun hu=>k343 hu p2
   let p4:=nn (fun hu=>k56 hu p0 p3)
   let p5:=fun hu=>k314 hu p4
   let p6:=fun hu=>k304 a0 hu
   let p7:=nn (fun hu=>k54 hu p6 a1)
   let p8:=fun hu=>k195 hu p7
   let p9:=fun hu=>k267 hu p2
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k133 p10 hu
   k46 p5 p11 a3
  have k397:c 39 ≠ 2 → c 42 ≠ 0 → c 26 ≠ 2 → c 44 ≠ 1 → c 46 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu a0 a1 a5
   let p1:=nn (fun hu=>k34 hu p0 a2)
   let p2:=fun hu=>k303 p1 hu
   let p3:=nn (fun hu=>k54 p2 hu a0)
   let p4:=fun hu=>k109 p3 hu
   let p5:=fun hu=>k269 p1 hu
   let p6:=nn (fun hu=>k62 p5 a3 hu)
   let p7:=fun hu=>k93 p6 hu
   k66 a4 p4 p7
  have k398:c 54 = 1 → c 28 ≠ 0 → c 46 ≠ 0 → c 35 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k301 hu a0
   let p2:=nn (fun hu=>k36 a1 p1 hu)
   let p3:=fun hu=>k167 hu p2
   let p4:=nn (fun hu=>k27 hu p0 p3)
   let p5:=fun hu=>k126 p4 hu
   let p6:=fun hu=>k120 hu p2
   let p7:=fun hu=>k283 hu a0
   let p8:=nn (fun hu=>k397 hu p5 p6 p7 a2 a3)
   let p9:=fun hu=>k110 p8 hu
   let p10:=nn (fun hu=>k66 a2 hu p9)
   let p11:=fun hu=>k193 hu p10
   let p12:=nn (fun hu=>k20 hu p11 a4)
   let p13:=fun hu=>k159 p12 hu
   let p14:=fun hu=>k261 p8 hu
   let p15:=nn (fun hu=>k71 p13 hu p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k46 hu p16 a3)
   let p18:=fun hu=>k132 hu p17
   let p19:=fun hu=>k196 hu p8
   let p20:=nn (fun hu=>k45 p18 hu p19)
   let p21:=fun hu=>k266 p20 hu
   let p22:=fun hu=>k314 p17 hu
   let p23:=fun hu=>k375 hu
   let p24:=nn (fun hu=>k56 p22 p23 hu)
   let p25:=fun hu=>k343 p24 hu
   k58 p5 p21 p25
  have k399:c 42 ≠ 0 → c 51 ≠ 0 → c 26 ≠ 2 → c 44 ≠ 1 → c 46 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k397 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k261 p0 hu
   let p2:=nn (fun hu=>k71 a1 hu p1)
   let p3:=fun hu=>k222 hu p2
   let p4:=nn (fun hu=>k46 hu p3 a5)
   let p5:=fun hu=>k132 hu p4
   let p6:=fun hu=>k196 hu p0
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k314 p4 hu
   let p10:=fun hu=>k375 hu
   let p11:=nn (fun hu=>k56 p9 p10 hu)
   let p12:=fun hu=>k343 p11 hu
   k58 a0 p8 p12
  have k400:c 55 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k255 hu a2
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k82 p2 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=fun hu=>k116 hu a2
   let p6:=nn (fun hu=>k8 hu p4 p5)
   let p7:=fun hu=>k367 p6 hu
   let p8:=fun hu=>k275 hu a1
   let p9:=fun hu=>k218 hu a2
   let p10:=fun hu=>k398 hu p3 p7 p8 p9
   let p11:=fun hu=>k384 hu p3 a1 p1
   let p12:=nn (fun hu=>k75 hu p10 p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k380 hu
   let p15:=fun hu=>k262 hu p12
   let p16:=fun hu=>k379 hu
   let p17:=fun hu=>k239 hu a1
   let p18:=nn (fun hu=>k29 p16 hu p17)
   let p19:=fun hu=>k226 p18 hu
   let p20:=nn (fun hu=>k72 p15 p19 hu)
   let p21:=fun hu=>k188 hu p20
   let p22:=nn (fun hu=>k26 p14 hu p21)
   let p23:=fun hu=>k319 p22 hu
   let p24:=nn (fun hu=>k62 p13 p23 hu)
   let p25:=fun hu=>k93 p24 hu
   let p26:=nn (fun hu=>k66 p7 hu p25)
   let p27:=fun hu=>k193 hu p26
   let p28:=nn (fun hu=>k20 hu p27 p9)
   let p29:=fun hu=>k159 p28 hu
   let p30:=fun hu=>k271 hu p24
   let p31:=nn (fun hu=>k399 hu p29 p30 p23 p7 p8)
   let p32:=fun hu=>k85 hu p31
   let p33:=nn (fun hu=>k34 p32 hu p30)
   let p34:=fun hu=>k119 p33 hu
   let p35:=fun hu=>k126 hu p31
   let p36:=fun hu=>k377 hu
   let p37:=nn (fun hu=>k27 p35 p36 hu)
   let p38:=fun hu=>k167 p37 hu
   k36 p3 p34 p38
  have k401:c 46 ≠ 0 → c 26 ≠ 2 → c 54 ≠ 2 → c 28 ≠ 0 → c 42 ≠ 0 → c 57 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k275 hu a5
   let p2:=fun hu=>k398 hu a3 a0 p1 a6
   let p3:=nn (fun hu=>k75 hu p2 a2)
   let p4:=fun hu=>k262 hu p3
   let p5:=fun hu=>k379 hu
   let p6:=fun hu=>k239 hu a5
   let p7:=nn (fun hu=>k29 p5 hu p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=nn (fun hu=>k72 p4 p8 hu)
   let p10:=fun hu=>k188 hu p9
   let p11:=nn (fun hu=>k26 p0 hu p10)
   let p12:=fun hu=>k319 p11 hu
   let p13:=nn (fun hu=>k399 a4 hu a1 p12 a0 p1)
   let p14:=fun hu=>k159 hu p13
   let p15:=nn (fun hu=>k20 p14 hu a6)
   let p16:=fun hu=>k282 hu p3
   let p17:=nn (fun hu=>k62 p16 p12 hu)
   let p18:=fun hu=>k93 p17 hu
   let p19:=nn (fun hu=>k66 a0 hu p18)
   k193 p15 p19
  have k402:c 46 = 0 → c 54 ≠ 2 → c 52 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k367 hu a0
   let p2:=nn (fun hu=>k8 p1 hu a3)
   let p3:=fun hu=>k347 p2 hu
   let p4:=nn (fun hu=>k26 p0 p3 hu)
   let p5:=fun hu=>k188 p4 hu
   let p6:=nn (fun hu=>k72 hu a2 p5)
   let p7:=fun hu=>k262 p6 hu
   let p8:=fun hu=>k91 hu a0
   let p9:=fun hu=>k320 p4 hu
   let p10:=nn (fun hu=>k62 p8 hu p9)
   let p11:=fun hu=>k283 p10 hu
   k75 p7 p11 a1
  have k403:c 19 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k166 a0 hu
   let p2:=fun hu=>k255 hu a2
   let p3:=fun hu=>k384 hu p1 a1 p2
   let p4:=fun hu=>k379 hu
   let p5:=fun hu=>k239 hu a1
   let p6:=nn (fun hu=>k29 p4 hu p5)
   let p7:=fun hu=>k226 p6 hu
   let p8:=fun hu=>k116 hu a2
   let p9:=fun hu=>k402 hu p3 p7 p8
   let p10:=fun hu=>k275 hu a1
   let p11:=fun hu=>k218 hu a2
   let p12:=fun hu=>k398 hu p1 p9 p10 p11
   let p13:=nn (fun hu=>k75 hu p12 p3)
   let p14:=fun hu=>k282 hu p13
   let p15:=fun hu=>k126 a0 hu
   let p16:=nn (fun hu=>k401 p9 hu p3 p1 p15 a1 p11)
   let p17:=fun hu=>k271 p16 hu
   let p18:=nn (fun hu=>k62 p14 hu p17)
   let p19:=fun hu=>k319 hu p18
   let p20:=fun hu=>k262 hu p13
   let p21:=nn (fun hu=>k72 p20 p7 hu)
   let p22:=fun hu=>k188 hu p21
   k26 p0 p19 p22
  have k404:c 27 ≠ 1 → c 15 ≠ 0 → c 31 = 2 → c 45 ≠ 2 → c 4 ≠ 0 → c 56 ≠ 2 → c 38 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k346 hu a2
   let p1:=nn (fun hu=>k35 hu a0 p0)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k336 hu a7
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k124 p4 hu
   let p6:=nn (fun hu=>k386 a2 hu a0)
   let p7:=fun hu=>k182 hu p6
   let p8:=nn (fun hu=>k31 hu p5 p7)
   let p9:=fun hu=>k316 p8 hu
   let p10:=fun hu=>k293 hu a7
   let p11:=nn (fun hu=>k61 p9 hu p10)
   let p12:=fun hu=>k198 p11 hu
   let p13:=nn (fun hu=>k78 hu p12 a5)
   let p14:=fun hu=>k94 hu p13
   let p15:=fun hu=>k213 hu p13
   let p16:=nn (fun hu=>k388 p6 p5 hu)
   let p17:=fun hu=>k354 hu p16
   let p18:=nn (fun hu=>k10 a4 hu p17)
   let p19:=fun hu=>k210 p18 hu
   let p20:=nn (fun hu=>k69 p15 p19 hu)
   let p21:=fun hu=>k244 hu p20
   let p22:=nn (fun hu=>k23 a1 hu p21)
   let p23:=fun hu=>k289 p22 hu
   let p24:=nn (fun hu=>k37 p14 p23 hu)
   let p25:=fun hu=>k308 p24 hu
   let p26:=nn (fun hu=>k51 hu a6 p25)
   let p27:=fun hu=>k135 p26 hu
   let p28:=fun hu=>k245 hu p1
   let p29:=fun hu=>k205 hu p24
   let p30:=nn (fun hu=>k3 p28 hu p29)
   let p31:=fun hu=>k139 p30 hu
   k64 p27 p31 a3
  have k405:c 15 ≠ 0 → c 31 = 2 → c 45 ≠ 2 → c 4 ≠ 0 → c 56 ≠ 2 → c 14 ≠ 1 → c 38 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k404 hu a0 a1 a2 a3 a4 a6 a7)
   let p1:=fun hu=>k191 hu a7
   let p2:=fun hu=>k385 hu a0 a5 p1
   let p3:=fun hu=>k336 hu a7
   let p4:=nn (fun hu=>k394 p0 hu p2 p3)
   let p5:=fun hu=>k203 p4 hu
   let p6:=fun hu=>k128 p4 hu
   let p7:=nn (fun hu=>k73 p6 p2 hu)
   let p8:=fun hu=>k177 hu p7
   let p9:=nn (fun hu=>k23 a0 hu p8)
   let p10:=fun hu=>k289 p9 hu
   let p11:=nn (fun hu=>k37 p5 p10 hu)
   let p12:=fun hu=>k308 p11 hu
   let p13:=nn (fun hu=>k51 hu a6 p12)
   let p14:=fun hu=>k297 p13 hu
   let p15:=fun hu=>k293 hu a7
   let p16:=nn (fun hu=>k61 p14 hu p15)
   let p17:=fun hu=>k198 p16 hu
   let p18:=nn (fun hu=>k78 hu p17 a4)
   let p19:=fun hu=>k358 hu p18
   let p20:=fun hu=>k157 hu p0
   let p21:=nn (fun hu=>k21 hu p20 p3)
   let p22:=fun hu=>k123 p21 hu
   let p23:=fun hu=>k317 hu p16
   let p24:=nn (fun hu=>k31 p22 p23 hu)
   let p25:=fun hu=>k250 hu p24
   let p26:=nn (fun hu=>k15 p19 hu p25)
   let p27:=fun hu=>k353 hu p26
   let p28:=fun hu=>k213 hu p18
   let p29:=fun hu=>k243 p9 hu
   let p30:=nn (fun hu=>k69 p28 p29 hu)
   let p31:=fun hu=>k211 hu p30
   k10 a3 p27 p31
  have k406:c 43 = 1 → c 23 ≠ 0 → c 9 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a3)
   let p2:=fun hu=>k358 hu p1
   let p3:=fun hu=>k317 hu a0
   let p4:=nn (fun hu=>k31 a1 p3 hu)
   let p5:=fun hu=>k250 hu p4
   k15 p2 a2 p5
  have k407:c 43 = 0 → c 29 ≠ 0 → c 56 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k78 p0 hu a2)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k297 hu a0
   let p4:=nn (fun hu=>k51 p3 a3 hu)
   let p5:=fun hu=>k308 hu p4
   k37 a1 p2 p5
  have k408:c 45 ≠ 2 → c 31 ≠ 0 → c 4 ≠ 0 → c 56 ≠ 2 → c 50 ≠ 1 → c 14 ≠ 1 → c 38 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k393 hu a0 a4
   let p1:=nn (fun hu=>k40 a1 p0 hu)
   let p2:=nn (fun hu=>k405 hu p1 a0 a2 a3 a5 a6 a7)
   let p3:=fun hu=>k288 p2 hu
   let p4:=fun hu=>k407 hu p3 a3 a6
   let p5:=fun hu=>k293 hu a7
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k191 hu a7
   let p8:=fun hu=>k389 hu a5 p7
   let p9:=nn (fun hu=>k391 p2 hu p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=nn (fun hu=>k10 a2 hu p10)
   let p12:=fun hu=>k353 p11 hu
   let p13:=nn (fun hu=>k406 p6 hu p12 a3)
   let p14:=fun hu=>k123 hu p13
   let p15:=fun hu=>k336 hu a7
   let p16:=nn (fun hu=>k21 p14 hu p15)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k346 hu p1
   let p19:=nn (fun hu=>k35 hu p17 p18)
   let p20:=fun hu=>k245 hu p19
   let p21:=fun hu=>k175 p2 hu
   let p22:=fun hu=>k295 p16 hu
   let p23:=nn (fun hu=>k73 p21 p22 hu)
   let p24:=fun hu=>k130 hu p23
   let p25:=nn (fun hu=>k3 p20 hu p24)
   let p26:=fun hu=>k139 p25 hu
   let p27:=nn (fun hu=>k64 hu p26 a0)
   let p28:=fun hu=>k135 hu p27
   let p29:=fun hu=>k204 p25 hu
   let p30:=nn (fun hu=>k37 p3 p29 hu)
   let p31:=fun hu=>k308 p30 hu
   k51 p28 a6 p31
  have k409:c 9 ≠ 1 → c 33 ≠ 2 → c 43 = 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu
   let p1:=nn (fun hu=>k406 a2 hu a0 a3)
   let p2:=fun hu=>k180 p1 hu
   let p3:=nn (fun hu=>k43 p2 hu a1)
   let p4:=fun hu=>k170 hu p3
   let p5:=fun hu=>k248 hu p1
   let p6:=nn (fun hu=>k15 p5 a0 hu)
   let p7:=fun hu=>k113 p6 hu
   k24 p0 p4 p7
  have k410:c 31 ≠ 0 → c 4 ≠ 0 → c 56 ≠ 2 → c 50 ≠ 1 → c 14 ≠ 1 → c 38 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k376 hu
   let p1:=nn (fun hu=>k408 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k363 hu p1
   let p3:=nn (fun hu=>k40 a0 hu p2)
   let p4:=fun hu=>k100 p3 hu
   let p5:=nn (fun hu=>k57 p0 p4 hu)
   let p6:=fun hu=>k122 hu p5
   let p7:=fun hu=>k137 hu p1
   let p8:=nn (fun hu=>k51 hu a5 p7)
   let p9:=fun hu=>k297 p8 hu
   let p10:=fun hu=>k293 hu a6
   let p11:=nn (fun hu=>k61 p9 hu p10)
   let p12:=nn (fun hu=>k409 hu p6 p11 a2)
   let p13:=fun hu=>k353 hu p12
   let p14:=nn (fun hu=>k10 a1 p13 hu)
   let p15:=fun hu=>k211 p14 hu
   let p16:=fun hu=>k191 hu a6
   let p17:=fun hu=>k389 hu a4 p16
   let p18:=fun hu=>k391 hu p15 p17
   let p19:=fun hu=>k198 p11 hu
   let p20:=nn (fun hu=>k78 hu p19 a2)
   let p21:=fun hu=>k213 hu p20
   let p22:=nn (fun hu=>k69 p21 hu p15)
   let p23:=fun hu=>k243 hu p22
   let p24:=nn (fun hu=>k23 p18 p23 hu)
   let p25:=fun hu=>k306 hu p8
   let p26:=fun hu=>k385 hu p18 a4 p16
   let p27:=fun hu=>k17 p12 hu
   let p28:=fun hu=>k336 hu a6
   let p29:=fun hu=>k392 hu p26 p18 p27 a3 p28
   let p30:=nn (fun hu=>k37 p25 p29 hu)
   k290 p24 p30
  have k411:c 4 = 2 → c 56 = 0 → c 0 = 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k280 a2 hu
   let p2:=fun hu=>k191 hu a3
   let p3:=fun hu=>k389 hu p1 p2
   let p4:=fun hu=>k391 hu p0 p3
   let p5:=fun hu=>k213 hu a1
   let p6:=nn (fun hu=>k69 p5 hu p0)
   let p7:=fun hu=>k243 hu p6
   let p8:=nn (fun hu=>k23 p4 p7 hu)
   let p9:=fun hu=>k94 hu a1
   let p10:=fun hu=>k385 hu p4 p1 p2
   let p11:=fun hu=>k354 a0 hu
   let p12:=fun hu=>k365 a2 hu
   let p13:=fun hu=>k336 hu a3
   let p14:=fun hu=>k392 hu p10 p4 p11 p12 p13
   let p15:=nn (fun hu=>k37 p9 p14 hu)
   k290 p8 p15
  have k412:c 43 = 1 → c 4 ≠ 0 → c 0 = 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k395 hu a2 a3
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k411 hu p2 a2 a3
   let p4:=nn (fun hu=>k10 a1 hu p3)
   let p5:=fun hu=>k353 p4 hu
   let p6:=nn (fun hu=>k406 a0 hu p5 p1)
   let p7:=fun hu=>k123 hu p6
   let p8:=fun hu=>k336 hu a3
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k365 a2 hu
   let p11:=fun hu=>k280 a2 hu
   let p12:=fun hu=>k142 a2 hu
   let p13:=nn (fun hu=>k410 hu a1 p1 p10 p11 p12 a3)
   let p14:=fun hu=>k344 hu p13
   let p15:=nn (fun hu=>k409 p5 hu a0 p1)
   let p16:=fun hu=>k104 hu p15
   let p17:=nn (fun hu=>k35 p14 hu p16)
   k157 p9 p17
  have k413:c 57 = 2 → c 58 = 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu a0 a1
   let p1:=fun hu=>k403 hu a0 a1
   let p2:=fun hu=>k377 hu
   let p3:=nn (fun hu=>k27 p1 p2 hu)
   let p4:=fun hu=>k341 p3 hu
   let p5:=nn (fun hu=>k77 hu p0 p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k379 hu
   let p8:=fun hu=>k239 hu a0
   let p9:=nn (fun hu=>k29 p7 hu p8)
   let p10:=fun hu=>k224 p9 hu
   let p11:=fun hu=>k330 hu a1
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k219 hu p12
   let p14:=fun hu=>k333 hu a2
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k395 hu p15 a2
   let p17:=fun hu=>k365 p15 hu
   let p18:=fun hu=>k280 p15 hu
   let p19:=fun hu=>k142 p15 hu
   let p20:=nn (fun hu=>k410 hu p6 p16 p17 p18 p19 a2)
   let p21:=fun hu=>k412 hu p6 p15 a2
   let p22:=fun hu=>k293 hu a2
   let p23:=nn (fun hu=>k61 hu p21 p22)
   let p24:=fun hu=>k297 hu p23
   let p25:=nn (fun hu=>k51 p24 p19 hu)
   let p26:=fun hu=>k137 p25 hu
   let p27:=nn (fun hu=>k407 p23 hu p16 p19)
   let p28:=fun hu=>k203 hu p27
   let p29:=nn (fun hu=>k387 p20 hu p26 p28)
   let p30:=fun hu=>k288 hu p27
   let p31:=fun hu=>k191 hu a2
   let p32:=fun hu=>k385 hu p30 p18 p31
   let p33:=fun hu=>k336 hu a2
   k394 p29 p28 p32 p33
  have k414:c 4 ≠ 0 → c 0 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu a1 a2
   let p1:=fun hu=>k365 a1 hu
   let p2:=fun hu=>k280 a1 hu
   let p3:=fun hu=>k142 a1 hu
   let p4:=nn (fun hu=>k410 hu a0 p0 p1 p2 p3 a2)
   let p5:=fun hu=>k412 hu a0 a1 a2
   let p6:=fun hu=>k293 hu a2
   let p7:=nn (fun hu=>k61 hu p5 p6)
   let p8:=fun hu=>k297 hu p7
   let p9:=nn (fun hu=>k51 p8 p3 hu)
   let p10:=fun hu=>k137 p9 hu
   let p11:=nn (fun hu=>k407 p7 hu p0 p3)
   let p12:=fun hu=>k203 hu p11
   let p13:=nn (fun hu=>k387 p4 hu p10 p12)
   let p14:=fun hu=>k288 hu p11
   let p15:=fun hu=>k191 hu a2
   let p16:=fun hu=>k385 hu p14 p2 p15
   let p17:=fun hu=>k336 hu a2
   k394 p13 p12 p16 p17
  have k415:c 43 = 0 → c 0 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k414 hu a1 a2)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k197 a0 hu
   let p4:=fun hu=>k395 hu a1 a2
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k359 hu p5
   let p7:=nn (fun hu=>k15 p2 p6 hu)
   let p8:=fun hu=>k250 p7 hu
   let p9:=nn (fun hu=>k31 p0 hu p8)
   let p10:=fun hu=>k124 hu p9
   let p11:=fun hu=>k336 hu a2
   let p12:=nn (fun hu=>k21 hu p10 p11)
   let p13:=fun hu=>k142 a1 hu
   let p14:=nn (fun hu=>k407 a0 hu p4 p13)
   let p15:=fun hu=>k203 hu p14
   let p16:=fun hu=>k288 hu p14
   let p17:=fun hu=>k280 a1 hu
   let p18:=fun hu=>k191 hu a2
   let p19:=fun hu=>k385 hu p16 p17 p18
   let p20:=fun hu=>k394 hu p15 p19 p11
   let p21:=fun hu=>k297 hu a0
   let p22:=nn (fun hu=>k51 p21 p13 hu)
   let p23:=fun hu=>k137 p22 hu
   let p24:=fun hu=>k387 hu p20 p23 p15
   let p25:=fun hu=>k365 a1 hu
   let p26:=fun hu=>k393 hu p23 p25
   let p27:=nn (fun hu=>k40 p24 p26 hu)
   let p28:=fun hu=>k346 hu p27
   let p29:=nn (fun hu=>k35 hu p20 p28)
   k156 p12 p29
  have k416:c 35 = 2 → c 39 ≠ 2 → c 34 ≠ 1 → c 6 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k12 a3 hu p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k20 hu p2 a4)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k134 hu a0
   let p6:=nn (fun hu=>k45 hu a2 p5)
   let p7:=fun hu=>k195 p6 hu
   let p8:=nn (fun hu=>k54 p7 hu a1)
   let p9:=fun hu=>k260 p8 hu
   let p10:=fun hu=>k223 a0 hu
   k71 p4 p9 p10
  have k417:c 26 = 2 → c 34 ≠ 1 → c 35 ≠ 0 → c 10 ≠ 0 → c 52 ≠ 1 → c 54 ≠ 1 → c 36 = 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k88 hu a6
   let p2:=fun hu=>k285 a6 hu
   let p3:=fun hu=>k305 a0 hu
   let p4:=fun hu=>k147 hu a6
   let p5:=fun hu=>k416 hu p3 a1 p4 a7
   let p6:=nn (fun hu=>k46 a2 hu p5)
   let p7:=fun hu=>k257 p6 hu
   let p8:=nn (fun hu=>k50 p2 p7 hu)
   let p9:=fun hu=>k234 hu p8
   let p10:=nn (fun hu=>k18 a3 hu p9)
   let p11:=fun hu=>k229 p10 hu
   let p12:=nn (fun hu=>k41 p1 p11 hu)
   let p13:=fun hu=>k107 p12 hu
   let p14:=nn (fun hu=>k75 hu a5 p13)
   let p15:=fun hu=>k282 hu p14
   let p16:=fun hu=>k271 a0 hu
   let p17:=nn (fun hu=>k62 p15 hu p16)
   let p18:=fun hu=>k319 hu p17
   let p19:=fun hu=>k262 hu p14
   let p20:=nn (fun hu=>k72 p19 a4 hu)
   let p21:=fun hu=>k188 hu p20
   k26 p0 p18 p21
  have k418:c 35 ≠ 2 → c 44 ≠ 0 → c 26 ≠ 2 → c 42 ≠ 0 → c 35 ≠ 0 → c 10 ≠ 0 → c 52 ≠ 1 → c 54 ≠ 1 → c 46 ≠ 0 → c 36 = 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k88 hu a9
   let p2:=fun hu=>k285 a9 hu
   let p3:=nn (fun hu=>k46 a4 hu a0)
   let p4:=fun hu=>k257 p3 hu
   let p5:=nn (fun hu=>k50 p2 p4 hu)
   let p6:=fun hu=>k234 hu p5
   let p7:=nn (fun hu=>k18 a5 hu p6)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k41 p1 p8 hu)
   let p10:=fun hu=>k107 p9 hu
   let p11:=nn (fun hu=>k75 hu a7 p10)
   let p12:=fun hu=>k262 hu p11
   let p13:=nn (fun hu=>k72 p12 a6 hu)
   let p14:=fun hu=>k188 hu p13
   let p15:=nn (fun hu=>k26 p0 hu p14)
   let p16:=fun hu=>k319 p15 hu
   let p17:=nn (fun hu=>k399 a3 hu a2 p16 a8 a0)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k20 p18 hu a10)
   let p20:=nn (fun hu=>k62 a1 p16 hu)
   let p21:=fun hu=>k93 p20 hu
   let p22:=nn (fun hu=>k66 a8 hu p21)
   k193 p19 p22
  have k419:c 42 ≠ 0 → c 35 ≠ 0 → c 10 ≠ 0 → c 52 ≠ 1 → c 54 ≠ 1 → c 26 ≠ 1 → c 46 ≠ 0 → c 42 ≠ 2 → c 36 = 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k285 a8 hu
   let p1:=nn (fun hu=>k58 a0 hu a7)
   let p2:=fun hu=>k266 hu p1
   let p3:=fun hu=>k417 hu p2 a1 a2 a3 a4 a8 a9
   let p4:=nn (fun hu=>k34 hu a5 p3)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k418 hu p5 p3 a0 a1 a2 a3 a4 a6 a8 a9)
   let p7:=fun hu=>k258 p6 hu
   let p8:=nn (fun hu=>k50 p0 hu p7)
   let p9:=fun hu=>k233 hu p8
   let p10:=nn (fun hu=>k18 a2 p9 hu)
   let p11:=fun hu=>k174 p10 hu
   let p12:=nn (fun hu=>k72 hu a3 p11)
   let p13:=fun hu=>k262 p12 hu
   let p14:=fun hu=>k147 hu a8
   let p15:=nn (fun hu=>k416 p6 hu p2 p14 a9)
   let p16:=fun hu=>k110 p15 hu
   let p17:=nn (fun hu=>k66 a6 hu p16)
   let p18:=fun hu=>k92 hu p17
   let p19:=nn (fun hu=>k62 p5 p18 hu)
   let p20:=fun hu=>k284 p19 hu
   k75 p13 a4 p20
  have k420:c 35 ≠ 0 → c 10 ≠ 0 → c 11 ≠ 2 → c 52 ≠ 1 → c 54 ≠ 1 → c 26 ≠ 1 → c 46 ≠ 0 → c 42 ≠ 2 → c 36 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k419 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k85 hu p0
   let p2:=nn (fun hu=>k34 p1 a5 hu)
   let p3:=nn (fun hu=>k417 p2 hu a0 a1 a3 a4 a8 a2)
   let p4:=fun hu=>k342 hu p0
   let p5:=fun hu=>k375 hu
   let p6:=nn (fun hu=>k56 p4 p5 hu)
   let p7:=fun hu=>k315 hu p6
   let p8:=nn (fun hu=>k46 a0 hu p7)
   k133 p3 p8
  have k421:c 21 = 1 → c 54 ≠ 1 → c 26 ≠ 1 → c 46 ≠ 0 → c 42 ≠ 2 → c 36 = 0 → c 57 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a6)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k164 hu p1
   let p4:=fun hu=>k226 a0 hu
   k420 p2 p3 a7 p4 a1 a2 a3 a4 a5
  have k422:c 52 ≠ 1 → c 35 ≠ 0 → c 52 ≠ 2 → c 54 ≠ 1 → c 26 ≠ 1 → c 46 ≠ 0 → c 42 ≠ 2 → c 36 = 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k72 hu a0 a2)
   let p1:=fun hu=>k172 hu p0
   k420 a1 p1 a8 a0 a3 a4 a5 a6 a7
  have k423:c 39 = 2 → c 44 ≠ 2 → c 26 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k34 hu a2 p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k110 a0 hu
   let p4:=nn (fun hu=>k66 a3 hu p3)
   let p5:=fun hu=>k92 hu p4
   k62 p2 p5 a1
  have k424:c 35 = 1 → c 10 ≠ 1 → c 37 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a3)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k257 a0 hu
   let p4:=nn (fun hu=>k50 a2 p3 hu)
   let p5:=fun hu=>k234 hu p4
   k18 p2 a1 p5
  have k425:c 19 = 2 → c 36 = 0 → c 55 ≠ 0 → c 57 ≠ 2 → c 2 ≠ 2 → c 11 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k379 hu
   let p2:=fun hu=>k341 a0 hu
   let p3:=nn (fun hu=>k77 a2 hu p2)
   let p4:=fun hu=>k339 hu p3
   let p5:=nn (fun hu=>k6 hu p4 a4)
   let p6:=fun hu=>k82 p5 hu
   let p7:=fun hu=>k167 a0 hu
   let p8:=nn (fun hu=>k36 p6 hu p7)
   let p9:=fun hu=>k301 p8 hu
   let p10:=fun hu=>k119 hu p8
   let p11:=fun hu=>k240 hu p3
   let p12:=nn (fun hu=>k8 hu p11 a6)
   let p13:=fun hu=>k367 p12 hu
   let p14:=fun hu=>k127 a0 hu
   let p15:=fun hu=>k421 hu p9 p10 p13 p14 a1 a3 a5
   let p16:=nn (fun hu=>k29 p1 p15 hu)
   let p17:=fun hu=>k131 hu p16
   let p18:=nn (fun hu=>k25 hu p0 p17)
   let p19:=fun hu=>k186 p18 hu
   let p20:=fun hu=>k227 p16 hu
   let p21:=nn (fun hu=>k422 hu p19 p20 p9 p10 p13 p14 a1 a5)
   let p22:=fun hu=>k173 hu p21
   let p23:=fun hu=>k285 a1 hu
   let p24:=fun hu=>k424 hu p22 p23 a3
   let p25:=nn (fun hu=>k46 p19 p24 hu)
   let p26:=fun hu=>k380 hu
   let p27:=fun hu=>k187 hu p21
   let p28:=nn (fun hu=>k26 p26 p27 hu)
   let p29:=fun hu=>k320 p28 hu
   let p30:=fun hu=>k423 hu p29 p10 p13
   let p31:=fun hu=>k147 hu a1
   let p32:=nn (fun hu=>k416 p25 p30 hu p31 a5)
   let p33:=fun hu=>k375 hu
   let p34:=fun hu=>k315 p25 hu
   let p35:=nn (fun hu=>k56 hu p33 p34)
   let p36:=fun hu=>k342 p35 hu
   let p37:=nn (fun hu=>k58 p36 hu p14)
   k266 p32 p37
  have k426:c 26 ≠ 1 → c 44 ≠ 2 → c 35 = 2 → c 42 ≠ 0 → c 6 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k311 hu a2
   let p1:=nn (fun hu=>k12 a4 hu p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k20 hu p2 a5)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k223 a2 hu
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k260 hu p6
   let p8:=fun hu=>k192 p3 hu
   let p9:=fun hu=>k423 hu a1 a0 p8
   let p10:=nn (fun hu=>k54 hu p7 p9)
   let p11:=fun hu=>k303 hu p10
   let p12:=nn (fun hu=>k34 p11 a0 hu)
   let p13:=nn (fun hu=>k416 a2 p9 hu a4 a5)
   let p14:=fun hu=>k266 p13 hu
   let p15:=nn (fun hu=>k58 a3 p14 hu)
   k87 p12 p15
  have k427:c 52 = 1 → c 35 = 2 → c 28 ≠ 0 → c 42 ≠ 0 → c 6 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k187 hu a0
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k320 p2 hu
   let p4:=nn (fun hu=>k426 hu p3 a1 a3 a4 a5)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k62 hu p5 p3)
   let p7:=fun hu=>k282 p6 hu
   let p8:=fun hu=>k263 a0 hu
   let p9:=fun hu=>k119 p4 hu
   let p10:=nn (fun hu=>k36 a2 p9 hu)
   let p11:=fun hu=>k302 p10 hu
   k75 p7 p8 p11
  have k428:c 10 = 0 → c 52 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k79 p1 hu a2)
   let p3:=fun hu=>k238 hu p2
   let p4:=fun hu=>k172 a0 hu
   let p5:=nn (fun hu=>k72 p4 a1 hu)
   let p6:=fun hu=>k227 hu p5
   k29 p0 p3 p6
  have k429:c 35 = 2 → c 28 ≠ 0 → c 42 ≠ 0 → c 37 ≠ 0 → c 6 ≠ 0 → c 32 ≠ 0 → c 57 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k427 hu a0 a1 a2 a4 a7
   let p1:=fun hu=>k428 hu p0 a6
   let p2:=fun hu=>k258 a0 hu
   let p3:=nn (fun hu=>k50 a3 hu p2)
   let p4:=fun hu=>k233 hu p3
   let p5:=nn (fun hu=>k18 p1 p4 hu)
   let p6:=fun hu=>k174 p5 hu
   let p7:=nn (fun hu=>k72 hu p0 p6)
   let p8:=fun hu=>k262 p7 hu
   let p9:=fun hu=>k230 p5 hu
   let p10:=nn (fun hu=>k41 a5 hu p9)
   let p11:=fun hu=>k106 p10 hu
   let p12:=nn (fun hu=>k75 p8 p11 hu)
   let p13:=fun hu=>k284 hu p12
   let p14:=nn (fun hu=>k426 hu p13 a0 a2 a4 a7)
   let p15:=fun hu=>k302 hu p12
   let p16:=nn (fun hu=>k36 a1 hu p15)
   k119 p14 p16
  have k430:c 35 = 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k273 a0 hu
   let p2:=nn (fun hu=>k79 p1 hu a1)
   let p3:=fun hu=>k238 hu p2
   let p4:=fun hu=>k186 hu a0
   let p5:=fun hu=>k374 hu
   let p6:=nn (fun hu=>k25 p4 p5 hu)
   let p7:=fun hu=>k131 p6 hu
   k29 p0 p3 p7
  have k431:c 36 = 0 → c 55 ≠ 0 → c 57 ≠ 2 → c 2 ≠ 2 → c 11 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k425 hu a0 a1 a2 a3 a4 a5
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k166 p2 hu
   let p4:=fun hu=>k126 p2 hu
   let p5:=fun hu=>k285 a0 hu
   let p6:=fun hu=>k147 hu a0
   let p7:=fun hu=>k88 hu a0
   let p8:=fun hu=>k429 hu p3 p4 p5 p6 p7 a2 a4
   let p9:=fun hu=>k430 hu a2
   let p10:=nn (fun hu=>k46 p9 hu p8)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k424 p10 hu p5 a2)
   let p13:=fun hu=>k19 hu p12
   let p14:=fun hu=>k173 p12 hu
   let p15:=fun hu=>k229 p12 hu
   let p16:=nn (fun hu=>k41 p7 p15 hu)
   let p17:=fun hu=>k107 p16 hu
   let p18:=fun hu=>k402 hu p17 p14 a5
   let p19:=fun hu=>k398 hu p3 p18 p8 a4
   let p20:=fun hu=>k417 hu p11 p9 p13 p14 p19 a0 a4
   let p21:=nn (fun hu=>k418 p8 hu p20 p4 p9 p13 p14 p19 p18 a0 a4)
   let p22:=nn (fun hu=>k75 hu p19 p17)
   k282 p21 p22
  have k432:c 54 ≠ 2 → c 54 ≠ 1 → c 52 ≠ 1 → c 42 ≠ 0 → c 35 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k75 hu a1 a0)
   let p1:=fun hu=>k282 hu p0
   let p2:=fun hu=>k380 hu
   let p3:=fun hu=>k262 hu p0
   let p4:=nn (fun hu=>k72 p3 a2 hu)
   let p5:=fun hu=>k188 hu p4
   let p6:=nn (fun hu=>k26 p2 hu p5)
   let p7:=fun hu=>k319 p6 hu
   let p8:=nn (fun hu=>k62 p1 p7 hu)
   let p9:=fun hu=>k271 hu p8
   let p10:=fun hu=>k116 hu a5
   let p11:=fun hu=>k402 hu a0 a2 p10
   let p12:=nn (fun hu=>k399 a3 hu p9 p7 p11 a4)
   let p13:=fun hu=>k159 hu p12
   let p14:=fun hu=>k93 p8 hu
   let p15:=nn (fun hu=>k66 p11 hu p14)
   let p16:=fun hu=>k193 hu p15
   let p17:=fun hu=>k218 hu a5
   k20 p13 p16 p17
  have k433:c 54 = 2 → c 28 ≠ 0 → c 32 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k41 hu a2 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k302 hu a0
   let p4:=nn (fun hu=>k36 a1 hu p3)
   let p5:=fun hu=>k83 hu p4
   k6 p2 p5 a3
  have k434:c 28 ≠ 0 → c 52 ≠ 1 → c 42 ≠ 0 → c 35 ≠ 2 → c 32 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k255 hu a5
   let p1:=fun hu=>k433 hu a0 a4 p0
   let p2:=nn (fun hu=>k432 p1 hu a1 a2 a3 a5)
   let p3:=fun hu=>k116 hu a5
   let p4:=fun hu=>k402 hu p1 a1 p3
   let p5:=fun hu=>k218 hu a5
   k398 p2 a0 p4 a3 p5
  have k435:c 28 = 0 → c 55 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k82 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k339 p1 hu
   let p3:=fun hu=>k166 hu a0
   let p4:=fun hu=>k377 hu
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k341 p5 hu
   k77 a1 p2 p6
  have k436:c 52 = 1 → c 10 ≠ 0 → c 54 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a2)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k173 hu a0
   let p4:=nn (fun hu=>k18 a1 p3 hu)
   let p5:=fun hu=>k230 p4 hu
   k41 p2 a3 p5
  have k437:c 35 ≠ 2 → c 55 ≠ 0 → c 57 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a3
   let p1:=fun hu=>k435 hu a1 p0
   let p2:=fun hu=>k218 hu a3
   let p3:=fun hu=>k116 hu a3
   let p4:=fun hu=>k431 hu a1 a2 p0 p2 p3
   let p5:=fun hu=>k327 hu a3
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k89 hu p6
   let p8:=fun hu=>k433 hu p1 p7 p0
   let p9:=fun hu=>k430 hu a2
   let p10:=nn (fun hu=>k46 p9 hu a0)
   let p11:=fun hu=>k274 p10 hu
   let p12:=nn (fun hu=>k79 hu p11 a2)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k436 hu p13 p8 p7
   let p15:=fun hu=>k402 hu p8 p14 p3
   let p16:=fun hu=>k398 hu p1 p15 a0 p2
   let p17:=nn (fun hu=>k75 hu p16 p8)
   let p18:=fun hu=>k282 hu p17
   let p19:=fun hu=>k380 hu
   let p20:=fun hu=>k262 hu p17
   let p21:=nn (fun hu=>k72 p20 p14 hu)
   let p22:=fun hu=>k188 hu p21
   let p23:=nn (fun hu=>k26 p19 hu p22)
   let p24:=fun hu=>k319 p23 hu
   let p25:=nn (fun hu=>k434 p1 p14 hu a0 p7 a3)
   let p26:=fun hu=>k85 hu p25
   let p27:=fun hu=>k126 hu p25
   let p28:=fun hu=>k377 hu
   let p29:=nn (fun hu=>k27 p27 p28 hu)
   let p30:=fun hu=>k167 p29 hu
   let p31:=nn (fun hu=>k36 p1 hu p30)
   let p32:=fun hu=>k119 hu p31
   let p33:=nn (fun hu=>k34 p26 p32 hu)
   let p34:=fun hu=>k271 p33 hu
   k62 p18 p24 p34
  have k438:c 54 = 0 → c 44 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k282 hu a0
   let p2:=nn (fun hu=>k62 p1 hu a1)
   let p3:=fun hu=>k319 hu p2
   let p4:=fun hu=>k262 hu a0
   let p5:=nn (fun hu=>k72 p4 a2 hu)
   let p6:=fun hu=>k188 hu p5
   k26 p0 p3 p6
  have k439:c 55 ≠ 0 → c 57 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k255 hu a2
   let p1:=fun hu=>k435 hu a0 p0
   let p2:=fun hu=>k218 hu a2
   let p3:=fun hu=>k116 hu a2
   let p4:=fun hu=>k431 hu a0 a1 p0 p2 p3
   let p5:=fun hu=>k327 hu a2
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k89 hu p6
   let p8:=fun hu=>k433 hu p1 p7 p0
   let p9:=fun hu=>k286 p6 hu
   let p10:=nn (fun hu=>k437 hu a0 a1 a2)
   let p11:=fun hu=>k258 p10 hu
   let p12:=nn (fun hu=>k50 hu p9 p11)
   let p13:=fun hu=>k232 hu p12
   let p14:=fun hu=>k436 hu p13 p8 p7
   let p15:=fun hu=>k402 hu p8 p14 p3
   let p16:=fun hu=>k148 hu p6
   let p17:=fun hu=>k311 hu p10
   let p18:=nn (fun hu=>k12 hu p16 p17)
   let p19:=fun hu=>k200 p18 hu
   let p20:=nn (fun hu=>k20 p19 hu p2)
   let p21:=fun hu=>k193 p20 hu
   let p22:=nn (fun hu=>k66 p15 p21 hu)
   let p23:=fun hu=>k93 hu p22
   let p24:=fun hu=>k438 hu p23 p14
   let p25:=nn (fun hu=>k75 p24 hu p8)
   let p26:=fun hu=>k283 hu p25
   let p27:=nn (fun hu=>k62 hu p26 p23)
   let p28:=fun hu=>k269 hu p27
   let p29:=fun hu=>k160 p20 hu
   let p30:=fun hu=>k223 p10 hu
   let p31:=nn (fun hu=>k71 hu p29 p30)
   let p32:=fun hu=>k259 hu p31
   let p33:=fun hu=>k110 hu p22
   let p34:=nn (fun hu=>k54 p32 hu p33)
   let p35:=fun hu=>k304 hu p34
   let p36:=fun hu=>k301 hu p25
   let p37:=nn (fun hu=>k36 p1 p36 hu)
   let p38:=fun hu=>k120 hu p37
   k34 p28 p35 p38
  have k440:c 43 = 1 → c 56 ≠ 2 → c 29 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a1)
   let p2:=fun hu=>k94 hu p1
   let p3:=fun hu=>k298 hu a0
   let p4:=nn (fun hu=>k51 a3 p3 hu)
   let p5:=fun hu=>k308 hu p4
   k37 p2 a2 p5
  have k441:c 50 ≠ 1 → c 31 ≠ 2 → c 45 ≠ 1 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k70 a3 a0 hu)
   let p1:=fun hu=>k351 hu p0
   let p2:=fun hu=>k393 hu p1 a0
   let p3:=nn (fun hu=>k40 hu p2 a1)
   let p4:=nn (fun hu=>k64 hu a2 p1)
   k361 p3 p4
  have k442:c 8 = 1 → c 15 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=nn (fun hu=>k23 hu p0 a1)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k383 hu
   let p4:=fun hu=>k323 hu a0
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k322 p5 hu
   k69 p2 a2 p6
  have k443:c 50 ≠ 1 → c 1 ≠ 2 → c 45 ≠ 1 → c 27 ≠ 0 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k70 a4 a0 hu)
   let p1:=fun hu=>k351 hu p0
   let p2:=nn (fun hu=>k64 hu a2 p1)
   let p3:=fun hu=>k138 hu p2
   let p4:=nn (fun hu=>k3 p3 hu a1)
   let p5:=nn (fun hu=>k441 a0 hu a2 a4)
   let p6:=fun hu=>k346 hu p5
   let p7:=nn (fun hu=>k35 a3 hu p6)
   k246 p4 p7
  have k444:c 29 ≠ 0 → c 27 ≠ 0 → c 43 = 0 → c 56 ≠ 2 → c 29 ≠ 1 → c 0 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 a5 hu
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k37 a0 a4 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k407 a2 a0 a3 hu)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k364 a5 hu
   let p7:=nn (fun hu=>k443 hu p3 p5 a1 p6)
   let p8:=fun hu=>k337 hu p7
   let p9:=nn (fun hu=>k30 p1 p8 hu)
   let p10:=fun hu=>k179 hu p9
   let p11:=nn (fun hu=>k22 p0 hu p10)
   let p12:=fun hu=>k154 hu p11
   let p13:=nn (fun hu=>k11 hu p12 a6)
   let p14:=fun hu=>k276 p13 hu
   let p15:=fun hu=>k290 hu p2
   let p16:=fun hu=>k197 a2 hu
   let p17:=nn (fun hu=>k78 p16 hu a3)
   let p18:=fun hu=>k214 hu p17
   let p19:=fun hu=>k442 hu p15 p18
   let p20:=fun hu=>k378 hu
   let p21:=fun hu=>k206 p11 hu
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k357 hu p22
   k14 p14 p19 p23
  have k445:c 50 = 1 → c 45 ≠ 1 → c 1 ≠ 0 → c 53 ≠ 0 → c 27 ≠ 0 → c 49 ≠ 1 → c 14 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k337 hu a0
   let p2:=nn (fun hu=>k30 p0 p1 hu)
   let p3:=fun hu=>k179 hu p2
   let p4:=nn (fun hu=>k22 a6 hu p3)
   let p5:=fun hu=>k154 hu p4
   let p6:=nn (fun hu=>k11 hu p5 a7)
   let p7:=fun hu=>k276 p6 hu
   let p8:=fun hu=>k378 hu
   let p9:=fun hu=>k206 p4 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k357 hu p10
   let p12:=nn (fun hu=>k14 p7 hu p11)
   let p13:=nn (fun hu=>k442 p12 hu a5)
   let p14:=fun hu=>k177 p13 hu
   let p15:=nn (fun hu=>k73 a3 hu p14)
   let p16:=fun hu=>k129 hu p15
   let p17:=nn (fun hu=>k3 a2 p16 hu)
   let p18:=fun hu=>k140 p17 hu
   let p19:=nn (fun hu=>k64 hu a1 p18)
   let p20:=fun hu=>k361 hu p19
   let p21:=fun hu=>k247 p17 hu
   let p22:=nn (fun hu=>k35 a4 hu p21)
   let p23:=fun hu=>k345 p22 hu
   let p24:=fun hu=>k381 hu
   let p25:=fun hu=>k312 hu a0
   let p26:=nn (fun hu=>k28 p24 p25 hu)
   let p27:=fun hu=>k146 p26 hu
   k40 p20 p23 p27
  have k446:c 45 ≠ 1 → c 15 ≠ 0 → c 1 ≠ 0 → c 53 ≠ 0 → c 27 ≠ 0 → c 49 ≠ 1 → c 0 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k364 a6 hu
   let p2:=fun hu=>k279 a6 hu
   let p3:=fun hu=>k445 hu a0 a2 a3 a4 a5 p2 a7
   let p4:=nn (fun hu=>k70 p1 p3 hu)
   let p5:=fun hu=>k338 hu p4
   let p6:=nn (fun hu=>k30 p0 hu p5)
   let p7:=fun hu=>k178 hu p6
   let p8:=fun hu=>k385 hu a1 p7 a7
   let p9:=nn (fun hu=>k443 p3 hu a0 a4 p1)
   let p10:=fun hu=>k130 p9 hu
   k73 a3 p8 p10
  have k447:c 56 ≠ 2 → c 29 ≠ 1 → c 9 ≠ 0 → c 0 = 0 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k141 a3 hu
   let p1:=fun hu=>k440 hu a0 a1 p0
   let p2:=fun hu=>k293 hu a4
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k316 hu p3
   let p5:=fun hu=>k197 p3 hu
   let p6:=nn (fun hu=>k78 p5 hu a0)
   let p7:=fun hu=>k359 hu p6
   let p8:=nn (fun hu=>k15 a2 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k31 p4 hu p9)
   let p11:=fun hu=>k124 hu p10
   let p12:=fun hu=>k336 hu a4
   let p13:=nn (fun hu=>k21 hu p11 p12)
   let p14:=fun hu=>k294 p13 hu
   let p15:=fun hu=>k156 p13 hu
   let p16:=fun hu=>k191 hu a4
   let p17:=nn (fun hu=>k444 hu p15 p3 a0 a1 a3 p16)
   let p18:=fun hu=>k203 hu p17
   let p19:=fun hu=>k288 hu p17
   let p20:=fun hu=>k214 hu p6
   let p21:=nn (fun hu=>k446 hu p19 p18 p14 p15 p20 a3 p16)
   let p22:=fun hu=>k139 hu p21
   let p23:=nn (fun hu=>k3 p18 p22 hu)
   let p24:=fun hu=>k130 p23 hu
   let p25:=nn (fun hu=>k73 p14 hu p24)
   let p26:=fun hu=>k373 hu
   let p27:=fun hu=>k364 a3 hu
   let p28:=fun hu=>k350 p21 hu
   let p29:=nn (fun hu=>k70 p27 p28 hu)
   let p30:=fun hu=>k338 hu p29
   let p31:=nn (fun hu=>k30 p26 hu p30)
   let p32:=fun hu=>k178 hu p31
   k385 p25 p19 p32 p16
  have k448:c 50 ≠ 1 → c 33 ≠ 2 → c 15 ≠ 0 → c 1 ≠ 0 → c 50 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k373 hu
   let p1:=nn (fun hu=>k70 a4 a0 hu)
   let p2:=fun hu=>k338 hu p1
   let p3:=nn (fun hu=>k30 p0 hu p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k191 hu a5
   let p6:=fun hu=>k385 hu a2 p4 p5
   let p7:=fun hu=>k336 hu a5
   let p8:=fun hu=>k394 hu a3 p6 p7
   let p9:=fun hu=>k351 hu p1
   let p10:=fun hu=>k387 hu p8 p9 a3
   let p11:=fun hu=>k393 hu p9 a0
   let p12:=fun hu=>k386 hu a1 p8
   k40 p10 p11 p12
  have k449:c 29 = 0 → c 15 ≠ 1 → c 53 ≠ 0 → c 31 ≠ 2 → c 45 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k203 hu a0
   let p1:=fun hu=>k288 hu a0
   let p2:=nn (fun hu=>k23 p1 a1 hu)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k73 a2 hu p3)
   let p5:=fun hu=>k129 hu p4
   let p6:=nn (fun hu=>k3 p0 p5 hu)
   let p7:=fun hu=>k140 p6 hu
   let p8:=nn (fun hu=>k64 hu a4 p7)
   let p9:=fun hu=>k361 hu p8
   let p10:=fun hu=>k295 hu p4
   let p11:=nn (fun hu=>k21 hu p10 a5)
   let p12:=fun hu=>k156 p11 hu
   let p13:=fun hu=>k247 p6 hu
   let p14:=nn (fun hu=>k35 p12 hu p13)
   let p15:=fun hu=>k345 p14 hu
   k40 p9 p15 a3
  have k450:c 53 = 1 → c 1 ≠ 0 → c 50 = 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu a2
   let p1:=fun hu=>k129 hu a0
   let p2:=nn (fun hu=>k3 a1 p1 hu)
   let p3:=fun hu=>k140 p2 hu
   let p4:=nn (fun hu=>k64 hu p0 p3)
   let p5:=fun hu=>k361 hu p4
   let p6:=fun hu=>k295 hu a0
   let p7:=nn (fun hu=>k21 hu p6 a3)
   let p8:=fun hu=>k156 p7 hu
   let p9:=fun hu=>k247 p2 hu
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k345 p10 hu
   let p12:=fun hu=>k381 hu
   let p13:=fun hu=>k312 hu a2
   let p14:=nn (fun hu=>k28 p12 p13 hu)
   let p15:=fun hu=>k146 p14 hu
   k40 p5 p11 p15
  have k451:c 1 ≠ 0 → c 50 = 1 → c 0 = 0 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 a2 hu
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k337 hu a1
   let p3:=nn (fun hu=>k30 p1 p2 hu)
   let p4:=fun hu=>k179 hu p3
   let p5:=nn (fun hu=>k22 p0 hu p4)
   let p6:=fun hu=>k154 hu p5
   let p7:=fun hu=>k191 hu a3
   let p8:=nn (fun hu=>k11 hu p6 p7)
   let p9:=fun hu=>k276 p8 hu
   let p10:=fun hu=>k378 hu
   let p11:=fun hu=>k206 p5 hu
   let p12:=nn (fun hu=>k39 p10 p11 hu)
   let p13:=fun hu=>k357 hu p12
   let p14:=nn (fun hu=>k14 p9 hu p13)
   let p15:=fun hu=>k98 p14 hu
   let p16:=fun hu=>k183 p8 hu
   let p17:=fun hu=>k381 hu
   let p18:=fun hu=>k312 hu a1
   let p19:=nn (fun hu=>k28 p17 p18 hu)
   let p20:=fun hu=>k146 p19 hu
   let p21:=fun hu=>k350 hu a1
   let p22:=fun hu=>k336 hu a3
   let p23:=fun hu=>k449 hu p15 p16 p20 p21 p22
   let p24:=fun hu=>k450 hu a0 a1 p22
   let p25:=nn (fun hu=>k73 p16 p24 hu)
   let p26:=fun hu=>k130 hu p25
   let p27:=nn (fun hu=>k3 a0 hu p26)
   let p28:=fun hu=>k204 p27 hu
   let p29:=nn (fun hu=>k37 p23 p28 hu)
   let p30:=fun hu=>k96 p29 hu
   let p31:=fun hu=>k141 a2 hu
   let p32:=fun hu=>k440 hu p30 p28 p31
   let p33:=fun hu=>k293 hu a3
   let p34:=nn (fun hu=>k61 hu p32 p33)
   let p35:=fun hu=>k177 hu p25
   let p36:=nn (fun hu=>k442 p14 p35 hu)
   let p37:=fun hu=>k214 p36 hu
   let p38:=nn (fun hu=>k78 hu p37 p30)
   k197 p34 p38
  have k452:c 50 = 1 → c 0 = 0 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k451 hu a0 a1 a2)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k245 p0 hu
   let p3:=fun hu=>k141 a1 hu
   let p4:=fun hu=>k138 p0 hu
   let p5:=fun hu=>k350 hu a0
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k137 hu p6
   let p8:=nn (fun hu=>k51 p3 hu p7)
   let p9:=fun hu=>k298 p8 hu
   let p10:=fun hu=>k293 hu a2
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k307 hu p8
   let p13:=nn (fun hu=>k37 p1 p12 hu)
   let p14:=fun hu=>k96 p13 hu
   let p15:=fun hu=>k191 hu a2
   k444 p1 p2 p11 p14 p12 a1 p15
  have k453:c 56 = 2 → c 29 = 1 → c 0 = 0 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a0
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k364 a2 hu
   let p3:=fun hu=>k452 hu a2 a3
   let p4:=nn (fun hu=>k70 p2 p3 hu)
   let p5:=fun hu=>k338 hu p4
   let p6:=nn (fun hu=>k30 p1 hu p5)
   let p7:=fun hu=>k178 hu p6
   let p8:=fun hu=>k191 hu a3
   let p9:=fun hu=>k389 hu p7 p8
   let p10:=fun hu=>k391 hu p0 p9
   let p11:=fun hu=>k360 hu a0
   let p12:=fun hu=>k336 hu a3
   let p13:=nn (fun hu=>k392 a1 hu p10 p11 p3 p12)
   k385 p13 p10 p7 p8
  have k454:c 53 = 1 → c 1 = 0 → c 4 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a1 hu
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k414 a2 hu a3
   let p3:=fun hu=>k333 hu a3
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k364 p4 hu
   let p6:=fun hu=>k452 hu p4 a3
   let p7:=nn (fun hu=>k70 p5 p6 hu)
   let p8:=fun hu=>k338 hu p7
   let p9:=nn (fun hu=>k30 p1 hu p8)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k191 hu a3
   let p12:=nn (fun hu=>k385 a0 hu p10 p11)
   let p13:=fun hu=>k389 hu p10 p11
   let p14:=nn (fun hu=>k391 p12 hu p13)
   let p15:=fun hu=>k215 p14 hu
   let p16:=fun hu=>k5 a1 hu
   let p17:=fun hu=>k245 a1 hu
   let p18:=nn (fun hu=>k443 p6 p16 hu p17 p5)
   let p19:=fun hu=>k136 hu p18
   let p20:=fun hu=>k407 hu p0 p15 p19
   let p21:=fun hu=>k293 hu a3
   let p22:=nn (fun hu=>k61 p20 hu p21)
   let p23:=fun hu=>k295 hu a0
   let p24:=fun hu=>k336 hu a3
   let p25:=nn (fun hu=>k21 hu p23 p24)
   let p26:=fun hu=>k123 p25 hu
   let p27:=fun hu=>k211 hu p14
   let p28:=nn (fun hu=>k10 a2 hu p27)
   let p29:=fun hu=>k353 p28 hu
   k406 p22 p26 p29 p15
  have k455:c 1 = 0 → c 4 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=fun hu=>k414 a1 hu a2
   let p2:=fun hu=>k333 hu a2
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k141 p3 hu
   let p5:=fun hu=>k452 hu p3 a2
   let p6:=fun hu=>k5 a0 hu
   let p7:=fun hu=>k245 a0 hu
   let p8:=fun hu=>k364 p3 hu
   let p9:=nn (fun hu=>k443 p5 p6 hu p7 p8)
   let p10:=fun hu=>k136 hu p9
   let p11:=nn (fun hu=>k51 p4 p10 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=nn (fun hu=>k37 p0 hu p12)
   let p14:=fun hu=>k95 p13 hu
   let p15:=fun hu=>k453 hu p13 p3 a2
   let p16:=nn (fun hu=>k78 hu p14 p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k293 hu a2
   let p19:=nn (fun hu=>k61 p17 hu p18)
   let p20:=fun hu=>k289 hu p13
   let p21:=fun hu=>k128 a0 hu
   let p22:=fun hu=>k454 hu a0 a1 a2
   let p23:=nn (fun hu=>k73 p21 p22 hu)
   let p24:=fun hu=>k177 hu p23
   let p25:=nn (fun hu=>k23 hu p20 p24)
   let p26:=fun hu=>k373 hu
   let p27:=nn (fun hu=>k70 p8 p5 hu)
   let p28:=fun hu=>k338 hu p27
   let p29:=nn (fun hu=>k30 p26 hu p28)
   let p30:=fun hu=>k178 hu p29
   let p31:=fun hu=>k191 hu a2
   let p32:=fun hu=>k389 hu p30 p31
   let p33:=nn (fun hu=>k391 p25 hu p32)
   let p34:=fun hu=>k211 hu p33
   let p35:=nn (fun hu=>k10 a1 hu p34)
   let p36:=fun hu=>k353 p35 hu
   let p37:=nn (fun hu=>k406 p19 hu p36 p15)
   let p38:=fun hu=>k123 hu p37
   let p39:=fun hu=>k336 hu a2
   let p40:=nn (fun hu=>k21 p38 hu p39)
   let p41:=nn (fun hu=>k409 p36 hu p19 p15)
   let p42:=fun hu=>k104 hu p41
   let p43:=nn (fun hu=>k35 p7 hu p42)
   k157 p40 p43
  have k456:c 27 ≠ 1 → c 56 ≠ 2 → c 4 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k414 a2 hu a3
   let p1:=fun hu=>k333 hu a3
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k364 p2 hu
   let p4:=fun hu=>k452 hu p2 a3
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k351 hu p5
   let p7:=fun hu=>k455 hu a2 a3
   let p8:=fun hu=>k387 hu a0 p6 p7
   let p9:=fun hu=>k393 hu p6 p4
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=nn (fun hu=>k386 p10 hu a0)
   let p12:=fun hu=>k346 hu p10
   let p13:=nn (fun hu=>k35 hu a0 p12)
   let p14:=fun hu=>k156 hu p13
   let p15:=fun hu=>k336 hu a3
   let p16:=nn (fun hu=>k21 p14 hu p15)
   let p17:=fun hu=>k124 p16 hu
   let p18:=fun hu=>k373 hu
   let p19:=fun hu=>k338 hu p5
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k178 hu p20
   let p22:=nn (fun hu=>k410 p8 a2 a1 p4 p21 hu a3)
   let p23:=fun hu=>k307 hu p22
   let p24:=nn (fun hu=>k447 a1 p23 hu p2 a3)
   let p25:=fun hu=>k16 p24 hu
   k388 p11 p17 p25
  have k457:c 56 ≠ 2 → c 4 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k456 hu a0 a1 a2)
   let p1:=fun hu=>k455 hu a1 a2
   let p2:=fun hu=>k336 hu a2
   let p3:=nn (fun hu=>k394 p0 p1 hu p2)
   let p4:=fun hu=>k373 hu
   let p5:=fun hu=>k414 a1 hu a2
   let p6:=fun hu=>k333 hu a2
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k364 p7 hu
   let p9:=fun hu=>k450 p3 p1 hu p2
   let p10:=nn (fun hu=>k70 p8 p9 hu)
   let p11:=fun hu=>k338 hu p10
   let p12:=nn (fun hu=>k30 p4 hu p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=fun hu=>k191 hu a2
   let p15:=nn (fun hu=>k385 p3 hu p13 p14)
   let p16:=fun hu=>k288 p15 hu
   let p17:=fun hu=>k246 hu p0
   let p18:=nn (fun hu=>k3 p1 p17 hu)
   let p19:=fun hu=>k205 p18 hu
   let p20:=nn (fun hu=>k37 p16 hu p19)
   let p21:=fun hu=>k307 p20 hu
   let p22:=fun hu=>k407 hu p16 a0 p21
   let p23:=fun hu=>k157 hu p0
   let p24:=nn (fun hu=>k21 hu p23 p2)
   let p25:=fun hu=>k123 p24 hu
   let p26:=fun hu=>k389 hu p13 p14
   let p27:=nn (fun hu=>k391 p15 hu p26)
   let p28:=fun hu=>k211 hu p27
   let p29:=nn (fun hu=>k10 a1 hu p28)
   let p30:=fun hu=>k353 p29 hu
   let p31:=fun hu=>k406 hu p25 p30 a0
   let p32:=fun hu=>k293 hu a2
   k61 p22 p31 p32
  have k458:c 4 ≠ 0 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k455 hu a0 a1
   let p1:=nn (fun hu=>k457 hu a0 a1)
   let p2:=fun hu=>k414 a0 hu a1
   let p3:=fun hu=>k333 hu a1
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k453 p1 hu p4 a1
   let p6:=fun hu=>k96 hu p1
   let p7:=nn (fun hu=>k37 hu p5 p6)
   let p8:=fun hu=>k288 hu p7
   let p9:=fun hu=>k373 hu
   let p10:=fun hu=>k364 p4 hu
   let p11:=fun hu=>k452 hu p4 a1
   let p12:=nn (fun hu=>k70 p10 p11 hu)
   let p13:=fun hu=>k338 hu p12
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k178 hu p14
   let p16:=fun hu=>k191 hu a1
   let p17:=fun hu=>k385 hu p8 p15 p16
   let p18:=fun hu=>k336 hu a1
   let p19:=fun hu=>k394 hu p0 p17 p18
   let p20:=nn (fun hu=>k448 p11 hu p8 p0 p10 a1)
   let p21:=fun hu=>k104 hu p20
   let p22:=nn (fun hu=>k35 hu p19 p21)
   let p23:=fun hu=>k156 hu p22
   let p24:=fun hu=>k360 hu p1
   let p25:=nn (fun hu=>k388 p20 hu p24)
   let p26:=fun hu=>k124 hu p25
   k21 p23 p26 p18
  have k459:c 56 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k395 a0 hu a1
   let p1:=fun hu=>k333 hu a1
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k452 hu p2 a1
   let p4:=nn (fun hu=>k458 hu a1)
   let p5:=fun hu=>k352 p4 hu
   let p6:=fun hu=>k360 hu a0
   let p7:=nn (fun hu=>k15 p5 hu p6)
   let p8:=fun hu=>k249 p7 hu
   let p9:=fun hu=>k388 hu p8 p6
   let p10:=fun hu=>k453 a0 hu p2 a1
   let p11:=fun hu=>k96 hu a0
   let p12:=nn (fun hu=>k37 hu p10 p11)
   let p13:=fun hu=>k288 hu p12
   let p14:=fun hu=>k203 hu p12
   let p15:=fun hu=>k364 p2 hu
   k448 p3 p9 p13 p14 p15 a1
  have k460:c 54 = 1 → c 46 ≠ 1 → c 11 ≠ 2 → c 35 ≠ 2 → c 44 ≠ 2 → c 3 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k62 hu p0 a4)
   let p2:=fun hu=>k91 p1 hu
   let p3:=nn (fun hu=>k66 p2 a1 hu)
   let p4:=fun hu=>k369 hu p3
   let p5:=nn (fun hu=>k8 a5 hu p4)
   let p6:=nn (fun hu=>k398 a0 hu p2 a3 a2)
   let p7:=nn (fun hu=>k435 p6 a6 hu)
   let p8:=fun hu=>k340 p7 hu
   let p9:=nn (fun hu=>k77 a6 hu p8)
   k240 p5 p9
  have k461:c 2 ≠ 2 → c 54 = 2 → c 32 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k433 a1 hu a2 a0)
   k435 p0 a3 a0
  have k462:c 11 ≠ 2 → c 35 ≠ 2 → c 54 ≠ 0 → c 44 ≠ 2 → c 58 = 0 → c 32 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k216 hu a4
   let p1:=nn (fun hu=>k20 p0 hu a0)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k114 hu a4
   let p4:=fun hu=>k460 hu p2 a0 a1 a3 p3 a6
   let p5:=nn (fun hu=>k75 a2 p4 hu)
   let p6:=nn (fun hu=>k461 hu p5 a5 a6)
   let p7:=fun hu=>k340 p6 hu
   let p8:=nn (fun hu=>k77 a6 hu p7)
   let p9:=fun hu=>k240 hu p8
   let p10:=nn (fun hu=>k8 p3 p9 hu)
   let p11:=fun hu=>k369 p10 hu
   let p12:=nn (fun hu=>k66 hu p2 p11)
   let p13:=fun hu=>k91 hu p12
   let p14:=fun hu=>k380 hu
   let p15:=fun hu=>k348 p10 hu
   let p16:=nn (fun hu=>k26 p14 hu p15)
   let p17:=fun hu=>k319 p16 hu
   k62 p13 p17 a3
  have k463:c 46 ≠ 0 → c 39 ≠ 0 → c 34 ≠ 1 → c 46 ≠ 2 → c 44 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k66 a0 hu a3)
   let p1:=fun hu=>k109 hu p0
   let p2:=nn (fun hu=>k54 a1 p1 hu)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k45 hu a2 p3)
   let p5:=fun hu=>k265 p4 hu
   let p6:=nn (fun hu=>k423 p2 a4 hu a0)
   let p7:=fun hu=>k86 p6 hu
   k58 p5 p7 a5
  have k464:c 44 = 1 → c 54 ≠ 0 → c 3 ≠ 0 → c 32 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k319 hu a0
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k348 hu p2
   let p4:=nn (fun hu=>k8 a2 hu p3)
   let p5:=fun hu=>k240 p4 hu
   let p6:=fun hu=>k283 a0 hu
   let p7:=nn (fun hu=>k75 a1 p6 hu)
   let p8:=nn (fun hu=>k461 hu p7 a3 a4)
   let p9:=fun hu=>k340 p8 hu
   k77 a4 p5 p9
  have k465:c 39 = 0 → c 35 ≠ 0 → c 51 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k259 a0 hu
   let p2:=nn (fun hu=>k71 p1 hu a2)
   let p3:=fun hu=>k222 hu p2
   let p4:=nn (fun hu=>k46 a1 p3 hu)
   let p5:=fun hu=>k315 p4 hu
   let p6:=nn (fun hu=>k56 hu p0 p5)
   let p7:=fun hu=>k342 p6 hu
   let p8:=fun hu=>k195 hu a0
   let p9:=fun hu=>k134 hu p4
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k266 p10 hu
   k58 p7 p11 a3
  have k466:c 46 ≠ 2 → c 46 ≠ 0 → c 44 ≠ 2 → c 11 ≠ 0 → c 42 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k66 a1 hu a0)
   let p1:=fun hu=>k193 hu p0
   let p2:=nn (fun hu=>k20 a3 p1 hu)
   let p3:=fun hu=>k202 hu p2
   let p4:=nn (fun hu=>k12 hu a5 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k161 p2 hu
   let p7:=fun hu=>k465 hu p5 p6 a4
   let p8:=fun hu=>k109 hu p0
   let p9:=nn (fun hu=>k54 p7 p8 hu)
   let p10:=nn (fun hu=>k423 p9 a2 hu a1)
   let p11:=fun hu=>k86 p10 hu
   let p12:=nn (fun hu=>k58 hu p11 a4)
   let p13:=fun hu=>k342 hu p12
   let p14:=fun hu=>k375 hu
   let p15:=nn (fun hu=>k463 a1 p7 hu a0 a2 a4)
   let p16:=fun hu=>k133 p15 hu
   let p17:=nn (fun hu=>k46 p5 p16 hu)
   let p18:=fun hu=>k315 p17 hu
   k56 p13 p14 p18
  have k467:c 44 ≠ 2 → c 52 ≠ 1 → c 58 = 0 → c 42 ≠ 2 → c 36 = 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k114 hu a2
   let p1:=fun hu=>k438 hu a0 a1
   let p2:=fun hu=>k89 hu a4
   let p3:=fun hu=>k464 hu p1 p0 p2 a5
   let p4:=nn (fun hu=>k62 hu p3 a0)
   let p5:=fun hu=>k91 p4 hu
   let p6:=fun hu=>k216 hu a2
   let p7:=fun hu=>k148 hu a4
   let p8:=nn (fun hu=>k466 hu p5 a0 p6 a3 p7)
   let p9:=fun hu=>k369 hu p8
   let p10:=nn (fun hu=>k8 p0 hu p9)
   let p11:=fun hu=>k240 p10 hu
   let p12:=nn (fun hu=>k77 a5 p11 hu)
   let p13:=fun hu=>k340 hu p12
   let p14:=fun hu=>k435 hu a5 p13
   let p15:=fun hu=>k253 hu a2
   let p16:=nn (fun hu=>k6 p15 hu p13)
   let p17:=fun hu=>k83 p16 hu
   let p18:=fun hu=>k269 hu p4
   let p19:=fun hu=>k194 hu p8
   let p20:=nn (fun hu=>k462 p19 hu p1 a0 a2 p2 a5)
   let p21:=fun hu=>k47 hu p20
   let p22:=fun hu=>k223 p20 hu
   let p23:=fun hu=>k465 hu p21 p22 a3
   let p24:=fun hu=>k110 hu p8
   let p25:=nn (fun hu=>k54 p23 hu p24)
   let p26:=fun hu=>k304 hu p25
   let p27:=nn (fun hu=>k34 p18 p26 hu)
   let p28:=fun hu=>k120 p27 hu
   k36 p14 p17 p28
  have k468:c 11 = 1 → c 35 ≠ 2 → c 34 ≠ 0 → c 39 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 a0 hu
   let p1:=fun hu=>k193 a0 hu
   let p2:=nn (fun hu=>k66 hu p1 a4)
   let p3:=fun hu=>k108 hu p2
   let p4:=nn (fun hu=>k54 p3 a3 hu)
   let p5:=fun hu=>k261 p4 hu
   let p6:=nn (fun hu=>k71 hu p0 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=fun hu=>k196 hu p4
   let p9:=nn (fun hu=>k45 a2 hu p8)
   let p10:=fun hu=>k133 p9 hu
   k46 p7 p10 a1
  have k469:c 25 = 2 → c 36 = 1 → c 47 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k89 hu a1
   let p1:=fun hu=>k326 a1 hu
   let p2:=fun hu=>k372 a0 hu
   let p3:=nn (fun hu=>k80 hu p1 p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k114 hu p3
   let p6:=fun hu=>k380 hu
   let p7:=fun hu=>k379 hu
   let p8:=fun hu=>k328 hu p3
   let p9:=nn (fun hu=>k68 p8 a2 hu)
   let p10:=fun hu=>k225 hu p9
   let p11:=nn (fun hu=>k29 p7 hu p10)
   let p12:=fun hu=>k226 p11 hu
   let p13:=fun hu=>k152 a0 hu
   let p14:=nn (fun hu=>k467 hu p12 p3 p13 a1 a3)
   let p15:=fun hu=>k320 hu p14
   let p16:=nn (fun hu=>k26 p6 hu p15)
   let p17:=fun hu=>k347 hu p16
   let p18:=nn (fun hu=>k8 p5 p17 hu)
   let p19:=fun hu=>k241 p18 hu
   let p20:=nn (fun hu=>k77 a3 hu p19)
   let p21:=fun hu=>k339 hu p20
   let p22:=nn (fun hu=>k6 p4 p21 hu)
   let p23:=fun hu=>k237 p22 hu
   let p24:=nn (fun hu=>k41 hu p0 p23)
   let p25:=fun hu=>k105 p24 hu
   let p26:=fun hu=>k284 p14 hu
   let p27:=nn (fun hu=>k75 p25 hu p26)
   let p28:=fun hu=>k301 hu p27
   let p29:=fun hu=>k84 p22 hu
   let p30:=nn (fun hu=>k36 hu p28 p29)
   let p31:=fun hu=>k118 hu p30
   let p32:=fun hu=>k271 hu p14
   let p33:=nn (fun hu=>k34 p31 hu p32)
   let p34:=fun hu=>k86 p33 hu
   let p35:=nn (fun hu=>k58 hu p34 p13)
   let p36:=fun hu=>k265 hu p35
   let p37:=fun hu=>k148 hu a1
   let p38:=fun hu=>k216 hu p3
   let p39:=fun hu=>k342 hu p35
   let p40:=fun hu=>k375 hu
   let p41:=nn (fun hu=>k56 p39 p40 hu)
   let p42:=fun hu=>k315 hu p41
   let p43:=fun hu=>k304 p33 hu
   let p44:=fun hu=>k93 p14 hu
   let p45:=fun hu=>k468 hu p42 p36 p43 p44
   let p46:=nn (fun hu=>k20 p38 p45 hu)
   let p47:=fun hu=>k202 hu p46
   let p48:=nn (fun hu=>k12 hu p37 p47)
   let p49:=fun hu=>k309 p48 hu
   let p50:=nn (fun hu=>k46 p49 hu p42)
   let p51:=fun hu=>k133 hu p50
   let p52:=fun hu=>k161 p46 hu
   let p53:=fun hu=>k465 hu p49 p52 p13
   let p54:=nn (fun hu=>k54 p53 p43 hu)
   let p55:=fun hu=>k196 hu p54
   k45 p36 p51 p55
  have k470:c 58 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k458 hu a1)
   let p1:=fun hu=>k413 hu a0 a1
   let p2:=nn (fun hu=>k439 hu p1 a0)
   k268 p0 p2
  have k471:c 35 = 1 → c 39 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 0 → c 11 ≠ 2 → c 57 ≠ 2 → c 36 = 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k88 hu a6
   let p1:=fun hu=>k285 a6 hu
   let p2:=nn (fun hu=>k424 a0 hu p1 a5)
   let p3:=fun hu=>k229 p2 hu
   let p4:=nn (fun hu=>k41 p0 p3 hu)
   let p5:=fun hu=>k237 hu p4
   let p6:=nn (fun hu=>k431 a6 a7 a5 p5 a4 hu)
   let p7:=fun hu=>k222 a0 hu
   let p8:=nn (fun hu=>k71 a3 p7 hu)
   let p9:=fun hu=>k261 hu p8
   let p10:=nn (fun hu=>k54 a1 hu p9)
   let p11:=fun hu=>k109 p10 hu
   let p12:=nn (fun hu=>k66 a2 p11 hu)
   k369 p6 p12
  have k472:c 39 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 0 → c 11 ≠ 2 → c 57 ≠ 2 → c 36 = 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k430 hu a4
   let p2:=fun hu=>k471 hu a0 a1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k46 p1 p2 hu)
   let p4:=fun hu=>k315 p3 hu
   let p5:=nn (fun hu=>k56 hu p0 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k285 a5 hu
   let p8:=fun hu=>k147 hu a5
   let p9:=fun hu=>k88 hu a5
   let p10:=nn (fun hu=>k429 p3 hu p6 p7 p8 p9 a4 a3)
   let p11:=fun hu=>k118 hu p10
   let p12:=fun hu=>k223 p3 hu
   let p13:=nn (fun hu=>k71 a2 hu p12)
   let p14:=fun hu=>k260 hu p13
   let p15:=nn (fun hu=>k54 a0 p14 hu)
   let p16:=fun hu=>k305 hu p15
   let p17:=nn (fun hu=>k34 p11 hu p16)
   let p18:=fun hu=>k86 p17 hu
   let p19:=fun hu=>k166 hu p10
   let p20:=fun hu=>k377 hu
   let p21:=nn (fun hu=>k27 p19 p20 hu)
   let p22:=fun hu=>k127 p21 hu
   k58 p6 p18 p22
  have k473:c 35 = 2 → c 39 = 0 → c 11 ≠ 2 → c 57 ≠ 2 → c 36 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k47 hu a0
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k465 a1 p1 p2 hu)
   let p4:=fun hu=>k127 hu p3
   let p5:=nn (fun hu=>k27 hu p0 p4)
   let p6:=fun hu=>k60 hu p3
   let p7:=fun hu=>k285 a4 hu
   let p8:=fun hu=>k147 hu a4
   let p9:=fun hu=>k88 hu a4
   let p10:=nn (fun hu=>k429 a0 hu p6 p7 p8 p9 a3 a2)
   k166 p5 p10
  have k474:c 11 ≠ 2 → c 57 ≠ 2 → c 36 = 0 → c 11 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k430 hu a1
   let p1:=nn (fun hu=>k20 hu a3 a0)
   let p2:=fun hu=>k192 p1 hu
   let p3:=fun hu=>k159 p1 hu
   let p4:=nn (fun hu=>k472 hu p2 p3 a0 a1 a2 a4)
   let p5:=fun hu=>k473 hu p4 a0 a1 a2
   let p6:=nn (fun hu=>k46 p0 hu p5)
   let p7:=fun hu=>k285 a2 hu
   let p8:=nn (fun hu=>k424 p6 hu p7 a1)
   let p9:=fun hu=>k19 hu p8
   let p10:=fun hu=>k173 p8 hu
   let p11:=fun hu=>k88 hu a2
   let p12:=fun hu=>k229 p8 hu
   let p13:=nn (fun hu=>k41 p11 p12 hu)
   let p14:=fun hu=>k237 hu p13
   let p15:=fun hu=>k435 hu a4 p14
   let p16:=fun hu=>k398 hu p15 p2 p5 a0
   let p17:=fun hu=>k195 hu p4
   let p18:=fun hu=>k133 hu p6
   let p19:=nn (fun hu=>k45 p17 p18 hu)
   let p20:=fun hu=>k267 p19 hu
   let p21:=nn (fun hu=>k420 p0 p9 a0 p10 p16 hu p2 p20 a2)
   let p22:=fun hu=>k55 p4 hu
   let p23:=nn (fun hu=>k396 p21 p22 hu p5)
   let p24:=fun hu=>k126 hu p23
   let p25:=fun hu=>k377 hu
   let p26:=fun hu=>k119 p21 hu
   let p27:=nn (fun hu=>k36 p15 p26 hu)
   let p28:=fun hu=>k167 hu p27
   k27 p24 p25 p28
  have k475:c 52 = 1 → c 54 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a1)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k380 hu
   let p4:=fun hu=>k187 hu a0
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k320 p5 hu
   k62 p2 a2 p6
  have k476:c 39 = 0 → c 10 ≠ 1 → c 46 ≠ 2 → c 51 ≠ 2 → c 57 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k430 hu a4
   let p2:=nn (fun hu=>k465 a0 p1 a3 hu)
   let p3:=fun hu=>k127 hu p2
   let p4:=nn (fun hu=>k27 hu p0 p3)
   let p5:=fun hu=>k166 p4 hu
   let p6:=fun hu=>k303 hu a0
   let p7:=fun hu=>k87 hu p2
   let p8:=nn (fun hu=>k34 p6 hu p7)
   let p9:=fun hu=>k119 p8 hu
   let p10:=nn (fun hu=>k36 p5 p9 hu)
   let p11:=fun hu=>k302 p10 hu
   let p12:=fun hu=>k108 a0 hu
   let p13:=nn (fun hu=>k66 p12 hu a2)
   let p14:=fun hu=>k92 hu p13
   let p15:=fun hu=>k475 hu p11 p14
   let p16:=fun hu=>k428 hu p15 a4
   let p17:=nn (fun hu=>k18 p16 a1 hu)
   let p18:=fun hu=>k174 p17 hu
   let p19:=nn (fun hu=>k72 hu p15 p18)
   let p20:=fun hu=>k262 p19 hu
   let p21:=fun hu=>k230 p17 hu
   let p22:=nn (fun hu=>k41 a5 hu p21)
   let p23:=fun hu=>k106 p22 hu
   k75 p20 p23 p11
  have k477:c 26 = 1 → c 28 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a1)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k377 hu
   let p4:=fun hu=>k86 a0 hu
   let p5:=nn (fun hu=>k58 a2 p4 hu)
   let p6:=fun hu=>k127 hu p5
   k27 p2 p3 p6
  have k478:c 46 ≠ 0 → c 26 ≠ 1 → c 44 ≠ 2 → c 39 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k66 a0 hu a4)
   let p1:=fun hu=>k109 hu p0
   let p2:=fun hu=>k423 hu a2 a1 a0
   k54 a3 p1 p2
  have k479:c 54 = 2 → c 39 ≠ 0 → c 42 ≠ 0 → c 46 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k302 hu a0
   let p2:=fun hu=>k477 hu p1 a2
   let p3:=fun hu=>k284 hu a0
   let p4:=nn (fun hu=>k478 hu p2 p3 a1 a3)
   let p5:=fun hu=>k91 hu p4
   let p6:=nn (fun hu=>k62 p5 hu p3)
   let p7:=fun hu=>k319 hu p6
   let p8:=fun hu=>k367 hu p4
   let p9:=nn (fun hu=>k8 p8 a4 hu)
   let p10:=fun hu=>k348 p9 hu
   k26 p0 p7 p10
  have k480:c 52 ≠ 1 → c 54 ≠ 2 → c 10 ≠ 1 → c 57 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k428 hu a0 a3
   let p1:=nn (fun hu=>k18 p0 a2 hu)
   let p2:=fun hu=>k174 p1 hu
   let p3:=nn (fun hu=>k72 hu a0 p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k230 p1 hu
   let p6:=nn (fun hu=>k41 a4 hu p5)
   let p7:=fun hu=>k106 p6 hu
   k75 p4 p7 a1
  have k481:c 57 ≠ 2 → c 36 = 0 → c 11 ≠ 1 → c 3 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k285 a1 hu
   let p2:=fun hu=>k430 hu a0
   let p3:=fun hu=>k147 hu a1
   let p4:=nn (fun hu=>k474 hu a0 a1 a2 a4)
   let p5:=fun hu=>k202 hu p4
   let p6:=nn (fun hu=>k12 p3 hu p5)
   let p7:=fun hu=>k310 p6 hu
   let p8:=nn (fun hu=>k46 p2 p7 hu)
   let p9:=fun hu=>k258 p8 hu
   let p10:=nn (fun hu=>k50 p1 hu p9)
   let p11:=fun hu=>k233 hu p10
   let p12:=fun hu=>k194 p4 hu
   let p13:=fun hu=>k161 p4 hu
   let p14:=fun hu=>k88 hu a1
   let p15:=fun hu=>k476 hu p11 p12 p13 a0 p14
   let p16:=fun hu=>k375 hu
   let p17:=fun hu=>k315 p8 hu
   let p18:=nn (fun hu=>k56 hu p16 p17)
   let p19:=fun hu=>k342 p18 hu
   let p20:=fun hu=>k479 hu p15 p19 p12 a3
   let p21:=nn (fun hu=>k480 hu p20 p11 a0 p14)
   let p22:=fun hu=>k187 hu p21
   let p23:=nn (fun hu=>k26 p0 p22 hu)
   let p24:=fun hu=>k348 hu p23
   let p25:=nn (fun hu=>k8 hu a3 p24)
   let p26:=nn (fun hu=>k475 p21 p20 hu)
   let p27:=fun hu=>k270 hu p26
   let p28:=fun hu=>k63 p26 hu
   let p29:=nn (fun hu=>k478 hu p27 p28 p15 p12)
   k367 p25 p29
  have k482:c 35 = 0 → c 46 ≠ 2 → c 39 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k132 hu a0
   let p1:=fun hu=>k314 a0 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k56 p1 p2 hu)
   let p4:=fun hu=>k343 p3 hu
   let p5:=nn (fun hu=>k58 a3 hu p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k45 p0 p6 hu)
   let p8:=fun hu=>k196 p7 hu
   let p9:=nn (fun hu=>k54 a2 hu p8)
   let p10:=fun hu=>k109 p9 hu
   let p11:=nn (fun hu=>k66 hu p10 a1)
   let p12:=fun hu=>k192 hu p11
   let p13:=fun hu=>k221 a0 hu
   let p14:=fun hu=>k260 p9 hu
   let p15:=nn (fun hu=>k71 p13 p14 hu)
   let p16:=fun hu=>k161 hu p15
   k20 p12 a4 p16
  have k483:c 46 ≠ 2 → c 39 ≠ 0 → c 42 ≠ 0 → c 35 ≠ 2 → c 6 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k482 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k46 p0 hu a3)
   let p2:=fun hu=>k310 hu p1
   let p3:=nn (fun hu=>k12 a4 p2 hu)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k20 hu a5 p4)
   let p6:=fun hu=>k192 p5 hu
   let p7:=nn (fun hu=>k66 p6 hu a0)
   let p8:=fun hu=>k109 hu p7
   let p9:=fun hu=>k159 p5 hu
   let p10:=fun hu=>k222 p1 hu
   let p11:=nn (fun hu=>k71 p9 p10 hu)
   let p12:=fun hu=>k261 hu p11
   k54 a1 p8 p12
  have k484:c 46 = 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 35 ≠ 2 → c 32 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k93 hu a0
   let p1:=fun hu=>k438 hu p0 a2
   let p2:=nn (fun hu=>k75 p1 hu a1)
   let p3:=fun hu=>k67 hu a0
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k398 p2 hu p3 a3 p4)
   let p6:=nn (fun hu=>k435 p5 a5 hu)
   let p7:=fun hu=>k106 hu p2
   let p8:=nn (fun hu=>k41 a4 p7 hu)
   k237 p6 p8
  have k485:c 26 = 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 32 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=fun hu=>k438 hu p0 a2
   let p2:=nn (fun hu=>k75 p1 hu a1)
   let p3:=fun hu=>k301 hu p2
   let p4:=fun hu=>k120 a0 hu
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k106 hu p2
   let p7:=nn (fun hu=>k41 a3 p6 hu)
   let p8:=fun hu=>k237 hu p7
   k435 p5 a4 p8
  have k486:c 44 ≠ 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 35 ≠ 2 → c 6 ≠ 0 → c 32 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k484 hu a1 a2 a3 a5 a6
   let p1:=fun hu=>k377 hu
   let p2:=fun hu=>k438 hu a0 a2
   let p3:=nn (fun hu=>k75 p2 hu a1)
   let p4:=fun hu=>k106 hu p3
   let p5:=nn (fun hu=>k41 a5 p4 hu)
   let p6:=fun hu=>k237 hu p5
   let p7:=fun hu=>k435 hu a6 p6
   let p8:=fun hu=>k301 hu p3
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k167 hu p9
   let p11:=nn (fun hu=>k27 hu p1 p10)
   let p12:=fun hu=>k126 p11 hu
   let p13:=fun hu=>k283 hu p3
   let p14:=nn (fun hu=>k62 hu p13 a0)
   let p15:=fun hu=>k91 p14 hu
   let p16:=nn (fun hu=>k66 p15 hu p0)
   let p17:=fun hu=>k193 hu p16
   let p18:=nn (fun hu=>k483 p0 hu p12 a3 a4 p17)
   let p19:=fun hu=>k269 hu p14
   let p20:=fun hu=>k485 hu a1 a2 a5 a6
   let p21:=nn (fun hu=>k34 p19 hu p20)
   let p22:=nn (fun hu=>k396 p21 hu p12 a3)
   k55 p18 p22
  have k487:c 42 ≠ 0 → c 44 ≠ 1 → c 26 ≠ 2 → c 46 ≠ 2 → c 35 ≠ 2 → c 6 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k483 a3 hu a0 a4 a5 a6)
   let p1:=fun hu=>k55 p0 hu
   let p2:=fun hu=>k108 p0 hu
   k397 p1 a0 a2 a1 p2 a4
  have k488:c 54 ≠ 2 → c 52 ≠ 1 → c 35 ≠ 2 → c 6 ≠ 0 → c 32 ≠ 0 → c 11 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k486 hu a0 a1 a2 a3 a4 a6)
   let p1:=fun hu=>k63 hu p0
   let p2:=fun hu=>k485 hu a0 a1 a4 a6
   let p3:=fun hu=>k484 hu a0 a1 a2 a4 a6
   let p4:=nn (fun hu=>k487 hu p1 p2 p3 a2 a3 a5)
   let p5:=fun hu=>k85 hu p4
   let p6:=nn (fun hu=>k34 p5 hu p2)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k126 hu p4
   let p9:=fun hu=>k377 hu
   let p10:=nn (fun hu=>k27 p8 p9 hu)
   let p11:=fun hu=>k167 p10 hu
   let p12:=nn (fun hu=>k36 hu p7 p11)
   let p13:=fun hu=>k300 p12 hu
   let p14:=nn (fun hu=>k75 p13 hu a0)
   let p15:=fun hu=>k106 hu p14
   let p16:=nn (fun hu=>k435 p12 a6 hu)
   let p17:=fun hu=>k237 p16 hu
   k41 a4 p15 p17
  have k489:c 58 = 1 → c 36 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k326 hu a0
   let p2:=nn (fun hu=>k49 hu p1 a1)
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k115 hu a0
   let p5:=nn (fun hu=>k481 hu p2 p3 p4 a2)
   let p6:=fun hu=>k239 hu p5
   let p7:=nn (fun hu=>k29 p0 hu p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=fun hu=>k275 hu p5
   let p10:=fun hu=>k147 hu p2
   let p11:=fun hu=>k88 hu p2
   let p12:=nn (fun hu=>k488 hu p8 p9 p10 p11 p3 a2)
   let p13:=fun hu=>k264 hu p12
   let p14:=nn (fun hu=>k72 hu p8 p13)
   let p15:=fun hu=>k172 hu p14
   let p16:=fun hu=>k107 hu p12
   let p17:=nn (fun hu=>k41 p11 hu p16)
   let p18:=fun hu=>k229 hu p17
   let p19:=fun hu=>k165 hu p5
   k18 p15 p18 p19
  have k490:c 33 ≠ 2 → c 50 ≠ 1 → c 15 ≠ 0 → c 1 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k448 a1 a0 a2 a3 hu a4)
   let p1:=fun hu=>k364 hu p0
   let p2:=fun hu=>k333 hu a4
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k415 hu p3 a4
   let p5:=fun hu=>k293 hu a4
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k459 hu a4
   let p9:=nn (fun hu=>k78 hu p7 p8)
   let p10:=fun hu=>k94 hu p9
   let p11:=fun hu=>k280 p3 hu
   let p12:=fun hu=>k191 hu a4
   let p13:=fun hu=>k385 hu a2 p11 p12
   let p14:=fun hu=>k336 hu a4
   let p15:=fun hu=>k394 hu a3 p13 p14
   let p16:=fun hu=>k386 hu a0 p15
   let p17:=nn (fun hu=>k390 a3 p15 p16 hu a1)
   let p18:=fun hu=>k204 p17 hu
   let p19:=nn (fun hu=>k37 p10 p18 hu)
   let p20:=fun hu=>k209 p19 hu
   let p21:=nn (fun hu=>k458 hu a4)
   let p22:=fun hu=>k268 p21 hu
   let p23:=fun hu=>k489 hu p20 p22
   let p24:=fun hu=>k470 hu a4
   let p25:=nn (fun hu=>k80 hu p23 p24)
   let p26:=fun hu=>k370 hu p25
   let p27:=nn (fun hu=>k409 hu a0 p6 p8)
   let p28:=fun hu=>k168 p27 hu
   let p29:=nn (fun hu=>k33 p26 p28 hu)
   let p30:=fun hu=>k325 hu p25
   let p31:=nn (fun hu=>k49 p30 hu p20)
   let p32:=fun hu=>k220 p3 hu
   k469 p29 p31 p32 p22
  have k491:c 29 ≠ 1 → c 33 = 2 → c 15 ≠ 0 → c 1 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k459 hu a4
   let p1:=nn (fun hu=>k458 hu a4)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k447 p0 a0 p2 hu a4
   let p4:=fun hu=>k333 hu a4
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k415 hu p5 a4
   let p7:=fun hu=>k293 hu a4
   let p8:=nn (fun hu=>k61 p6 hu p7)
   let p9:=nn (fun hu=>k440 p8 p0 a0 hu)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k280 p5 hu
   let p12:=fun hu=>k191 hu a4
   let p13:=fun hu=>k385 hu a2 p11 p12
   let p14:=fun hu=>k336 hu a4
   let p15:=fun hu=>k394 hu a3 p13 p14
   let p16:=fun hu=>k104 hu a1
   let p17:=nn (fun hu=>k35 hu p15 p16)
   let p18:=fun hu=>k344 p17 hu
   let p19:=fun hu=>k376 hu
   let p20:=fun hu=>k122 a1 hu
   let p21:=nn (fun hu=>k57 p19 hu p20)
   let p22:=fun hu=>k100 hu p21
   let p23:=nn (fun hu=>k40 p18 p22 hu)
   let p24:=fun hu=>k363 p23 hu
   let p25:=nn (fun hu=>k64 p10 hu p24)
   let p26:=fun hu=>k139 hu p25
   let p27:=fun hu=>k198 p8 hu
   let p28:=nn (fun hu=>k78 hu p27 p0)
   let p29:=fun hu=>k94 hu p28
   let p30:=nn (fun hu=>k37 p29 a0 hu)
   let p31:=fun hu=>k205 hu p30
   k3 a3 p26 p31
  have k492:c 32 ≠ 0 → c 10 ≠ 0 → c 54 = 2 → c 58 = 0 → c 32 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k41 a0 hu a4)
   let p1:=fun hu=>k229 hu p0
   let p2:=nn (fun hu=>k18 a1 p1 hu)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k430 hu p3
   let p5:=fun hu=>k380 hu
   let p6:=fun hu=>k114 hu a3
   let p7:=fun hu=>k253 hu a3
   let p8:=fun hu=>k236 hu p0
   let p9:=nn (fun hu=>k6 p7 p8 hu)
   let p10:=fun hu=>k340 p9 hu
   let p11:=nn (fun hu=>k77 a5 hu p10)
   let p12:=fun hu=>k240 hu p11
   let p13:=nn (fun hu=>k8 p6 p12 hu)
   let p14:=fun hu=>k348 p13 hu
   let p15:=nn (fun hu=>k26 p5 hu p14)
   let p16:=fun hu=>k319 p15 hu
   let p17:=fun hu=>k284 hu a2
   let p18:=nn (fun hu=>k62 hu p16 p17)
   let p19:=fun hu=>k91 p18 hu
   let p20:=fun hu=>k369 p13 hu
   let p21:=fun hu=>k216 hu a3
   let p22:=nn (fun hu=>k66 p19 hu p20)
   let p23:=fun hu=>k193 hu p22
   let p24:=nn (fun hu=>k20 p21 p23 hu)
   let p25:=fun hu=>k161 p24 hu
   let p26:=fun hu=>k476 hu p1 p20 p25 p3 a0
   let p27:=nn (fun hu=>k479 a2 p26 hu p20 p12)
   let p28:=fun hu=>k60 p27 hu
   let p29:=nn (fun hu=>k463 p19 p26 hu p20 p17 p28)
   let p30:=fun hu=>k133 p29 hu
   let p31:=fun hu=>k342 hu p27
   let p32:=fun hu=>k375 hu
   let p33:=nn (fun hu=>k56 p31 p32 hu)
   let p34:=fun hu=>k315 hu p33
   k46 p4 p30 p34
  have k493:c 35 = 1 → c 46 ≠ 2 → c 3 ≠ 1 → c 46 ≠ 0 → c 54 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k284 hu a4
   let p1:=fun hu=>k310 hu a0
   let p2:=nn (fun hu=>k466 a1 a3 p0 a5 hu p1)
   let p3:=fun hu=>k60 hu p2
   let p4:=fun hu=>k87 hu p2
   let p5:=nn (fun hu=>k66 a3 hu a1)
   let p6:=fun hu=>k92 hu p5
   let p7:=fun hu=>k48 a0 hu
   let p8:=nn (fun hu=>k397 hu p3 p4 p6 a3 p7)
   let p9:=nn (fun hu=>k423 p8 p0 hu a3)
   let p10:=fun hu=>k302 hu a4
   k477 p9 p10 p3
  have k494:c 35 = 0 → c 10 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k50 p0 hu a2)
   let p2:=fun hu=>k233 hu p1
   let p3:=nn (fun hu=>k430 a0 hu)
   let p4:=fun hu=>k165 hu p3
   k18 a1 p2 p4
  have k495:c 54 = 2 → c 52 ≠ 1 → c 42 ≠ 1 → c 58 = 0 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k114 hu a3
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k72 hu a1 p2)
   let p4:=fun hu=>k172 hu p3
   let p5:=fun hu=>k90 hu a4
   let p6:=nn (fun hu=>k492 hu p4 a0 a3 p5 a5)
   let p7:=fun hu=>k42 p6 hu
   let p8:=fun hu=>k464 hu p0 p1 p7 a5
   let p9:=fun hu=>k284 hu a0
   let p10:=nn (fun hu=>k62 hu p8 p9)
   let p11:=fun hu=>k269 hu p10
   let p12:=fun hu=>k302 hu a0
   let p13:=fun hu=>k375 hu
   let p14:=fun hu=>k287 a4 hu
   let p15:=fun hu=>k494 hu p4 p14
   let p16:=nn (fun hu=>k461 hu a0 p7 a5)
   let p17:=fun hu=>k340 p16 hu
   let p18:=nn (fun hu=>k77 a5 hu p17)
   let p19:=fun hu=>k240 hu p18
   let p20:=nn (fun hu=>k8 p1 p19 hu)
   let p21:=fun hu=>k369 p20 hu
   let p22:=fun hu=>k91 p10 hu
   let p23:=fun hu=>k216 hu a3
   let p24:=fun hu=>k493 hu p21 p19 p22 a0 p23
   let p25:=nn (fun hu=>k46 p15 p24 hu)
   let p26:=fun hu=>k315 p25 hu
   let p27:=nn (fun hu=>k56 hu p13 p26)
   let p28:=fun hu=>k342 p27 hu
   let p29:=fun hu=>k477 hu p12 p28
   let p30:=nn (fun hu=>k34 p11 p29 hu)
   let p31:=nn (fun hu=>k58 p28 a2 hu)
   k87 p30 p31
  have k496:c 54 = 1 → c 28 ≠ 0 → c 26 ≠ 2 → c 51 ≠ 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 58 = 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k216 hu a6
   let p1:=fun hu=>k253 hu a6
   let p2:=fun hu=>k301 hu a0
   let p3:=nn (fun hu=>k36 a1 p2 hu)
   let p4:=fun hu=>k84 hu p3
   let p5:=nn (fun hu=>k6 p1 hu p4)
   let p6:=fun hu=>k339 p5 hu
   let p7:=nn (fun hu=>k77 a7 p6 hu)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k402 hu a4 a5 p8
   let p10:=fun hu=>k114 hu a6
   let p11:=nn (fun hu=>k8 p10 hu p8)
   let p12:=fun hu=>k368 p11 hu
   let p13:=nn (fun hu=>k66 p9 p12 hu)
   let p14:=fun hu=>k194 hu p13
   let p15:=nn (fun hu=>k20 p0 hu p14)
   let p16:=fun hu=>k160 p15 hu
   let p17:=nn (fun hu=>k71 hu p16 a3)
   let p18:=fun hu=>k259 hu p17
   let p19:=fun hu=>k283 hu a0
   let p20:=fun hu=>k93 hu p13
   let p21:=nn (fun hu=>k62 hu p19 p20)
   let p22:=fun hu=>k269 hu p21
   let p23:=nn (fun hu=>k34 p22 hu a2)
   let p24:=fun hu=>k304 p23 hu
   let p25:=fun hu=>k110 hu p13
   k54 p18 p24 p25
  have k497:c 35 = 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 42 ≠ 1 → c 58 = 0 → c 32 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k377 hu
   let p2:=fun hu=>k375 hu
   let p3:=fun hu=>k315 a0 hu
   let p4:=nn (fun hu=>k56 hu p2 p3)
   let p5:=fun hu=>k342 p4 hu
   let p6:=nn (fun hu=>k58 p5 a3 hu)
   let p7:=fun hu=>k127 hu p6
   let p8:=nn (fun hu=>k27 hu p1 p7)
   let p9:=fun hu=>k166 p8 hu
   let p10:=fun hu=>k87 hu p6
   let p11:=fun hu=>k223 a0 hu
   let p12:=fun hu=>k496 hu p9 p10 p11 a1 a2 a4 a6
   let p13:=nn (fun hu=>k75 hu p12 a1)
   let p14:=fun hu=>k105 hu p13
   let p15:=nn (fun hu=>k480 a2 a1 hu p0 p14)
   let p16:=nn (fun hu=>k41 p14 hu a5)
   k229 p15 p16
  have k498:c 54 = 0 → c 10 ≠ 0 → c 52 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k262 hu a0
   let p4:=nn (fun hu=>k72 p3 a2 hu)
   let p5:=fun hu=>k174 hu p4
   k18 a1 p2 p5
  have k499:c 42 = 2 → c 35 ≠ 2 → c 54 ≠ 2 → c 52 ≠ 1 → c 58 = 0 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k253 hu a4
   let p1:=fun hu=>k377 hu
   let p2:=fun hu=>k127 hu a0
   let p3:=nn (fun hu=>k27 hu p1 p2)
   let p4:=fun hu=>k166 p3 hu
   let p5:=fun hu=>k375 hu
   let p6:=fun hu=>k343 hu a0
   let p7:=nn (fun hu=>k56 hu p5 p6)
   let p8:=fun hu=>k314 hu p7
   let p9:=nn (fun hu=>k46 p8 hu a1)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k287 a5 hu
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k232 hu p12
   let p14:=fun hu=>k90 hu a5
   let p15:=fun hu=>k498 hu p13 a3 p14
   let p16:=nn (fun hu=>k75 p15 hu a2)
   let p17:=fun hu=>k301 hu p16
   let p18:=nn (fun hu=>k36 p4 p17 hu)
   let p19:=fun hu=>k84 hu p18
   let p20:=nn (fun hu=>k6 p0 hu p19)
   let p21:=fun hu=>k339 p20 hu
   let p22:=fun hu=>k87 hu a0
   let p23:=nn (fun hu=>k496 p16 p4 p22 hu a2 a3 a4 a6)
   let p24:=fun hu=>k261 hu p23
   let p25:=fun hu=>k60 hu a0
   let p26:=fun hu=>k283 hu p16
   let p27:=nn (fun hu=>k397 p24 p25 p22 p26 hu a1)
   let p28:=nn (fun hu=>k402 p27 a2 a3 hu)
   let p29:=fun hu=>k241 p28 hu
   k77 a6 p21 p29
  have k500:c 39 ≠ 1 → c 35 ≠ 0 → c 46 ≠ 2 → c 34 ≠ 0 → c 42 ≠ 2 → c 35 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k468 hu a5 a3 a0 a2
   let p1:=nn (fun hu=>k20 a6 p0 hu)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k465 hu a1 p2 a4
   let p4:=nn (fun hu=>k46 a1 hu a5)
   let p5:=fun hu=>k133 hu p4
   let p6:=nn (fun hu=>k45 a3 p5 hu)
   let p7:=fun hu=>k196 p6 hu
   k54 p3 a0 p7
  have k501:c 39 = 1 → c 44 ≠ 1 → c 46 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a2)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k304 hu a0
   let p4:=nn (fun hu=>k34 a3 p3 hu)
   let p5:=fun hu=>k271 p4 hu
   k62 p2 a1 p5
  have k502:c 52 ≠ 1 → c 42 ≠ 1 → c 58 = 0 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k114 hu a2
   let p2:=fun hu=>k495 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k90 hu a3
   let p4:=fun hu=>k497 hu p2 a0 a1 a2 p3 a4
   let p5:=fun hu=>k499 hu p4 p2 a0 a2 a3 a4
   let p6:=nn (fun hu=>k58 hu a1 p5)
   let p7:=fun hu=>k126 hu p6
   let p8:=fun hu=>k377 hu
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k341 p9 hu
   let p11:=nn (fun hu=>k77 a4 hu p10)
   let p12:=fun hu=>k240 hu p11
   let p13:=nn (fun hu=>k8 p1 p12 hu)
   let p14:=fun hu=>k348 p13 hu
   let p15:=nn (fun hu=>k26 p0 hu p14)
   let p16:=fun hu=>k319 p15 hu
   let p17:=fun hu=>k369 p13 hu
   let p18:=fun hu=>k85 hu p6
   let p19:=fun hu=>k501 hu p16 p17 p18
   let p20:=fun hu=>k265 hu p6
   let p21:=fun hu=>k216 hu a2
   let p22:=nn (fun hu=>k500 p19 hu p17 p20 p5 p4 p21)
   let p23:=fun hu=>k287 a3 hu
   let p24:=nn (fun hu=>k494 p22 hu p23)
   let p25:=fun hu=>k309 hu p22
   let p26:=fun hu=>k468 hu p4 p20 p19 p17
   let p27:=nn (fun hu=>k488 p2 a0 p4 p25 hu p26 a4)
   k228 p24 p27
  have k503:c 58 = 0 → c 36 = 2 → c 25 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k114 hu a0
   let p2:=fun hu=>k380 hu
   let p3:=fun hu=>k370 hu a0
   let p4:=nn (fun hu=>k33 p3 hu a2)
   let p5:=fun hu=>k151 p4 hu
   let p6:=nn (fun hu=>k502 hu p5 a0 a1 a3)
   let p7:=fun hu=>k187 hu p6
   let p8:=nn (fun hu=>k26 p2 p7 hu)
   let p9:=fun hu=>k348 hu p8
   let p10:=nn (fun hu=>k8 p1 hu p9)
   let p11:=fun hu=>k240 p10 hu
   let p12:=nn (fun hu=>k77 a3 p11 hu)
   let p13:=fun hu=>k340 hu p12
   let p14:=nn (fun hu=>k6 p0 hu p13)
   let p15:=fun hu=>k236 p14 hu
   let p16:=fun hu=>k90 hu a1
   let p17:=nn (fun hu=>k41 hu p15 p16)
   let p18:=fun hu=>k263 p6 hu
   let p19:=fun hu=>k435 hu a3 p13
   let p20:=fun hu=>k433 hu p19 p15 p13
   let p21:=nn (fun hu=>k75 hu p18 p20)
   k105 p17 p21
  have k504:c 54 ≠ 2 → c 10 = 0 → c 52 = 1 → c 46 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k475 a2 a0 hu)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k63 p0 hu
   let p3:=fun hu=>k379 hu
   let p4:=fun hu=>k226 hu a2
   let p5:=nn (fun hu=>k29 p3 p4 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k430 hu p6
   let p8:=fun hu=>k19 a1 hu
   let p9:=fun hu=>k232 a1 hu
   let p10:=fun hu=>k424 hu p8 p9 p6
   let p11:=nn (fun hu=>k46 p7 p10 hu)
   let p12:=fun hu=>k92 p0 hu
   let p13:=nn (fun hu=>k66 a3 p12 hu)
   let p14:=fun hu=>k194 hu p13
   let p15:=nn (fun hu=>k426 p1 p2 p11 a4 hu p14)
   let p16:=nn (fun hu=>k20 hu a5 p14)
   k200 p15 p16
  have k505:c 11 ≠ 2 → c 26 ≠ 1 → c 35 = 2 → c 44 ≠ 2 → c 42 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k20 hu a5 a0)
   let p1:=fun hu=>k200 hu p0
   k426 a1 a3 a2 a4 p1 a0
  have k506:c 10 = 0 → c 52 = 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k504 hu a0 a1 a3 a4 a5)
   let p1:=fun hu=>k302 hu p0
   let p2:=fun hu=>k477 hu p1 a4
   let p3:=fun hu=>k19 a0 hu
   let p4:=fun hu=>k379 hu
   let p5:=fun hu=>k226 hu a1
   let p6:=nn (fun hu=>k29 p4 p5 hu)
   let p7:=fun hu=>k239 p6 hu
   let p8:=fun hu=>k430 hu p7
   let p9:=fun hu=>k232 a0 hu
   let p10:=fun hu=>k424 hu p3 p9 p7
   let p11:=nn (fun hu=>k46 p8 p10 hu)
   let p12:=nn (fun hu=>k505 hu p2 p11 a2 a4 a5)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k223 p11 hu
   let p15:=fun hu=>k228 a0 hu
   let p16:=fun hu=>k476 hu p3 p13 p14 p7 p15
   k478 a3 p2 a2 p16 p13
  have k507:c 46 ≠ 2 → c 51 ≠ 2 → c 52 = 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k66 a4 hu a0)
   let p1:=fun hu=>k92 hu p0
   let p2:=nn (fun hu=>k62 hu p1 a3)
   let p3:=fun hu=>k269 hu p2
   let p4:=nn (fun hu=>k475 a2 hu p1)
   let p5:=fun hu=>k302 hu p4
   let p6:=fun hu=>k477 hu p5 a5
   let p7:=nn (fun hu=>k34 p3 p6 hu)
   let p8:=nn (fun hu=>k479 p4 hu a5 a0 a6)
   let p9:=fun hu=>k193 hu p0
   let p10:=fun hu=>k506 hu a2 a3 a4 a5 p9 a6
   let p11:=fun hu=>k173 hu a2
   let p12:=nn (fun hu=>k18 p10 p11 hu)
   let p13:=fun hu=>k165 p12 hu
   let p14:=fun hu=>k430 hu p13
   let p15:=nn (fun hu=>k465 p8 p14 a1 hu)
   k87 p7 p15
  have k508:c 26 = 1 → c 52 = 1 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k477 a0 hu a2)
   let p1:=fun hu=>k270 a0 hu
   let p2:=nn (fun hu=>k475 a1 hu p1)
   k302 p0 p2
  have k509:c 35 = 2 → c 52 = 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k507 hu p0 a1 a2 a3 a4 a6)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k508 hu a1 a4
   k505 p2 p3 a0 a2 a4 a5
  have k510:c 52 = 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k506 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k173 hu a0
   let p2:=nn (fun hu=>k18 p0 p1 hu)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k430 hu p3
   let p5:=fun hu=>k509 hu a0 a1 a2 a3 a4 a5
   let p6:=nn (fun hu=>k46 p4 hu p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=nn (fun hu=>k12 hu p7 a6)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k20 p9 a4 hu)
   let p11:=fun hu=>k194 p10 hu
   let p12:=fun hu=>k161 p10 hu
   k507 p11 p12 a0 a1 a2 a3 a5
  have k511:c 35 = 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 1 → c 3 ≠ 1 → c 6 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k510 hu a1 a2 a3 a5 a6 a7
   let p1:=fun hu=>k438 hu a1 p0
   let p2:=fun hu=>k310 hu a0
   let p3:=nn (fun hu=>k12 hu p2 a7)
   let p4:=fun hu=>k200 p3 hu
   let p5:=nn (fun hu=>k20 p4 a5 hu)
   let p6:=fun hu=>k194 p5 hu
   let p7:=fun hu=>k493 a0 p6 a6 a2 hu p4
   let p8:=nn (fun hu=>k75 p1 hu p7)
   let p9:=fun hu=>k106 hu p8
   let p10:=nn (fun hu=>k41 hu p9 a8)
   let p11:=fun hu=>k235 hu p10
   let p12:=nn (fun hu=>k466 p6 a2 a1 p4 hu p2)
   let p13:=fun hu=>k87 hu p12
   let p14:=nn (fun hu=>k66 a2 hu p6)
   let p15:=fun hu=>k92 hu p14
   let p16:=fun hu=>k48 a0 hu
   let p17:=nn (fun hu=>k397 hu a3 p13 p15 a2 p16)
   let p18:=nn (fun hu=>k423 p17 a1 hu a2)
   let p19:=nn (fun hu=>k477 p18 hu a3)
   let p20:=fun hu=>k84 hu p19
   k6 p11 a4 p20
  have k512:c 28 = 2 → c 54 ≠ 0 → c 2 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k84 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k235 p1 hu
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k75 a1 hu p3)
   let p5:=fun hu=>k106 hu p4
   k41 p2 p5 a3
  have k513:c 46 ≠ 2 → c 26 ≠ 1 → c 51 ≠ 2 → c 35 ≠ 0 → c 44 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k66 a5 hu a0)
   let p1:=fun hu=>k92 hu p0
   let p2:=nn (fun hu=>k62 hu p1 a4)
   let p3:=fun hu=>k269 hu p2
   let p4:=nn (fun hu=>k34 p3 a1 hu)
   let p5:=nn (fun hu=>k478 a5 a1 a4 hu a0)
   let p6:=nn (fun hu=>k465 p5 a3 a2 hu)
   k87 p4 p6
  have k514:c 18 = 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 1 → c 3 ≠ 1 → c 37 ≠ 2 → c 6 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k510 hu p0 a1 a2 a4 a5 a7
   let p2:=fun hu=>k188 a0 hu
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k512 hu p4 a3 a8
   let p6:=fun hu=>k477 hu p5 a2
   let p7:=fun hu=>k172 hu p3
   let p8:=fun hu=>k494 hu p7 a6
   let p9:=fun hu=>k511 hu p0 a1 a2 a3 a4 a5 a7 a8
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=nn (fun hu=>k505 hu p6 p10 p0 a2 a4)
   let p12:=fun hu=>k223 p10 hu
   let p13:=nn (fun hu=>k513 hu p6 p12 p8 p0 a1)
   k194 p11 p13
  have k515:c 35 = 2 → c 26 ≠ 1 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k505 hu a1 a0 a2 a4 a5)
   let p1:=fun hu=>k223 a0 hu
   let p2:=fun hu=>k47 hu a0
   let p3:=nn (fun hu=>k513 hu a1 p1 p2 a2 a3)
   k194 p0 p3
  have k516:c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 1 → c 3 ≠ 1 → c 37 ≠ 2 → c 6 ≠ 2 → c 32 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k511 hu a0 a1 a2 a3 a4 a5 a7 a8
   let p1:=fun hu=>k510 hu a0 a1 a2 a4 a5 a7
   let p2:=fun hu=>k438 hu a0 p1
   let p3:=fun hu=>k512 hu p2 a3 a8
   let p4:=fun hu=>k477 hu p3 a2
   let p5:=fun hu=>k515 hu p4 a0 a1 a2 a4
   let p6:=nn (fun hu=>k46 hu p0 p5)
   let p7:=nn (fun hu=>k494 p6 hu a6)
   let p8:=fun hu=>k172 p7 hu
   let p9:=nn (fun hu=>k72 p8 p1 hu)
   let p10:=fun hu=>k380 hu
   let p11:=fun hu=>k514 hu a1 a2 a3 a4 a5 a6 a7 a8
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k319 p12 hu
   let p14:=nn (fun hu=>k62 hu p13 a0)
   let p15:=fun hu=>k269 hu p14
   let p16:=nn (fun hu=>k34 p15 p4 hu)
   let p17:=fun hu=>k228 p7 hu
   let p18:=nn (fun hu=>k485 p16 hu p1 p17 a9)
   k264 p9 p18
  have k517:c 10 = 0 → c 35 ≠ 0 → c 52 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k50 p0 hu a3)
   let p2:=fun hu=>k257 hu p1
   let p3:=nn (fun hu=>k428 a0 a2 hu)
   let p4:=fun hu=>k275 hu p3
   k46 a1 p2 p4
  have k518:c 26 = 0 → c 54 ≠ 2 → c 46 ≠ 2 → c 52 ≠ 1 → c 42 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 1 → c 37 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k303 a0 hu
   let p2:=fun hu=>k482 hu a2 p1 a4 a6
   let p3:=fun hu=>k517 hu p2 a3 a7
   let p4:=fun hu=>k498 hu p3 a3 a8
   let p5:=fun hu=>k512 hu p4 a5 a8
   let p6:=nn (fun hu=>k36 p0 hu p5)
   let p7:=nn (fun hu=>k75 p4 hu a1)
   k301 p6 p7
  have k519:c 46 ≠ 0 → c 42 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 1 → c 3 ≠ 1 → c 37 ≠ 2 → c 6 ≠ 2 → c 32 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k516 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k284 p0 hu
   let p2:=fun hu=>k93 p0 hu
   let p3:=fun hu=>k380 hu
   let p4:=fun hu=>k514 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k518 hu p1 p2 p6 a1 a2 a3 a5 a7
   let p8:=fun hu=>k271 hu p0
   let p9:=nn (fun hu=>k34 p7 hu p8)
   let p10:=nn (fun hu=>k477 p9 hu a1)
   let p11:=nn (fun hu=>k512 p10 hu a2 a7)
   let p12:=nn (fun hu=>k498 p11 hu p6 a7)
   let p13:=nn (fun hu=>k517 p12 hu p6 a5)
   let p14:=fun hu=>k375 hu
   let p15:=fun hu=>k86 p9 hu
   let p16:=nn (fun hu=>k58 a1 p15 hu)
   let p17:=fun hu=>k343 hu p16
   let p18:=nn (fun hu=>k56 hu p14 p17)
   k314 p13 p18
  have k520:c 42 ≠ 0 → c 2 ≠ 1 → c 55 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 1 → c 37 ≠ 2 → c 6 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k519 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k108 hu p0
   let p2:=fun hu=>k67 p0 hu
   let p3:=fun hu=>k479 hu p1 a0 p2 a4
   let p4:=fun hu=>k380 hu
   let p5:=fun hu=>k367 hu p0
   let p6:=nn (fun hu=>k8 p5 a4 hu)
   let p7:=fun hu=>k348 p6 hu
   let p8:=nn (fun hu=>k26 p4 hu p7)
   let p9:=fun hu=>k187 p8 hu
   let p10:=fun hu=>k518 hu p3 p2 p9 a0 a1 a3 a5 a7
   let p11:=fun hu=>k91 hu p0
   let p12:=fun hu=>k319 p8 hu
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k271 hu p13
   let p15:=nn (fun hu=>k34 p10 hu p14)
   let p16:=fun hu=>k482 hu p2 p1 a0 a3
   let p17:=fun hu=>k517 hu p16 p9 a5
   let p18:=fun hu=>k498 hu p17 p9 a7
   let p19:=fun hu=>k512 hu p18 a1 a7
   k477 p15 p19 a0
  have k521:c 36 = 2 → c 25 ≠ 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k458 hu a2)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k503 hu a0 a1 p1
   let p3:=fun hu=>k327 a0 hu
   let p4:=nn (fun hu=>k80 p2 hu p3)
   let p5:=fun hu=>k371 hu p4
   let p6:=nn (fun hu=>k33 hu p5 a1)
   let p7:=fun hu=>k254 hu p4
   let p8:=fun hu=>k217 hu p4
   let p9:=fun hu=>k115 hu p4
   let p10:=fun hu=>k287 a0 hu
   let p11:=fun hu=>k149 hu a0
   let p12:=fun hu=>k90 hu a0
   let p13:=nn (fun hu=>k520 hu p7 p1 p8 p9 p10 p11 p12)
   k150 p6 p13
  have k522:c 33 = 2 → c 15 ≠ 0 → c 1 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k491 hu a0 a1 a2 a3)
   let p1:=fun hu=>k208 p0 hu
   let p2:=nn (fun hu=>k458 hu a3)
   let p3:=fun hu=>k352 p2 hu
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k171 hu a0
   let p6:=nn (fun hu=>k24 p4 hu p5)
   let p7:=fun hu=>k112 hu p6
   let p8:=nn (fun hu=>k15 p3 p7 hu)
   let p9:=fun hu=>k169 p8 hu
   let p10:=fun hu=>k521 hu p9 a3
   let p11:=nn (fun hu=>k49 hu p1 p10)
   let p12:=fun hu=>k325 p11 hu
   let p13:=fun hu=>k268 p2 hu
   let p14:=fun hu=>k489 hu p10 p13
   let p15:=fun hu=>k470 hu a3
   k80 p12 p14 p15
  have k523:c 50 = 1 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k452 a0 hu a1
   let p1:=fun hu=>k365 hu a0
   let p2:=fun hu=>k333 hu a1
   k2 p0 p1 p2
  have k524:c 15 ≠ 0 → c 1 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k522 hu a0 a1 a2
   let p1:=fun hu=>k523 hu a2
   k490 p0 p1 a0 a1 a2
  have k525:c 36 ≠ 2 → c 36 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k49 hu a1 a0)
   let p1:=fun hu=>k325 p0 hu
   let p2:=fun hu=>k470 hu a2
   let p3:=nn (fun hu=>k80 p1 hu p2)
   let p4:=nn (fun hu=>k458 hu a2)
   let p5:=fun hu=>k268 p4 hu
   k489 p3 a0 p5
  have k526:c 2 ≠ 1 → c 11 ≠ 1 → c 42 ≠ 0 → c 2 ≠ 0 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 a4 hu
   let p1:=fun hu=>k149 hu a4
   let p2:=fun hu=>k90 hu a4
   let p3:=nn (fun hu=>k520 a2 a0 a5 a1 hu p0 p1 p2)
   let p4:=nn (fun hu=>k6 a3 a0 hu)
   let p5:=fun hu=>k340 p4 hu
   let p6:=nn (fun hu=>k77 a5 hu p5)
   k240 p3 p6
  have k527:c 11 ≠ 1 → c 42 ≠ 0 → c 58 = 0 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k253 hu a2
   let p1:=nn (fun hu=>k526 hu a0 a1 p0 a3 a4)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k90 hu a3
   let p4:=nn (fun hu=>k41 hu p2 p3)
   let p5:=fun hu=>k105 p4 hu
   let p6:=fun hu=>k7 p1 hu
   let p7:=fun hu=>k435 hu a4 p6
   let p8:=fun hu=>k83 p1 hu
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k120 hu p9
   let p11:=fun hu=>k216 hu a2
   let p12:=nn (fun hu=>k20 p11 a0 hu)
   let p13:=fun hu=>k161 p12 hu
   let p14:=fun hu=>k461 p6 hu p2 a4
   let p15:=fun hu=>k228 hu p4
   let p16:=fun hu=>k436 hu p15 p14 p2
   let p17:=fun hu=>k496 hu p7 p10 p13 p14 p16 a2 a4
   k75 p5 p17 p14
  have k528:c 2 = 1 → c 46 ≠ 1 → c 26 ≠ 1 → c 3 ≠ 0 → c 32 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k7 a0 hu
   let p1:=fun hu=>k435 hu a5 p0
   let p2:=fun hu=>k83 a0 hu
   let p3:=nn (fun hu=>k36 p1 p2 hu)
   let p4:=fun hu=>k120 hu p3
   let p5:=nn (fun hu=>k34 hu a2 p4)
   let p6:=fun hu=>k269 p5 hu
   let p7:=fun hu=>k236 a0 hu
   let p8:=nn (fun hu=>k41 hu p7 a4)
   let p9:=fun hu=>k105 p8 hu
   let p10:=fun hu=>k464 hu p9 a3 p7 a5
   let p11:=nn (fun hu=>k62 p6 p10 hu)
   let p12:=fun hu=>k461 p0 hu p7 a5
   let p13:=fun hu=>k228 hu p8
   let p14:=fun hu=>k436 hu p13 p12 p7
   let p15:=fun hu=>k339 a0 hu
   let p16:=nn (fun hu=>k77 a5 p15 hu)
   let p17:=fun hu=>k241 hu p16
   let p18:=fun hu=>k402 hu p12 p14 p17
   let p19:=nn (fun hu=>k66 p18 a1 hu)
   k93 p11 p19
  have k529:c 42 ≠ 0 → c 58 = 0 → c 42 ≠ 2 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k58 a0 hu a2)
   let p1:=fun hu=>k86 hu p0
   let p2:=nn (fun hu=>k527 hu a0 a1 a3 a4)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k114 hu a1
   let p5:=fun hu=>k253 hu a1
   let p6:=fun hu=>k90 hu a3
   let p7:=fun hu=>k528 hu p3 p1 p4 p6 a4
   let p8:=nn (fun hu=>k6 p5 p7 hu)
   let p9:=fun hu=>k340 p8 hu
   let p10:=nn (fun hu=>k77 a4 hu p9)
   let p11:=fun hu=>k240 hu p10
   let p12:=nn (fun hu=>k8 p4 p11 hu)
   let p13:=fun hu=>k369 p12 hu
   let p14:=nn (fun hu=>k66 hu p3 p13)
   let p15:=fun hu=>k91 hu p14
   let p16:=fun hu=>k380 hu
   let p17:=fun hu=>k348 p12 hu
   let p18:=nn (fun hu=>k26 p16 hu p17)
   let p19:=fun hu=>k319 p18 hu
   let p20:=nn (fun hu=>k62 p15 p19 hu)
   let p21:=fun hu=>k271 hu p20
   let p22:=nn (fun hu=>k34 hu p1 p21)
   let p23:=fun hu=>k118 p22 hu
   let p24:=fun hu=>k201 hu p2
   let p25:=fun hu=>k149 hu a3
   let p26:=nn (fun hu=>k12 hu p24 p25)
   let p27:=fun hu=>k309 p26 hu
   let p28:=fun hu=>k187 p18 hu
   let p29:=fun hu=>k287 a3 hu
   let p30:=fun hu=>k517 hu p27 p28 p29
   let p31:=fun hu=>k498 hu p30 p28 p6
   let p32:=fun hu=>k108 hu p14
   let p33:=fun hu=>k479 hu p32 a0 p13 p11
   let p34:=nn (fun hu=>k75 p31 hu p33)
   let p35:=fun hu=>k301 hu p34
   let p36:=fun hu=>k84 p8 hu
   k36 p23 p35 p36
  have k530:c 58 = 0 → c 42 ≠ 2 → c 36 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k529 hu a0 a1 a2 a3)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k377 hu
   let p4:=nn (fun hu=>k27 p2 p3 hu)
   let p5:=fun hu=>k341 p4 hu
   let p6:=nn (fun hu=>k77 a3 hu p5)
   let p7:=fun hu=>k240 hu p6
   let p8:=fun hu=>k380 hu
   let p9:=fun hu=>k59 p1 hu
   let p10:=nn (fun hu=>k502 hu p9 a0 a2 a3)
   let p11:=fun hu=>k187 hu p10
   let p12:=nn (fun hu=>k26 p8 p11 hu)
   let p13:=fun hu=>k348 hu p12
   k8 p0 p7 p13
  have k531:c 35 = 0 → c 52 ≠ 1 → c 35 ≠ 2 → c 11 ≠ 1 → c 37 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k494 a0 hu a4)
   let p1:=fun hu=>k172 p0 hu
   let p2:=nn (fun hu=>k72 p1 a1 hu)
   let p3:=fun hu=>k309 hu a0
   let p4:=fun hu=>k228 p0 hu
   let p5:=nn (fun hu=>k488 hu a1 a2 p3 p4 a3 a5)
   k264 p2 p5
  have k532:c 0 = 0 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=fun hu=>k459 hu a1
   let p3:=nn (fun hu=>k458 hu a1)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k447 p2 hu p4 a0 a1)
   let p6:=fun hu=>k208 p5 hu
   let p7:=nn (fun hu=>k525 hu p6 a1)
   let p8:=nn (fun hu=>k521 p7 hu a1)
   let p9:=fun hu=>k152 p8 hu
   let p10:=fun hu=>k268 p3 hu
   let p11:=fun hu=>k530 hu p9 p7 p10
   let p12:=fun hu=>k470 hu a1
   let p13:=nn (fun hu=>k80 p11 hu p12)
   let p14:=fun hu=>k329 hu p13
   let p15:=nn (fun hu=>k68 p1 p14 hu)
   let p16:=fun hu=>k225 hu p15
   let p17:=nn (fun hu=>k29 p0 hu p16)
   let p18:=fun hu=>k226 p17 hu
   let p19:=fun hu=>k254 hu p13
   let p20:=fun hu=>k217 hu p13
   let p21:=fun hu=>k115 hu p13
   let p22:=fun hu=>k287 p7 hu
   let p23:=fun hu=>k149 hu p7
   let p24:=fun hu=>k90 hu p7
   let p25:=nn (fun hu=>k520 hu p19 p10 p20 p21 p22 p23 p24)
   let p26:=fun hu=>k342 hu p25
   let p27:=fun hu=>k375 hu
   let p28:=nn (fun hu=>k56 p26 p27 hu)
   let p29:=fun hu=>k315 hu p28
   let p30:=fun hu=>k531 hu p18 p29 p20 p22 p10
   let p31:=nn (fun hu=>k46 p30 hu p29)
   let p32:=fun hu=>k310 hu p31
   let p33:=nn (fun hu=>k12 hu p32 p23)
   let p34:=fun hu=>k200 p33 hu
   let p35:=nn (fun hu=>k20 p34 p20 hu)
   let p36:=fun hu=>k161 p35 hu
   let p37:=fun hu=>k465 hu p30 p36 p9
   let p38:=fun hu=>k133 hu p31
   let p39:=fun hu=>k194 p35 hu
   let p40:=fun hu=>k265 hu p25
   let p41:=nn (fun hu=>k500 hu p30 p39 p40 p9 p29 p34)
   let p42:=fun hu=>k85 hu p25
   let p43:=nn (fun hu=>k501 p41 hu p39 p42)
   let p44:=fun hu=>k63 p43 hu
   let p45:=nn (fun hu=>k463 hu p37 p38 p39 p44 p9)
   let p46:=fun hu=>k367 hu p45
   let p47:=fun hu=>k380 hu
   let p48:=fun hu=>k319 hu p43
   let p49:=nn (fun hu=>k26 p47 p48 hu)
   let p50:=fun hu=>k348 hu p49
   k8 p46 p21 p50
  have k533:c 39 = 1 → c 46 ≠ 2 → c 26 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a1)
   let p2:=fun hu=>k367 hu p1
   let p3:=nn (fun hu=>k8 p2 a3 hu)
   let p4:=fun hu=>k380 hu
   let p5:=nn (fun hu=>k501 a0 hu a1 a2)
   let p6:=fun hu=>k319 hu p5
   let p7:=nn (fun hu=>k26 p4 p6 hu)
   k348 p3 p7
  have k534:c 35 = 0 → c 35 ≠ 2 → c 11 ≠ 1 → c 37 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k531 a0 hu a1 a2 a3 a4)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k186 hu a0
   let p4:=fun hu=>k374 hu
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k131 p5 hu
   k29 p0 p2 p6
  have k535:c 36 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k521 a0 hu a1)
   let p1:=fun hu=>k152 p0 hu
   let p2:=nn (fun hu=>k458 hu a1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k530 hu p1 a0 p3
   let p5:=fun hu=>k327 a0 hu
   let p6:=nn (fun hu=>k80 p4 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k217 hu p6
   let p9:=fun hu=>k115 hu p6
   let p10:=fun hu=>k287 a0 hu
   let p11:=fun hu=>k149 hu a0
   let p12:=fun hu=>k90 hu a0
   let p13:=nn (fun hu=>k520 hu p7 p3 p8 p9 p10 p11 p12)
   let p14:=fun hu=>k342 hu p13
   let p15:=fun hu=>k375 hu
   let p16:=nn (fun hu=>k56 p14 p15 hu)
   let p17:=fun hu=>k315 hu p16
   let p18:=fun hu=>k534 hu p17 p8 p10 p3
   let p19:=nn (fun hu=>k46 p18 hu p17)
   let p20:=fun hu=>k310 hu p19
   let p21:=nn (fun hu=>k12 hu p20 p11)
   let p22:=fun hu=>k200 p21 hu
   let p23:=nn (fun hu=>k20 p22 p8 hu)
   let p24:=fun hu=>k194 p23 hu
   let p25:=fun hu=>k265 hu p13
   let p26:=nn (fun hu=>k500 hu p18 p24 p25 p1 p17 p22)
   let p27:=fun hu=>k85 hu p13
   k533 p26 p24 p27 p9
  have k536:c 1 = 1 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k535 hu a1
   let p2:=nn (fun hu=>k458 hu a1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k489 hu p1 p3
   let p5:=fun hu=>k470 hu a1
   let p6:=nn (fun hu=>k80 hu p4 p5)
   let p7:=fun hu=>k370 hu p6
   let p8:=nn (fun hu=>k525 p1 hu a1)
   let p9:=fun hu=>k532 hu a1
   let p10:=fun hu=>k333 hu a1
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k220 p11 hu
   let p13:=fun hu=>k469 hu p8 p12 p3
   let p14:=nn (fun hu=>k33 p7 hu p13)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k4 hu a0
   let p17:=nn (fun hu=>k524 hu p16 a1)
   let p18:=fun hu=>k288 p17 hu
   let p19:=fun hu=>k459 hu a1
   let p20:=fun hu=>k142 p11 hu
   let p21:=fun hu=>k407 hu p18 p19 p20
   let p22:=fun hu=>k293 hu a1
   let p23:=nn (fun hu=>k61 p21 hu p22)
   let p24:=nn (fun hu=>k409 p15 hu p23 p19)
   let p25:=fun hu=>k104 hu p24
   let p26:=nn (fun hu=>k35 hu p0 p25)
   let p27:=fun hu=>k344 p26 hu
   let p28:=fun hu=>k376 hu
   let p29:=fun hu=>k122 p24 hu
   let p30:=nn (fun hu=>k57 p28 hu p29)
   let p31:=fun hu=>k100 hu p30
   let p32:=fun hu=>k204 a0 hu
   let p33:=nn (fun hu=>k440 p23 p19 p32 hu)
   let p34:=fun hu=>k135 p33 hu
   let p35:=fun hu=>k139 a0 hu
   let p36:=nn (fun hu=>k64 p34 p35 hu)
   let p37:=fun hu=>k363 hu p36
   k40 p27 p31 p37
  have k537:c 59 = 2 → False :=fun a0=>
   let p0:=fun hu=>k536 hu a0
   let p1:=fun hu=>k532 hu a0
   let p2:=fun hu=>k333 hu a0
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k415 hu p3 a0
   let p5:=fun hu=>k293 hu a0
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k459 hu a0
   let p9:=nn (fun hu=>k78 hu p7 p8)
   let p10:=fun hu=>k94 hu p9
   let p11:=fun hu=>k535 hu a0
   let p12:=nn (fun hu=>k525 p11 hu a0)
   let p13:=fun hu=>k208 hu p12
   let p14:=nn (fun hu=>k37 p10 p13 hu)
   let p15:=fun hu=>k205 hu p14
   let p16:=nn (fun hu=>k3 hu p0 p15)
   let p17:=fun hu=>k245 p16 hu
   let p18:=nn (fun hu=>k458 hu a0)
   let p19:=fun hu=>k268 p18 hu
   let p20:=fun hu=>k489 hu p11 p19
   let p21:=fun hu=>k470 hu a0
   let p22:=nn (fun hu=>k80 hu p20 p21)
   let p23:=fun hu=>k370 hu p22
   let p24:=fun hu=>k220 p3 hu
   let p25:=fun hu=>k469 hu p12 p24 p19
   let p26:=nn (fun hu=>k33 p23 hu p25)
   let p27:=fun hu=>k168 hu p26
   let p28:=nn (fun hu=>k406 p6 hu p27 p8)
   let p29:=fun hu=>k123 hu p28
   let p30:=fun hu=>k336 hu a0
   let p31:=nn (fun hu=>k21 p29 hu p30)
   let p32:=fun hu=>k157 p31 hu
   let p33:=nn (fun hu=>k409 p27 hu p6 p8)
   let p34:=fun hu=>k104 hu p33
   k35 p17 p32 p34
  have k538:c 59 = 1 → c 43 ≠ 0 → c 23 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a3)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k292 hu a0
   let p4:=nn (fun hu=>k61 a1 p3 hu)
   let p5:=fun hu=>k318 hu p4
   k31 p2 a2 p5
  have k539:c 9 = 1 → c 4 ≠ 0 → c 29 = 2 → c 13 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=fun hu=>k96 a2 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k249 a0 hu
   let p5:=fun hu=>k538 hu p3 p4 a3
   let p6:=fun hu=>k458 a1 hu
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k189 hu p7
   let p9:=fun hu=>k213 hu p2
   let p10:=fun hu=>k353 hu a0
   let p11:=nn (fun hu=>k10 a1 p10 hu)
   let p12:=fun hu=>k211 p11 hu
   let p13:=nn (fun hu=>k69 p9 hu p12)
   let p14:=fun hu=>k243 hu p13
   let p15:=fun hu=>k290 hu a2
   let p16:=nn (fun hu=>k23 hu p14 p15)
   let p17:=nn (fun hu=>k391 p16 p12 hu)
   let p18:=fun hu=>k277 hu p17
   let p19:=fun hu=>k334 hu p7
   let p20:=nn (fun hu=>k21 p19 hu a3)
   let p21:=fun hu=>k295 p20 hu
   let p22:=nn (fun hu=>k73 a4 p21 hu)
   let p23:=fun hu=>k185 hu p22
   k11 p8 p18 p23
  have k540:c 8 = 2 → c 5 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k11 hu a1 p0)
   let p2:=fun hu=>k153 p1 hu
   let p3:=fun hu=>k378 hu
   let p4:=fun hu=>k357 a0 hu
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k206 hu p5
   k22 p2 p6 a2
  have k541:c 5 ≠ 1 → c 14 ≠ 2 → c 8 ≠ 1 → c 15 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k540 hu a0 a1
   let p1:=nn (fun hu=>k14 hu a2 p0)
   let p2:=fun hu=>k97 p1 hu
   let p3:=nn (fun hu=>k23 p2 hu a3)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k276 hu p1
   let p6:=nn (fun hu=>k11 p5 a0 hu)
   let p7:=fun hu=>k185 p6 hu
   k73 a4 p4 p7
  have k542:c 59 = 0 → c 23 ≠ 0 → c 43 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a3)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k291 hu a0
   let p4:=nn (fun hu=>k61 p3 a2 hu)
   let p5:=fun hu=>k318 hu p4
   k31 a1 p2 p5
  have k543:c 49 = 2 → c 9 ≠ 2 → c 4 ≠ 0 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 a0 hu
   let p1:=nn (fun hu=>k78 hu a3 p0)
   let p2:=fun hu=>k358 hu p1
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k10 a2 hu p3)
   let p5:=fun hu=>k353 p4 hu
   k15 p2 p5 a1
  have k544:c 59 = 0 → c 49 ≠ 2 → c 15 ≠ 1 → c 13 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a3)
   let p2:=fun hu=>k295 p1 hu
   let p3:=nn (fun hu=>k73 a4 p2 hu)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k23 hu a2 p4)
   let p6:=fun hu=>k189 hu a0
   let p7:=fun hu=>k185 hu p3
   let p8:=nn (fun hu=>k11 p6 hu p7)
   let p9:=fun hu=>k277 p8 hu
   k391 p5 a1 p9
  have k545:c 9 ≠ 2 → c 43 ≠ 0 → c 15 ≠ 1 → c 56 ≠ 1 → c 4 ≠ 0 → c 13 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k543 hu a0 a4 a3
   let p1:=fun hu=>k544 hu p0 a2 a5 a6
   let p2:=fun hu=>k458 a4 hu
   let p3:=nn (fun hu=>k81 p1 hu p2)
   let p4:=nn (fun hu=>k538 p3 a1 hu a5)
   let p5:=fun hu=>k249 hu p4
   let p6:=nn (fun hu=>k15 hu p5 a0)
   let p7:=fun hu=>k292 hu p3
   let p8:=nn (fun hu=>k61 a1 p7 hu)
   let p9:=fun hu=>k199 p8 hu
   let p10:=nn (fun hu=>k78 hu a3 p9)
   k358 p6 p10
  have k546:c 29 = 1 → c 4 ≠ 0 → c 38 ≠ 2 → c 27 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a2)
   let p2:=fun hu=>k141 hu p1
   let p3:=fun hu=>k382 hu
   let p4:=fun hu=>k297 p1 hu
   let p5:=fun hu=>k289 hu a0
   let p6:=fun hu=>k95 a0 hu
   let p7:=fun hu=>k158 hu a3
   let p8:=nn (fun hu=>k545 hu p4 p5 p6 a1 p7 a4)
   let p9:=fun hu=>k113 p8 hu
   let p10:=nn (fun hu=>k24 p3 hu p9)
   let p11:=fun hu=>k170 p10 hu
   let p12:=fun hu=>k104 a3 hu
   let p13:=nn (fun hu=>k43 hu p11 p12)
   let p14:=fun hu=>k180 hu p13
   let p15:=fun hu=>k17 hu p8
   let p16:=fun hu=>k360 p8 hu
   let p17:=fun hu=>k409 p15 p12 hu p16
   let p18:=fun hu=>k542 hu p14 p17 p7
   let p19:=fun hu=>k458 a1 hu
   let p20:=nn (fun hu=>k81 p18 hu p19)
   let p21:=fun hu=>k332 hu p20
   let p22:=nn (fun hu=>k2 p2 p21 hu)
   let p23:=fun hu=>k190 hu p20
   let p24:=nn (fun hu=>k78 hu p6 p16)
   let p25:=fun hu=>k213 hu p24
   let p26:=fun hu=>k354 hu p8
   let p27:=nn (fun hu=>k10 a1 hu p26)
   let p28:=fun hu=>k210 p27 hu
   let p29:=nn (fun hu=>k69 p25 p28 hu)
   let p30:=fun hu=>k244 hu p29
   let p31:=fun hu=>k442 hu p30 p28
   let p32:=nn (fun hu=>k541 p23 hu p31 p30 a4)
   k281 p22 p32
  have k547:c 9 = 2 → c 29 = 2 → c 4 ≠ 0 → c 27 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k113 a0 hu
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k104 a3 hu
   let p5:=nn (fun hu=>k43 hu p3 p4)
   let p6:=fun hu=>k180 hu p5
   let p7:=fun hu=>k17 hu a0
   let p8:=fun hu=>k96 a1 hu
   let p9:=fun hu=>k409 p7 p4 hu p8
   let p10:=fun hu=>k158 hu a3
   let p11:=fun hu=>k542 hu p6 p9 p10
   let p12:=fun hu=>k458 a2 hu
   let p13:=nn (fun hu=>k81 p11 hu p12)
   let p14:=fun hu=>k332 hu p13
   let p15:=fun hu=>k190 hu p13
   let p16:=fun hu=>k290 hu a1
   let p17:=fun hu=>k354 hu a0
   let p18:=nn (fun hu=>k10 a2 hu p17)
   let p19:=fun hu=>k210 p18 hu
   let p20:=fun hu=>k442 hu p16 p19
   let p21:=nn (fun hu=>k541 p15 hu p20 p16 a4)
   let p22:=fun hu=>k281 hu p21
   let p23:=nn (fun hu=>k2 hu p14 p22)
   let p24:=fun hu=>k141 p23 hu
   let p25:=fun hu=>k308 a1 hu
   let p26:=nn (fun hu=>k51 p24 hu p25)
   let p27:=fun hu=>k373 hu
   let p28:=fun hu=>k179 p21 hu
   let p29:=nn (fun hu=>k30 p27 hu p28)
   let p30:=fun hu=>k337 p29 hu
   let p31:=fun hu=>k346 a3 hu
   let p32:=fun hu=>k364 p23 hu
   let p33:=nn (fun hu=>k441 p30 p31 hu p32)
   k136 p26 p33
  have k548:c 29 = 2 → c 4 ≠ 0 → c 27 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 hu a2
   let p1:=fun hu=>k539 hu a1 a0 p0 a3
   let p2:=fun hu=>k547 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k15 hu p1 p2)
   let p4:=fun hu=>k248 p3 hu
   let p5:=fun hu=>k96 a0 hu
   let p6:=fun hu=>k406 hu p4 p1 p5
   let p7:=fun hu=>k542 hu p4 p6 p0
   let p8:=fun hu=>k458 a1 hu
   let p9:=nn (fun hu=>k81 p7 hu p8)
   let p10:=fun hu=>k332 hu p9
   let p11:=fun hu=>k190 hu p9
   let p12:=fun hu=>k290 hu a0
   let p13:=fun hu=>k358 p3 hu
   let p14:=nn (fun hu=>k78 p13 hu p5)
   let p15:=fun hu=>k214 hu p14
   let p16:=fun hu=>k442 hu p12 p15
   let p17:=nn (fun hu=>k541 p11 hu p16 p12 a3)
   let p18:=fun hu=>k281 hu p17
   let p19:=nn (fun hu=>k2 hu p10 p18)
   let p20:=fun hu=>k141 p19 hu
   let p21:=fun hu=>k308 a0 hu
   let p22:=nn (fun hu=>k51 p20 hu p21)
   let p23:=fun hu=>k373 hu
   let p24:=fun hu=>k179 p17 hu
   let p25:=nn (fun hu=>k30 p23 hu p24)
   let p26:=fun hu=>k337 p25 hu
   let p27:=fun hu=>k346 a2 hu
   let p28:=fun hu=>k364 p19 hu
   let p29:=nn (fun hu=>k441 p26 p27 hu p28)
   k136 p22 p29
  have k549:c 9 ≠ 2 → c 50 ≠ 1 → c 0 ≠ 2 → c 29 = 1 → c 4 ≠ 0 → c 13 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k95 a3 hu
   let p1:=fun hu=>k543 hu a0 a4 p0
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k289 hu a3
   let p4:=fun hu=>k544 hu p1 p3 a5 a6
   let p5:=fun hu=>k458 a4 hu
   let p6:=nn (fun hu=>k81 p4 hu p5)
   let p7:=fun hu=>k332 hu p6
   let p8:=nn (fun hu=>k2 hu p7 a2)
   let p9:=fun hu=>k364 p8 hu
   let p10:=nn (fun hu=>k70 p9 a1 hu)
   let p11:=fun hu=>k338 hu p10
   let p12:=nn (fun hu=>k30 p2 hu p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=fun hu=>k279 p8 hu
   let p15:=nn (fun hu=>k22 p14 p13 hu)
   let p16:=fun hu=>k155 hu p15
   let p17:=fun hu=>k389 hu p13 p16
   let p18:=fun hu=>k391 hu p1 p17
   let p19:=nn (fun hu=>k392 a3 hu p18 a0 a1 a5)
   k385 p19 p18 p13 p16
  have k550:c 4 ≠ 0 → c 27 = 2 → c 1 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 a2 hu
   let p1:=fun hu=>k138 a2 hu
   let p2:=fun hu=>k128 a2 hu
   let p3:=fun hu=>k548 hu a0 a1 p2
   let p4:=nn (fun hu=>k37 p0 hu p3)
   let p5:=nn (fun hu=>k546 p4 a0 hu a1 p2)
   let p6:=fun hu=>k137 p5 hu
   let p7:=nn (fun hu=>k64 p1 hu p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=fun hu=>k143 hu p5
   let p10:=fun hu=>k158 hu a1
   let p11:=nn (fun hu=>k549 hu p8 p9 p4 a0 p10 p2)
   let p12:=fun hu=>k360 p11 hu
   let p13:=fun hu=>k307 p4 hu
   let p14:=fun hu=>k407 hu p0 p12 p13
   let p15:=fun hu=>k17 hu p11
   let p16:=fun hu=>k104 a1 hu
   let p17:=fun hu=>k409 p15 p16 hu p12
   let p18:=fun hu=>k299 p5 hu
   k61 p14 p17 p18
  have k551:c 58 = 2 → c 55 = 1 → c 55 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 a1 hu a0
   k439 a2 p0 a0
  have k552:c 58 = 0 → c 25 ≠ 2 → c 36 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k503 a0 hu a1 a3
   k49 p0 a2 p1
  have k553:c 58 = 2 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k439 a1 hu a0)
   let p1:=fun hu=>k403 hu p0 a0
   let p2:=fun hu=>k377 hu
   let p3:=fun hu=>k551 a0 hu a1
   let p4:=nn (fun hu=>k77 a1 p3 hu)
   let p5:=fun hu=>k341 hu p4
   k27 p1 p2 p5
  have k554:c 25 ≠ 2 → c 36 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k552 hu a0 a1 a2
   let p1:=fun hu=>k553 hu a2
   let p2:=nn (fun hu=>k80 p0 hu p1)
   let p3:=fun hu=>k371 hu p2
   let p4:=nn (fun hu=>k33 hu p3 a0)
   let p5:=fun hu=>k150 p4 hu
   let p6:=fun hu=>k254 hu p2
   let p7:=fun hu=>k217 hu p2
   let p8:=fun hu=>k115 hu p2
   let p9:=nn (fun hu=>k489 p2 hu a2)
   let p10:=fun hu=>k287 p9 hu
   let p11:=fun hu=>k149 hu p9
   let p12:=fun hu=>k90 hu p9
   k520 p5 p6 a2 p7 p8 p10 p11 p12
  have k555:c 58 = 1 → c 42 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k217 hu a0
   let p2:=fun hu=>k115 hu a0
   let p3:=nn (fun hu=>k489 a0 hu a2)
   let p4:=fun hu=>k287 p3 hu
   let p5:=fun hu=>k149 hu p3
   let p6:=fun hu=>k90 hu p3
   let p7:=nn (fun hu=>k520 hu p0 a2 p1 p2 p4 p5 p6)
   let p8:=fun hu=>k342 hu p7
   let p9:=fun hu=>k375 hu
   let p10:=nn (fun hu=>k56 p8 p9 hu)
   let p11:=fun hu=>k315 hu p10
   let p12:=fun hu=>k534 hu p11 p1 p4 a2
   let p13:=nn (fun hu=>k46 p12 hu p11)
   let p14:=fun hu=>k310 hu p13
   let p15:=nn (fun hu=>k12 hu p14 p5)
   let p16:=fun hu=>k200 p15 hu
   let p17:=nn (fun hu=>k20 p16 p1 hu)
   let p18:=fun hu=>k194 p17 hu
   let p19:=fun hu=>k265 hu p7
   let p20:=nn (fun hu=>k500 hu p12 p18 p19 a1 p11 p16)
   let p21:=fun hu=>k85 hu p7
   k533 p20 p18 p21 p2
  have k556:c 36 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k554 hu a0 a1)
   let p1:=fun hu=>k152 p0 hu
   let p2:=fun hu=>k555 hu p1 a1
   let p3:=fun hu=>k553 hu a1
   let p4:=nn (fun hu=>k80 hu p2 p3)
   let p5:=fun hu=>k325 hu p4
   let p6:=fun hu=>k530 p4 p1 hu a1
   k49 p5 a0 p6
  have k557:c 2 = 2 → c 26 ≠ 1 → c 42 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k555 hu a2 a3
   let p2:=fun hu=>k255 a0 hu
   let p3:=nn (fun hu=>k80 hu p1 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k340 a0 hu
   let p6:=nn (fun hu=>k77 a3 hu p5)
   let p7:=fun hu=>k240 hu p6
   let p8:=nn (fun hu=>k8 p4 p7 hu)
   let p9:=fun hu=>k348 p8 hu
   let p10:=nn (fun hu=>k26 p0 hu p9)
   let p11:=fun hu=>k187 p10 hu
   let p12:=nn (fun hu=>k556 hu a3)
   let p13:=nn (fun hu=>k467 hu p11 p3 a2 p12 a3)
   let p14:=fun hu=>k271 hu p13
   let p15:=nn (fun hu=>k34 hu a1 p14)
   let p16:=fun hu=>k118 p15 hu
   let p17:=fun hu=>k89 hu p12
   let p18:=fun hu=>k237 a0 hu
   let p19:=nn (fun hu=>k41 hu p17 p18)
   let p20:=fun hu=>k105 p19 hu
   let p21:=fun hu=>k284 p13 hu
   let p22:=nn (fun hu=>k75 p20 hu p21)
   let p23:=fun hu=>k301 hu p22
   let p24:=fun hu=>k84 a0 hu
   k36 p16 p23 p24
  have k558:c 2 ≠ 2 → c 25 = 2 → c 55 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k556 hu a2)
   let p2:=nn (fun hu=>k469 a1 p1 hu a2)
   let p3:=fun hu=>k224 hu p2
   let p4:=nn (fun hu=>k29 p0 p3 hu)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k430 hu p5
   let p7:=fun hu=>k380 hu
   let p8:=fun hu=>k152 a1 hu
   let p9:=fun hu=>k555 hu p8 a2
   let p10:=fun hu=>k372 a1 hu
   let p11:=nn (fun hu=>k80 hu p9 p10)
   let p12:=fun hu=>k114 hu p11
   let p13:=fun hu=>k253 hu p11
   let p14:=nn (fun hu=>k6 p13 hu a0)
   let p15:=fun hu=>k339 p14 hu
   let p16:=nn (fun hu=>k77 a2 p15 hu)
   let p17:=fun hu=>k241 hu p16
   let p18:=nn (fun hu=>k8 p12 hu p17)
   let p19:=fun hu=>k347 p18 hu
   let p20:=nn (fun hu=>k26 p7 p19 hu)
   let p21:=fun hu=>k320 p20 hu
   let p22:=nn (fun hu=>k467 p21 hu p11 p8 p1 a2)
   let p23:=fun hu=>k173 hu p22
   let p24:=fun hu=>k435 hu a2 a0
   let p25:=fun hu=>k89 hu p1
   let p26:=fun hu=>k433 hu p24 p25 a0
   let p27:=nn (fun hu=>k436 p22 hu p26 p25)
   let p28:=fun hu=>k232 p27 hu
   let p29:=fun hu=>k424 hu p23 p28 p5
   let p30:=nn (fun hu=>k46 p6 p29 hu)
   let p31:=fun hu=>k286 p1 hu
   let p32:=nn (fun hu=>k50 p28 p31 hu)
   k258 p30 p32
  have k559:c 25 = 2 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k558 hu a0 a1)
   let p1:=fun hu=>k152 a0 hu
   let p2:=nn (fun hu=>k557 p0 hu p1 a1)
   let p3:=fun hu=>k304 p2 hu
   let p4:=fun hu=>k379 hu
   let p5:=nn (fun hu=>k556 hu a1)
   let p6:=nn (fun hu=>k469 a0 p5 hu a1)
   let p7:=fun hu=>k224 hu p6
   let p8:=nn (fun hu=>k29 p4 p7 hu)
   let p9:=fun hu=>k239 p8 hu
   let p10:=fun hu=>k430 hu p9
   let p11:=fun hu=>k555 hu p1 a1
   let p12:=fun hu=>k372 a0 hu
   let p13:=nn (fun hu=>k80 hu p11 p12)
   let p14:=fun hu=>k114 hu p13
   let p15:=fun hu=>k340 p0 hu
   let p16:=nn (fun hu=>k77 a1 hu p15)
   let p17:=fun hu=>k240 hu p16
   let p18:=nn (fun hu=>k8 p14 p17 hu)
   let p19:=fun hu=>k369 p18 hu
   let p20:=fun hu=>k84 p0 hu
   let p21:=nn (fun hu=>k477 p2 p20 hu)
   let p22:=fun hu=>k265 hu p21
   let p23:=fun hu=>k216 hu p13
   let p24:=nn (fun hu=>k500 p3 p10 p19 p22 p1 hu p23)
   let p25:=fun hu=>k342 hu p21
   let p26:=fun hu=>k375 hu
   let p27:=nn (fun hu=>k56 p25 p26 hu)
   k315 p24 p27
  have k560:c 42 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k555 hu a0 a1
   let p1:=fun hu=>k553 hu a1
   let p2:=nn (fun hu=>k80 hu p0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=fun hu=>k370 hu p2
   let p5:=fun hu=>k559 hu a1
   let p6:=nn (fun hu=>k33 p4 hu p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=nn (fun hu=>k58 hu p7 a0)
   let p9:=fun hu=>k126 hu p8
   let p10:=fun hu=>k377 hu
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k341 p11 hu
   let p13:=nn (fun hu=>k77 a1 hu p12)
   let p14:=fun hu=>k240 hu p13
   let p15:=nn (fun hu=>k8 p3 p14 hu)
   let p16:=fun hu=>k369 p15 hu
   let p17:=fun hu=>k85 hu p8
   let p18:=fun hu=>k533 hu p16 p17 p14
   let p19:=fun hu=>k265 hu p8
   let p20:=fun hu=>k342 hu p8
   let p21:=fun hu=>k375 hu
   let p22:=nn (fun hu=>k56 p20 p21 hu)
   let p23:=fun hu=>k315 hu p22
   let p24:=fun hu=>k216 hu p2
   let p25:=nn (fun hu=>k500 p18 hu p16 p19 a0 p23 p24)
   let p26:=fun hu=>k309 hu p25
   let p27:=nn (fun hu=>k556 hu a1)
   let p28:=fun hu=>k148 hu p27
   let p29:=fun hu=>k468 hu p23 p19 p18 p16
   let p30:=nn (fun hu=>k20 p24 p29 hu)
   let p31:=fun hu=>k202 hu p30
   k12 p26 p28 p31
  have k561:c 3 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k556 hu a1)
   let p1:=fun hu=>k89 hu p0
   let p2:=fun hu=>k326 p0 hu
   let p3:=fun hu=>k553 hu a1
   let p4:=nn (fun hu=>k80 hu p2 p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=fun hu=>k114 hu p4
   let p7:=nn (fun hu=>k8 p6 a0 hu)
   let p8:=fun hu=>k241 p7 hu
   let p9:=nn (fun hu=>k77 a1 hu p8)
   let p10:=fun hu=>k339 hu p9
   let p11:=nn (fun hu=>k6 p5 p10 hu)
   let p12:=fun hu=>k237 p11 hu
   let p13:=nn (fun hu=>k41 hu p1 p12)
   let p14:=fun hu=>k105 p13 hu
   let p15:=fun hu=>k377 hu
   let p16:=nn (fun hu=>k560 hu a1)
   let p17:=fun hu=>k127 hu p16
   let p18:=nn (fun hu=>k27 hu p15 p17)
   let p19:=fun hu=>k166 p18 hu
   let p20:=fun hu=>k84 p11 hu
   let p21:=nn (fun hu=>k36 p19 hu p20)
   let p22:=fun hu=>k301 p21 hu
   let p23:=fun hu=>k60 hu p16
   let p24:=fun hu=>k477 hu p20 p23
   let p25:=fun hu=>k87 hu p16
   let p26:=nn (fun hu=>k34 hu p24 p25)
   let p27:=fun hu=>k303 p26 hu
   let p28:=fun hu=>k369 p7 hu
   let p29:=fun hu=>k479 hu p27 p23 p28 a0
   k75 p14 p22 p29
  have k562:c 52 = 1 → c 55 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k226 hu a0
   let p2:=nn (fun hu=>k29 p0 p1 hu)
   let p3:=fun hu=>k239 p2 hu
   let p4:=fun hu=>k430 hu p3
   let p5:=fun hu=>k173 hu a0
   let p6:=nn (fun hu=>k560 hu a1)
   let p7:=fun hu=>k60 hu p6
   let p8:=fun hu=>k508 hu a0 p7
   let p9:=fun hu=>k87 hu p6
   let p10:=nn (fun hu=>k34 hu p8 p9)
   let p11:=fun hu=>k118 p10 hu
   let p12:=nn (fun hu=>k556 hu a1)
   let p13:=fun hu=>k89 hu p12
   let p14:=nn (fun hu=>k561 hu a1)
   let p15:=fun hu=>k240 p14 hu
   let p16:=nn (fun hu=>k77 a1 p15 hu)
   let p17:=fun hu=>k340 hu p16
   let p18:=fun hu=>k433 hu p11 p13 p17
   let p19:=nn (fun hu=>k436 a0 hu p18 p13)
   let p20:=fun hu=>k232 p19 hu
   let p21:=fun hu=>k424 hu p5 p20 p3
   let p22:=nn (fun hu=>k46 p4 p21 hu)
   let p23:=fun hu=>k286 p12 hu
   let p24:=nn (fun hu=>k50 p20 p23 hu)
   k258 p22 p24
  have k563:c 55 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k380 hu
   let p1:=nn (fun hu=>k561 hu a0)
   let p2:=fun hu=>k347 p1 hu
   let p3:=nn (fun hu=>k26 p0 p2 hu)
   let p4:=fun hu=>k320 p3 hu
   let p5:=fun hu=>k562 hu a0
   let p6:=fun hu=>k438 hu p4 p5
   let p7:=fun hu=>k9 hu p1
   let p8:=nn (fun hu=>k556 hu a0)
   let p9:=fun hu=>k89 hu p8
   let p10:=fun hu=>k464 hu p6 p7 p9 a0
   let p11:=nn (fun hu=>k62 hu p10 p4)
   let p12:=fun hu=>k269 hu p11
   let p13:=nn (fun hu=>k560 hu a0)
   let p14:=fun hu=>k87 hu p13
   let p15:=nn (fun hu=>k34 p12 hu p14)
   let p16:=fun hu=>k91 p11 hu
   let p17:=fun hu=>k368 p1 hu
   let p18:=nn (fun hu=>k66 p16 p17 hu)
   let p19:=fun hu=>k110 hu p18
   let p20:=fun hu=>k60 hu p13
   let p21:=fun hu=>k377 hu
   let p22:=fun hu=>k127 hu p13
   let p23:=nn (fun hu=>k27 hu p21 p22)
   let p24:=fun hu=>k166 p23 hu
   let p25:=fun hu=>k240 p1 hu
   let p26:=nn (fun hu=>k77 a0 p25 hu)
   let p27:=fun hu=>k340 hu p26
   let p28:=fun hu=>k433 hu p24 p9 p27
   let p29:=nn (fun hu=>k75 p6 hu p28)
   let p30:=fun hu=>k115 p1 hu
   let p31:=fun hu=>k553 hu a0
   let p32:=nn (fun hu=>k80 hu p30 p31)
   let p33:=nn (fun hu=>k496 p29 p24 p14 hu p28 p5 p32 a0)
   let p34:=fun hu=>k223 hu p33
   k396 p15 p19 p20 p34
  have k564:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k268 a0 hu
   k563 p0
  have k565:c 13 ≠ 2 → c 9 ≠ 2 → c 29 = 1 → c 1 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a3 hu
   let p1:=fun hu=>k289 hu a2
   let p2:=fun hu=>k95 a2 hu
   let p3:=fun hu=>k564 hu
   let p4:=fun hu=>k128 a3 hu
   let p5:=nn (fun hu=>k545 a1 hu p1 p2 p3 a0 p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k307 a2 hu
   let p8:=nn (fun hu=>k51 p6 p7 hu)
   let p9:=fun hu=>k137 p8 hu
   let p10:=nn (fun hu=>k64 p0 hu p9)
   let p11:=fun hu=>k143 hu p8
   let p12:=nn (fun hu=>k549 a1 hu p11 a2 p3 a0 p4)
   k350 p10 p12
  have k566:c 38 = 2 → c 53 = 1 → c 49 ≠ 2 → c 0 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k143 hu a0
   let p2:=nn (fun hu=>k2 hu a3 p1)
   let p3:=fun hu=>k364 p2 hu
   let p4:=fun hu=>k137 a0 hu
   let p5:=nn (fun hu=>k64 a4 hu p4)
   let p6:=fun hu=>k350 p5 hu
   let p7:=nn (fun hu=>k70 p3 p6 hu)
   let p8:=fun hu=>k338 hu p7
   let p9:=nn (fun hu=>k30 p0 hu p8)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k279 p2 hu
   let p12:=nn (fun hu=>k22 p11 p10 hu)
   let p13:=fun hu=>k155 hu p12
   let p14:=nn (fun hu=>k385 a1 hu p10 p13)
   let p15:=fun hu=>k389 hu p10 p13
   k391 p14 a2 p15
  have k567:c 23 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k31 hu a0 a1)
   let p1:=fun hu=>k180 p0 hu
   let p2:=fun hu=>k388 hu a0 a2
   k43 p1 a3 p2
  have k568:c 14 = 2 → c 0 ≠ 1 → c 38 ≠ 2 → c 1 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k2 hu a1 p0)
   let p2:=fun hu=>k141 p1 hu
   let p3:=nn (fun hu=>k51 p2 hu a2)
   let p4:=fun hu=>k373 hu
   let p5:=fun hu=>k179 a0 hu
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k5 a3 hu
   let p9:=fun hu=>k245 a3 hu
   let p10:=fun hu=>k364 p1 hu
   let p11:=nn (fun hu=>k443 p7 p8 hu p9 p10)
   k136 p3 p11
  have k569:c 8 = 1 → c 9 ≠ 2 → c 29 = 2 → c 1 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a2
   let p1:=nn (fun hu=>k442 a0 p0 hu)
   let p2:=fun hu=>k214 p1 hu
   let p3:=fun hu=>k96 a2 hu
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k358 hu p4
   let p6:=nn (fun hu=>k15 p5 hu a1)
   let p7:=fun hu=>k249 p6 hu
   let p8:=fun hu=>k197 hu p4
   let p9:=fun hu=>k98 a0 hu
   let p10:=fun hu=>k564 hu
   let p11:=fun hu=>k128 a3 hu
   let p12:=nn (fun hu=>k545 a1 p8 p9 p2 p10 hu p11)
   let p13:=fun hu=>k125 p12 hu
   let p14:=fun hu=>k245 a3 hu
   let p15:=fun hu=>k548 a2 p10 hu p11
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k103 p16 hu
   k567 p7 p13 a1 p17
  have k570:c 5 = 1 → c 1 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k81 hu p0 p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k128 a1 hu
   let p5:=fun hu=>k184 a0 hu
   let p6:=nn (fun hu=>k73 p4 p5 hu)
   let p7:=fun hu=>k296 hu p6
   let p8:=nn (fun hu=>k21 p3 hu p7)
   let p9:=fun hu=>k245 a1 hu
   let p10:=fun hu=>k564 hu
   let p11:=fun hu=>k550 p10 hu a1
   let p12:=nn (fun hu=>k35 p9 hu p11)
   k157 p8 p12
  have k571:c 14 = 2 → c 38 ≠ 2 → c 1 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k570 hu a2
   let p1:=fun hu=>k155 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k189 p2 hu
   let p4:=nn (fun hu=>k568 a0 hu a1 a2)
   let p5:=fun hu=>k332 p4 hu
   let p6:=fun hu=>k537 hu
   k81 p3 p5 p6
  have k572:c 29 = 2 → c 1 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k564 hu
   let p1:=fun hu=>k570 hu a1
   let p2:=fun hu=>k308 a0 hu
   let p3:=fun hu=>k571 hu p2 a1
   let p4:=fun hu=>k290 hu a0
   let p5:=fun hu=>k128 a1 hu
   let p6:=nn (fun hu=>k541 p1 p3 hu p4 p5)
   let p7:=nn (fun hu=>k569 p6 hu a0 a1)
   let p8:=fun hu=>k354 hu p7
   let p9:=nn (fun hu=>k10 p0 hu p8)
   let p10:=nn (fun hu=>k442 p6 p4 hu)
   k210 p9 p10
  have k573:c 9 ≠ 2 → c 1 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k203 a1 hu
   let p1:=fun hu=>k572 hu a1
   let p2:=nn (fun hu=>k37 p0 hu p1)
   let p3:=nn (fun hu=>k565 hu a0 p2 a1)
   let p4:=fun hu=>k125 p3 hu
   let p5:=fun hu=>k245 a1 hu
   let p6:=fun hu=>k564 hu
   let p7:=fun hu=>k550 p6 hu a1
   let p8:=nn (fun hu=>k35 p5 hu p7)
   let p9:=fun hu=>k103 p8 hu
   let p10:=nn (fun hu=>k567 hu p4 a0 p9)
   let p11:=fun hu=>k317 p10 hu
   let p12:=fun hu=>k249 hu p10
   let p13:=nn (fun hu=>k15 hu p12 a0)
   let p14:=fun hu=>k358 p13 hu
   let p15:=fun hu=>k95 p2 hu
   let p16:=nn (fun hu=>k78 p14 p15 hu)
   let p17:=fun hu=>k199 hu p16
   let p18:=nn (fun hu=>k61 hu p11 p17)
   let p19:=fun hu=>k297 hu p18
   let p20:=fun hu=>k307 p2 hu
   let p21:=nn (fun hu=>k51 p19 p20 hu)
   let p22:=fun hu=>k128 a1 hu
   let p23:=fun hu=>k296 p3 hu
   let p24:=nn (fun hu=>k73 p22 hu p23)
   let p25:=fun hu=>k543 hu a0 p6 p15
   let p26:=fun hu=>k291 p18 hu
   let p27:=fun hu=>k537 hu
   let p28:=nn (fun hu=>k81 p26 hu p27)
   let p29:=fun hu=>k332 hu p28
   let p30:=fun hu=>k138 a1 hu
   k566 p21 p24 p25 p29 p30
  have k574:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k570 hu a0
   let p1:=fun hu=>k203 a0 hu
   let p2:=fun hu=>k572 hu a0
   let p3:=nn (fun hu=>k37 p1 hu p2)
   let p4:=fun hu=>k95 p3 hu
   let p5:=nn (fun hu=>k573 hu a0)
   let p6:=fun hu=>k360 p5 hu
   let p7:=nn (fun hu=>k78 hu p4 p6)
   let p8:=fun hu=>k213 hu p7
   let p9:=fun hu=>k564 hu
   let p10:=fun hu=>k354 hu p5
   let p11:=nn (fun hu=>k10 p9 hu p10)
   let p12:=fun hu=>k210 p11 hu
   let p13:=nn (fun hu=>k69 p8 p12 hu)
   let p14:=fun hu=>k244 hu p13
   let p15:=fun hu=>k442 hu p14 p12
   let p16:=fun hu=>k128 a0 hu
   let p17:=nn (fun hu=>k541 p0 hu p15 p14 p16)
   let p18:=fun hu=>k155 hu p17
   let p19:=nn (fun hu=>k11 hu p0 p18)
   let p20:=fun hu=>k189 p19 hu
   let p21:=fun hu=>k307 p3 hu
   let p22:=fun hu=>k407 hu p1 p6 p21
   let p23:=nn (fun hu=>k571 p17 hu a0)
   let p24:=fun hu=>k299 p23 hu
   let p25:=nn (fun hu=>k61 p22 hu p24)
   let p26:=fun hu=>k292 p25 hu
   let p27:=fun hu=>k537 hu
   k81 p20 p26 p27
  have k575:c 29 = 1 → c 9 = 2 → c 38 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k38 hu a0
   let p1:=fun hu=>k360 a1 hu
   let p2:=fun hu=>k53 hu a2
   let p3:=fun hu=>k407 hu p0 p1 p2
   let p4:=fun hu=>k299 a2 hu
   let p5:=nn (fun hu=>k61 p3 hu p4)
   let p6:=fun hu=>k292 p5 hu
   let p7:=fun hu=>k537 hu
   let p8:=nn (fun hu=>k81 hu p6 p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k574 hu
   let p11:=fun hu=>k204 hu a0
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=fun hu=>k130 p12 hu
   let p14:=nn (fun hu=>k73 a3 hu p13)
   let p15:=fun hu=>k184 hu p14
   let p16:=nn (fun hu=>k11 p9 p15 hu)
   let p17:=fun hu=>k95 a0 hu
   let p18:=nn (fun hu=>k78 hu p17 p1)
   let p19:=fun hu=>k213 hu p18
   let p20:=fun hu=>k564 hu
   let p21:=fun hu=>k354 hu a1
   let p22:=nn (fun hu=>k10 p20 hu p21)
   let p23:=fun hu=>k210 p22 hu
   let p24:=nn (fun hu=>k69 p19 p23 hu)
   let p25:=fun hu=>k244 hu p24
   let p26:=fun hu=>k442 hu p25 p23
   let p27:=nn (fun hu=>k541 p15 hu p26 p25 a3)
   k155 p16 p27
  have k576:c 31 = 1 → c 27 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a1)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k376 hu
   let p4:=fun hu=>k100 a0 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k122 hu p5
   k43 p2 a2 p6
  have k577:c 53 = 1 → c 0 ≠ 1 → c 15 ≠ 0 → c 33 ≠ 1 → c 38 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k143 hu a4
   let p2:=nn (fun hu=>k2 hu a1 p1)
   let p3:=fun hu=>k364 p2 hu
   let p4:=fun hu=>k381 hu
   let p5:=fun hu=>k176 hu a0
   let p6:=nn (fun hu=>k23 a2 p5 hu)
   let p7:=fun hu=>k244 p6 hu
   let p8:=nn (fun hu=>k566 a4 a0 p7 a1 hu)
   let p9:=fun hu=>k361 hu p8
   let p10:=fun hu=>k574 hu
   let p11:=fun hu=>k129 hu a0
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=fun hu=>k247 p12 hu
   let p14:=fun hu=>k576 hu p13 a3
   let p15:=nn (fun hu=>k40 p9 p14 hu)
   let p16:=fun hu=>k146 hu p15
   let p17:=nn (fun hu=>k28 p4 hu p16)
   let p18:=fun hu=>k312 p17 hu
   let p19:=nn (fun hu=>k70 p3 p18 hu)
   let p20:=fun hu=>k338 hu p19
   let p21:=nn (fun hu=>k30 p0 hu p20)
   let p22:=fun hu=>k178 hu p21
   let p23:=nn (fun hu=>k385 a0 a2 p22 hu)
   let p24:=fun hu=>k279 p2 hu
   let p25:=nn (fun hu=>k22 p24 p22 hu)
   k155 p23 p25
  have k578:c 9 = 2 → c 38 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 a0 hu
   let p1:=fun hu=>k575 hu a0 a1 a2
   let p2:=fun hu=>k52 hu a1
   let p3:=fun hu=>k440 hu p0 p1 p2
   let p4:=fun hu=>k299 a1 hu
   let p5:=nn (fun hu=>k61 hu p3 p4)
   let p6:=fun hu=>k291 p5 hu
   let p7:=fun hu=>k537 hu
   let p8:=nn (fun hu=>k81 p6 hu p7)
   let p9:=fun hu=>k332 hu p8
   let p10:=fun hu=>k308 hu a1
   let p11:=nn (fun hu=>k37 hu p1 p10)
   let p12:=fun hu=>k288 hu p11
   let p13:=fun hu=>k382 hu
   let p14:=fun hu=>k113 a0 hu
   let p15:=nn (fun hu=>k24 p13 hu p14)
   let p16:=fun hu=>k170 p15 hu
   let p17:=fun hu=>k577 hu p9 p12 p16 a1
   let p18:=nn (fun hu=>k73 a2 p17 hu)
   let p19:=fun hu=>k130 hu p18
   let p20:=fun hu=>k574 hu
   let p21:=nn (fun hu=>k3 p20 hu p19)
   let p22:=fun hu=>k139 p21 hu
   let p23:=fun hu=>k316 hu p5
   let p24:=fun hu=>k250 a0 hu
   let p25:=nn (fun hu=>k31 p23 hu p24)
   let p26:=fun hu=>k124 hu p25
   let p27:=fun hu=>k296 hu p18
   let p28:=nn (fun hu=>k21 hu p26 p27)
   let p29:=fun hu=>k156 p28 hu
   let p30:=fun hu=>k143 hu a1
   let p31:=nn (fun hu=>k2 hu p9 p30)
   let p32:=fun hu=>k364 p31 hu
   let p33:=nn (fun hu=>k443 hu p19 p22 p29 p32)
   let p34:=fun hu=>k564 hu
   let p35:=fun hu=>k354 hu a0
   let p36:=nn (fun hu=>k10 p34 hu p35)
   let p37:=fun hu=>k210 p36 hu
   let p38:=fun hu=>k279 p31 hu
   let p39:=fun hu=>k185 hu p18
   k445 p33 p22 p20 a2 p29 p37 p38 p39
  have k579:c 59 = 1 → c 49 ≠ 1 → c 15 ≠ 0 → c 13 ≠ 2 → c 5 ≠ 2 → c 45 ≠ 1 → c 0 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k335 hu a0
   let p2:=nn (fun hu=>k21 hu p1 a3)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k332 hu a0
   let p5:=nn (fun hu=>k2 hu p4 a6)
   k446 a5 a2 p0 a7 p3 a1 p5 a4
  have k580:c 1 = 1 → c 38 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=fun hu=>k308 hu a1
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k129 a0 hu
   let p5:=nn (fun hu=>k73 a2 p4 hu)
   let p6:=fun hu=>k177 hu p5
   let p7:=nn (fun hu=>k23 p3 hu p6)
   let p8:=fun hu=>k243 p7 hu
   let p9:=fun hu=>k296 hu p5
   let p10:=fun hu=>k185 hu p5
   let p11:=fun hu=>k139 a0 hu
   let p12:=fun hu=>k143 hu a1
   let p13:=fun hu=>k579 hu p8 p3 p9 p10 p11 p12 a2
   let p14:=fun hu=>k536 a0 hu
   let p15:=nn (fun hu=>k81 hu p13 p14)
   let p16:=fun hu=>k331 hu p15
   let p17:=nn (fun hu=>k2 p16 hu p12)
   let p18:=fun hu=>k365 p17 hu
   let p19:=fun hu=>k137 a1 hu
   let p20:=nn (fun hu=>k64 hu p11 p19)
   let p21:=fun hu=>k349 p20 hu
   let p22:=nn (fun hu=>k441 p18 hu p11 p21)
   let p23:=fun hu=>k334 hu p15
   let p24:=nn (fun hu=>k21 p23 hu p9)
   let p25:=fun hu=>k124 p24 hu
   let p26:=fun hu=>k578 hu a1 a2
   let p27:=fun hu=>k388 hu p25 p26
   let p28:=fun hu=>k246 a0 hu
   k386 p22 p27 p28
  have k581:c 59 = 0 → c 13 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 2 → c 43 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k573 a3 hu
   let p1:=fun hu=>k291 hu a0
   let p2:=nn (fun hu=>k61 p1 hu a4)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k334 hu a0
   let p5:=nn (fun hu=>k21 p4 a1 hu)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k567 p3 p6 a3 hu)
   let p8:=fun hu=>k103 hu p7
   let p9:=fun hu=>k388 hu p3 a3
   let p10:=fun hu=>k386 hu p9 p8
   let p11:=fun hu=>k331 hu a0
   let p12:=nn (fun hu=>k2 p11 hu a5)
   let p13:=fun hu=>k365 p12 hu
   k390 p0 p8 p10 a2 p13
  have k582:c 33 ≠ 1 → c 43 = 0 → c 0 ≠ 1 → c 53 = 1 → c 27 ≠ 2 → c 38 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k143 hu a5
   let p2:=nn (fun hu=>k2 hu a2 p1)
   let p3:=fun hu=>k279 p2 hu
   let p4:=fun hu=>k378 hu
   let p5:=nn (fun hu=>k577 a3 a2 hu a0 a5)
   let p6:=fun hu=>k288 p5 hu
   let p7:=fun hu=>k53 hu a5
   let p8:=nn (fun hu=>k407 a1 p6 hu p7)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k391 p5 p9 hu)
   let p11:=fun hu=>k356 p10 hu
   let p12:=nn (fun hu=>k39 p4 p11 hu)
   let p13:=fun hu=>k207 hu p12
   let p14:=nn (fun hu=>k22 p3 hu p13)
   let p15:=fun hu=>k178 p14 hu
   let p16:=nn (fun hu=>k30 p0 p15 hu)
   let p17:=fun hu=>k364 p2 hu
   let p18:=fun hu=>k381 hu
   let p19:=nn (fun hu=>k566 a5 a3 p9 a2 hu)
   let p20:=fun hu=>k361 hu p19
   let p21:=fun hu=>k576 hu a4 a0
   let p22:=nn (fun hu=>k40 p20 p21 hu)
   let p23:=fun hu=>k146 hu p22
   let p24:=nn (fun hu=>k28 p18 hu p23)
   let p25:=fun hu=>k312 p24 hu
   let p26:=nn (fun hu=>k70 p17 p25 hu)
   k338 p16 p26
  have k583:c 38 = 2 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k580 hu a0 a1
   let p2:=nn (fun hu=>k3 p0 p1 hu)
   let p3:=fun hu=>k130 p2 hu
   let p4:=nn (fun hu=>k73 a1 hu p3)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k578 hu a0 a1
   let p7:=fun hu=>k299 a0 hu
   let p8:=fun hu=>k143 hu a0
   let p9:=fun hu=>k581 hu p5 p1 p6 p7 p8
   let p10:=fun hu=>k537 hu
   let p11:=nn (fun hu=>k81 p9 hu p10)
   let p12:=fun hu=>k292 hu p11
   let p13:=nn (fun hu=>k61 hu p12 p7)
   let p14:=fun hu=>k332 hu p11
   let p15:=fun hu=>k247 p2 hu
   let p16:=nn (fun hu=>k582 hu p13 p14 p4 p15 a0)
   let p17:=fun hu=>k103 hu p16
   let p18:=fun hu=>k44 p16 hu
   let p19:=fun hu=>k386 hu p18 p17
   let p20:=nn (fun hu=>k390 p0 p17 p19 p1 hu)
   let p21:=nn (fun hu=>k450 p4 p0 p20 hu)
   let p22:=fun hu=>k316 hu p13
   let p23:=fun hu=>k181 hu p16
   let p24:=nn (fun hu=>k31 p22 p23 hu)
   k125 p21 p24
  have k584:c 33 = 1 → c 23 ≠ 1 → c 1 ≠ 1 → c 59 = 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k103 hu a0
   let p2:=fun hu=>k44 a0 hu
   let p3:=fun hu=>k386 hu p2 p1
   let p4:=nn (fun hu=>k390 p0 p1 p3 a2 hu)
   let p5:=fun hu=>k350 hu p4
   let p6:=nn (fun hu=>k3 p0 a2 hu)
   let p7:=fun hu=>k140 p6 hu
   let p8:=nn (fun hu=>k64 hu p5 p7)
   let p9:=fun hu=>k135 hu p8
   let p10:=nn (fun hu=>k51 p9 hu a4)
   let p11:=fun hu=>k307 hu p10
   let p12:=fun hu=>k205 p6 hu
   let p13:=nn (fun hu=>k37 hu p11 p12)
   let p14:=fun hu=>k94 p13 hu
   let p15:=fun hu=>k247 p6 hu
   let p16:=nn (fun hu=>k35 hu p1 p15)
   let p17:=fun hu=>k156 hu p16
   let p18:=fun hu=>k335 hu a3
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k125 p19 hu
   let p21:=nn (fun hu=>k31 hu a1 p20)
   let p22:=fun hu=>k248 hu p21
   let p23:=fun hu=>k382 hu
   let p24:=fun hu=>k170 hu a0
   let p25:=nn (fun hu=>k24 p23 p24 hu)
   let p26:=fun hu=>k113 hu p25
   let p27:=nn (fun hu=>k15 p22 hu p26)
   let p28:=fun hu=>k359 p27 hu
   let p29:=fun hu=>k316 p21 hu
   let p30:=fun hu=>k292 hu a3
   let p31:=nn (fun hu=>k61 p29 p30 hu)
   let p32:=fun hu=>k199 p31 hu
   k78 p14 p28 p32
  have k585:c 29 = 0 → c 50 ≠ 1 → c 53 = 1 → c 0 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k306 a0 hu
   let p3:=nn (fun hu=>k51 p2 hu a4)
   let p4:=fun hu=>k136 p3 hu
   let p5:=fun hu=>k203 hu a0
   let p6:=fun hu=>k129 hu a2
   let p7:=nn (fun hu=>k3 p5 p6 hu)
   let p8:=fun hu=>k140 p7 hu
   let p9:=nn (fun hu=>k64 hu p4 p8)
   let p10:=fun hu=>k349 p9 hu
   let p11:=nn (fun hu=>k70 p10 a1 hu)
   let p12:=fun hu=>k338 hu p11
   let p13:=nn (fun hu=>k30 p1 hu p12)
   let p14:=fun hu=>k178 hu p13
   let p15:=nn (fun hu=>k385 a2 p0 p14 hu)
   let p16:=fun hu=>k366 hu p11
   let p17:=nn (fun hu=>k2 hu a3 p16)
   let p18:=fun hu=>k279 p17 hu
   let p19:=nn (fun hu=>k22 p18 p14 hu)
   k155 p15 p19
  have k586:c 29 = 1 → c 49 ≠ 1 → c 56 ≠ 2 → c 59 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 hu a3
   let p1:=fun hu=>k307 a0 hu
   let p2:=fun hu=>k583 hu a4
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k141 hu p3
   let p5:=fun hu=>k332 hu a3
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k95 a0 hu
   let p9:=nn (fun hu=>k78 hu p8 a2)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k69 p10 a1 hu)
   let p12:=fun hu=>k244 hu p11
   let p13:=fun hu=>k442 hu p12 a1
   k541 p0 p7 p13 p12 a4
  have k587:c 50 = 1 → c 31 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k64 hu p0 a2)
   let p2:=fun hu=>k361 hu p1
   let p3:=fun hu=>k381 hu
   let p4:=fun hu=>k312 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k146 p5 hu
   k40 p2 a1 p6
  have k588:c 23 ≠ 1 → c 53 = 1 → c 59 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k564 hu
   let p1:=fun hu=>k574 hu
   let p2:=fun hu=>k129 hu a1
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k247 p3 hu
   let p5:=fun hu=>k583 hu a3
   let p6:=fun hu=>k584 hu a0 p2 a2 p5
   let p7:=fun hu=>k576 hu p4 p6
   let p8:=fun hu=>k140 p3 hu
   let p9:=fun hu=>k587 hu p7 p8
   let p10:=fun hu=>k332 hu a2
   let p11:=fun hu=>k585 hu p9 a1 p10 p5
   let p12:=fun hu=>k205 p3 hu
   let p13:=nn (fun hu=>k37 p11 hu p12)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k51 hu p14 p5)
   let p16:=fun hu=>k297 p15 hu
   let p17:=fun hu=>k292 hu a2
   let p18:=nn (fun hu=>k61 p16 p17 hu)
   let p19:=fun hu=>k199 p18 hu
   let p20:=nn (fun hu=>k586 p13 hu p19 a2 a3)
   let p21:=fun hu=>k210 hu p20
   let p22:=nn (fun hu=>k538 a2 p16 a0 hu)
   let p23:=fun hu=>k125 p22 hu
   let p24:=nn (fun hu=>k567 a0 p23 hu p6)
   let p25:=fun hu=>k354 hu p24
   k10 p0 p21 p25
  have k589:c 53 = 1 → c 59 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k564 hu
   let p1:=fun hu=>k574 hu
   let p2:=fun hu=>k129 hu a0
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k247 p3 hu
   let p5:=nn (fun hu=>k588 hu a0 a1 a2)
   let p6:=fun hu=>k181 p5 hu
   let p7:=fun hu=>k576 hu p4 p6
   let p8:=fun hu=>k140 p3 hu
   let p9:=fun hu=>k587 hu p7 p8
   let p10:=fun hu=>k332 hu a1
   let p11:=fun hu=>k583 hu a2
   let p12:=fun hu=>k585 hu p9 a0 p10 p11
   let p13:=fun hu=>k205 p3 hu
   let p14:=nn (fun hu=>k37 p12 hu p13)
   let p15:=fun hu=>k307 p14 hu
   let p16:=nn (fun hu=>k51 hu p15 p11)
   let p17:=fun hu=>k297 p16 hu
   let p18:=fun hu=>k292 hu a1
   let p19:=nn (fun hu=>k61 p17 p18 hu)
   let p20:=fun hu=>k199 p19 hu
   let p21:=nn (fun hu=>k586 p14 hu p20 a1 a2)
   let p22:=fun hu=>k210 hu p21
   let p23:=nn (fun hu=>k10 p0 p22 hu)
   let p24:=fun hu=>k95 p14 hu
   let p25:=nn (fun hu=>k78 hu p24 p20)
   let p26:=fun hu=>k358 hu p25
   let p27:=fun hu=>k249 hu p5
   let p28:=nn (fun hu=>k15 p26 p27 hu)
   k354 p23 p28
  have k590:c 59 = 1 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k589 hu a0 a1
   let p2:=nn (fun hu=>k73 a1 p1 hu)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k3 p0 hu p3)
   let p5:=fun hu=>k204 p4 hu
   let p6:=fun hu=>k564 hu
   let p7:=fun hu=>k335 hu a0
   let p8:=fun hu=>k296 hu p2
   let p9:=nn (fun hu=>k21 hu p7 p8)
   let p10:=fun hu=>k156 p9 hu
   let p11:=fun hu=>k394 hu p0 p1 p8
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   let p13:=fun hu=>k548 hu p6 p12 a1
   let p14:=nn (fun hu=>k37 hu p5 p13)
   let p15:=fun hu=>k346 p12 hu
   let p16:=fun hu=>k139 p4 hu
   let p17:=nn (fun hu=>k449 p14 hu a1 p15 p16 p8)
   let p18:=fun hu=>k243 p17 hu
   let p19:=fun hu=>k288 hu p14
   let p20:=fun hu=>k185 hu p2
   let p21:=nn (fun hu=>k579 a0 p18 p19 p8 p20 p16 hu a1)
   let p22:=fun hu=>k190 hu a0
   let p23:=fun hu=>k98 hu p17
   let p24:=fun hu=>k177 hu p2
   let p25:=nn (fun hu=>k541 p22 hu p23 p24 a1)
   k281 p21 p25
  have k591:c 53 ≠ 1 → c 29 = 0 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 a1 hu
   let p1:=fun hu=>k583 hu a2
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k136 p2 hu
   let p4:=fun hu=>k203 hu a1
   let p5:=nn (fun hu=>k73 a2 a0 hu)
   let p6:=fun hu=>k296 hu p5
   let p7:=fun hu=>k394 hu p4 a0 p6
   let p8:=fun hu=>k590 hu a2
   let p9:=fun hu=>k288 hu a1
   let p10:=fun hu=>k524 p9 p4 hu
   let p11:=nn (fun hu=>k81 hu p8 p10)
   let p12:=fun hu=>k298 p2 hu
   let p13:=nn (fun hu=>k542 p11 hu p12 p6)
   let p14:=fun hu=>k180 p13 hu
   let p15:=fun hu=>k382 hu
   let p16:=fun hu=>k248 hu p13
   let p17:=fun hu=>k94 a1 hu
   let p18:=fun hu=>k291 hu p11
   let p19:=nn (fun hu=>k61 p18 p12 hu)
   let p20:=fun hu=>k199 p19 hu
   let p21:=nn (fun hu=>k78 p17 hu p20)
   let p22:=fun hu=>k359 hu p21
   let p23:=nn (fun hu=>k15 p16 p22 hu)
   let p24:=fun hu=>k113 p23 hu
   let p25:=nn (fun hu=>k24 p15 hu p24)
   let p26:=fun hu=>k170 p25 hu
   let p27:=nn (fun hu=>k43 p14 p26 hu)
   let p28:=fun hu=>k104 hu p27
   let p29:=nn (fun hu=>k35 hu p7 p28)
   let p30:=fun hu=>k344 p29 hu
   let p31:=fun hu=>k576 hu p28 p26
   let p32:=nn (fun hu=>k40 p30 p31 hu)
   let p33:=fun hu=>k363 p32 hu
   let p34:=nn (fun hu=>k64 hu p3 p33)
   let p35:=fun hu=>k587 hu p31 p33
   let p36:=fun hu=>k331 hu p11
   let p37:=fun hu=>k142 hu p2
   let p38:=nn (fun hu=>k2 p36 p37 hu)
   let p39:=fun hu=>k366 p38 hu
   let p40:=nn (fun hu=>k70 hu p35 p39)
   k349 p34 p40
  have k592:c 29 = 0 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k591 hu a0 a1)
   let p1:=fun hu=>k306 a0 hu
   let p2:=fun hu=>k583 hu a1
   let p3:=nn (fun hu=>k51 p1 hu p2)
   let p4:=fun hu=>k142 hu p3
   let p5:=nn (fun hu=>k585 a0 hu p0 p4 p2)
   let p6:=fun hu=>k203 hu a0
   let p7:=fun hu=>k129 hu p0
   let p8:=nn (fun hu=>k3 p6 p7 hu)
   let p9:=fun hu=>k140 p8 hu
   let p10:=nn (fun hu=>k587 p5 hu p9)
   let p11:=fun hu=>k590 hu a1
   let p12:=fun hu=>k288 hu a0
   let p13:=fun hu=>k524 p12 p6 hu
   let p14:=nn (fun hu=>k81 hu p11 p13)
   let p15:=fun hu=>k334 hu p14
   let p16:=fun hu=>k295 hu p0
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=fun hu=>k158 p17 hu
   let p19:=nn (fun hu=>k576 p10 p18 hu)
   let p20:=fun hu=>k181 hu p19
   let p21:=fun hu=>k125 p17 hu
   let p22:=nn (fun hu=>k31 hu p20 p21)
   let p23:=fun hu=>k248 hu p22
   let p24:=fun hu=>k94 a0 hu
   let p25:=fun hu=>k291 hu p14
   let p26:=fun hu=>k298 p3 hu
   let p27:=nn (fun hu=>k61 p25 p26 hu)
   let p28:=fun hu=>k199 p27 hu
   let p29:=nn (fun hu=>k78 p24 hu p28)
   let p30:=fun hu=>k359 hu p29
   let p31:=fun hu=>k382 hu
   let p32:=fun hu=>k170 hu p19
   let p33:=nn (fun hu=>k24 p31 p32 hu)
   let p34:=fun hu=>k113 hu p33
   k15 p23 p30 p34
  have k593:c 33 = 1 → c 50 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k103 hu a0
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k386 hu p1 p0
   let p3:=nn (fun hu=>k390 hu p0 p2 a2 a1)
   k574 p3
  have k594:c 23 = 1 → c 53 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k184 hu a1
   let p1:=fun hu=>k590 hu a2
   let p2:=fun hu=>k537 hu
   let p3:=nn (fun hu=>k81 hu p1 p2)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k11 p4 p0 hu)
   let p6:=fun hu=>k155 p5 hu
   let p7:=fun hu=>k592 hu a2
   let p8:=fun hu=>k574 hu
   let p9:=fun hu=>k129 hu a1
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k37 p7 hu p11)
   let p13:=fun hu=>k95 p12 hu
   let p14:=fun hu=>k291 hu p3
   let p15:=fun hu=>k317 a0 hu
   let p16:=nn (fun hu=>k61 p14 p15 hu)
   let p17:=fun hu=>k199 p16 hu
   let p18:=nn (fun hu=>k78 hu p13 p17)
   let p19:=fun hu=>k213 hu p18
   let p20:=fun hu=>k564 hu
   let p21:=fun hu=>k358 hu p18
   let p22:=fun hu=>k249 hu a0
   let p23:=nn (fun hu=>k15 p21 p22 hu)
   let p24:=fun hu=>k354 hu p23
   let p25:=nn (fun hu=>k10 p20 hu p24)
   let p26:=fun hu=>k210 p25 hu
   let p27:=nn (fun hu=>k69 p19 p26 hu)
   let p28:=fun hu=>k244 hu p27
   let p29:=fun hu=>k442 hu p28 p26
   k541 p0 p6 p29 p28 a2
  have k595:c 53 = 1 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k184 hu a0
   let p1:=fun hu=>k590 hu a1
   let p2:=fun hu=>k537 hu
   let p3:=nn (fun hu=>k81 hu p1 p2)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k11 p4 p0 hu)
   let p6:=fun hu=>k155 p5 hu
   let p7:=fun hu=>k592 hu a1
   let p8:=fun hu=>k574 hu
   let p9:=fun hu=>k129 hu a0
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k37 p7 hu p11)
   let p13:=fun hu=>k95 p12 hu
   let p14:=fun hu=>k594 hu a0 a1
   let p15:=fun hu=>k334 hu p3
   let p16:=fun hu=>k295 hu a0
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=fun hu=>k125 p17 hu
   let p19:=nn (fun hu=>k31 hu p14 p18)
   let p20:=fun hu=>k180 p19 hu
   let p21:=fun hu=>k307 p12 hu
   let p22:=fun hu=>k583 hu a1
   let p23:=nn (fun hu=>k51 hu p21 p22)
   let p24:=fun hu=>k135 p23 hu
   let p25:=fun hu=>k140 p10 hu
   let p26:=nn (fun hu=>k64 p24 hu p25)
   let p27:=fun hu=>k350 p26 hu
   let p28:=fun hu=>k593 hu p27 p9
   let p29:=nn (fun hu=>k43 p20 p28 hu)
   let p30:=nn (fun hu=>k388 p29 p14 hu)
   let p31:=fun hu=>k360 p30 hu
   let p32:=nn (fun hu=>k78 hu p13 p31)
   let p33:=fun hu=>k213 hu p32
   let p34:=fun hu=>k564 hu
   let p35:=fun hu=>k354 hu p30
   let p36:=nn (fun hu=>k10 p34 hu p35)
   let p37:=fun hu=>k210 p36 hu
   let p38:=nn (fun hu=>k69 p33 p37 hu)
   let p39:=fun hu=>k244 hu p38
   let p40:=fun hu=>k442 hu p39 p37
   k541 p0 p6 p40 p39 a1
  have k596:c 31 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k590 hu a1
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k81 hu p0 p1)
   let p3:=fun hu=>k331 hu p2
   let p4:=fun hu=>k574 hu
   let p5:=fun hu=>k595 hu a1
   let p6:=nn (fun hu=>k73 a1 p5 hu)
   let p7:=fun hu=>k130 hu p6
   let p8:=nn (fun hu=>k3 p4 hu p7)
   let p9:=fun hu=>k139 p8 hu
   let p10:=fun hu=>k296 hu p6
   let p11:=fun hu=>k394 hu p4 p5 p10
   let p12:=fun hu=>k592 hu a1
   let p13:=fun hu=>k204 p8 hu
   let p14:=nn (fun hu=>k37 p12 p13 hu)
   let p15:=fun hu=>k564 hu
   let p16:=fun hu=>k548 p14 p15 hu a1
   let p17:=nn (fun hu=>k35 hu p11 p16)
   let p18:=fun hu=>k344 p17 hu
   let p19:=nn (fun hu=>k40 p18 a0 hu)
   let p20:=fun hu=>k363 p19 hu
   let p21:=nn (fun hu=>k64 hu p9 p20)
   let p22:=fun hu=>k135 hu p21
   let p23:=fun hu=>k583 hu a1
   let p24:=nn (fun hu=>k51 p22 hu p23)
   let p25:=fun hu=>k142 hu p24
   let p26:=fun hu=>k349 p21 hu
   let p27:=fun hu=>k587 hu a0 p20
   let p28:=nn (fun hu=>k70 p26 p27 hu)
   let p29:=fun hu=>k366 hu p28
   k2 p3 p25 p29
  have k597:c 53 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k590 hu a0
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k81 hu p0 p1)
   let p3:=fun hu=>k564 hu
   let p4:=fun hu=>k592 hu a0
   let p5:=fun hu=>k574 hu
   let p6:=fun hu=>k595 hu a0
   let p7:=nn (fun hu=>k73 a0 p6 hu)
   let p8:=fun hu=>k130 hu p7
   let p9:=nn (fun hu=>k3 p5 hu p8)
   let p10:=fun hu=>k204 p9 hu
   let p11:=nn (fun hu=>k37 p4 p10 hu)
   let p12:=fun hu=>k296 hu p7
   let p13:=fun hu=>k539 hu p3 p11 p12 a0
   let p14:=fun hu=>k376 hu
   let p15:=nn (fun hu=>k596 hu a0)
   let p16:=fun hu=>k100 p15 hu
   let p17:=nn (fun hu=>k57 p14 p16 hu)
   let p18:=fun hu=>k122 hu p17
   let p19:=fun hu=>k96 p11 hu
   let p20:=fun hu=>k409 p13 p18 hu p19
   let p21:=nn (fun hu=>k542 p2 hu p20 p12)
   let p22:=fun hu=>k248 hu p21
   let p23:=fun hu=>k382 hu
   let p24:=fun hu=>k548 p11 p3 hu a0
   let p25:=nn (fun hu=>k576 p15 p24 hu)
   let p26:=fun hu=>k170 hu p25
   let p27:=nn (fun hu=>k24 p23 p26 hu)
   let p28:=fun hu=>k113 hu p27
   k15 p22 p13 p28
  have k598:c 53 = 1 → False :=fun a0=>
   let p0:=fun hu=>k74 hu a0
   k595 a0 p0
  have k599:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k175 a0 hu
   k597 p0
  have k600:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k183 a0 hu
   k597 p0
  have k601:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k294 a0 hu
   k597 p0
  have k602:c 56 ≠ 1 → c 56 ≠ 2 → c 9 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k599 hu
   let p1:=nn (fun hu=>k78 hu a0 a1)
   let p2:=fun hu=>k94 hu p1
   let p3:=nn (fun hu=>k37 p2 a3 hu)
   let p4:=fun hu=>k290 hu p3
   let p5:=nn (fun hu=>k23 p0 hu p4)
   let p6:=fun hu=>k213 hu p1
   let p7:=fun hu=>k564 hu
   let p8:=fun hu=>k543 hu a2 p7 a0
   let p9:=nn (fun hu=>k69 p6 hu p8)
   k243 p5 p9
  have k603:c 23 ≠ 0 → c 43 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k601 hu
   let p1:=nn (fun hu=>k31 a0 a2 hu)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k21 p0 hu p2)
   let p4:=fun hu=>k542 hu a0 a1 p2
   let p5:=fun hu=>k537 hu
   let p6:=nn (fun hu=>k81 p4 hu p5)
   k335 p3 p6
  have k604:c 43 ≠ 1 → c 9 ≠ 2 → c 29 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k603 hu a0 a3)
   let p1:=fun hu=>k248 hu p0
   let p2:=nn (fun hu=>k15 p1 hu a1)
   let p3:=fun hu=>k359 p2 hu
   let p4:=fun hu=>k316 p0 hu
   let p5:=nn (fun hu=>k61 p4 a0 hu)
   let p6:=fun hu=>k199 p5 hu
   k602 p3 p6 a1 a2
  have k605:c 33 = 1 → c 50 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k593 a0 a1 hu)
   let p1:=fun hu=>k204 p0 hu
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k170 hu a0
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   let p5:=fun hu=>k113 hu p4
   let p6:=fun hu=>k181 hu a0
   let p7:=nn (fun hu=>k604 hu p5 p1 p6)
   let p8:=fun hu=>k198 p7 hu
   let p9:=nn (fun hu=>k602 p8 hu p5 p1)
   let p10:=fun hu=>k96 hu p9
   let p11:=nn (fun hu=>k37 hu p1 p10)
   let p12:=fun hu=>k298 hu p7
   let p13:=fun hu=>k44 a0 hu
   let p14:=fun hu=>k103 hu a0
   let p15:=fun hu=>k386 hu p13 p14
   let p16:=fun hu=>k139 p0 hu
   let p17:=nn (fun hu=>k441 a1 p15 p16 hu)
   let p18:=fun hu=>k349 hu p17
   let p19:=nn (fun hu=>k64 p18 p16 hu)
   let p20:=fun hu=>k137 hu p19
   let p21:=nn (fun hu=>k51 hu p12 p20)
   k306 p11 p21
  have k606:c 9 ≠ 2 → c 56 ≠ 1 → c 23 ≠ 1 → c 38 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k573 a0 hu
   let p1:=fun hu=>k598 hu
   let p2:=fun hu=>k605 hu a4
   let p3:=nn (fun hu=>k567 a2 hu a0 p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k394 hu p0 p1 p4
   let p6:=fun hu=>k599 hu
   let p7:=fun hu=>k392 hu p1 p6 a0 a4 p4
   let p8:=nn (fun hu=>k602 a1 hu a0 p7)
   let p9:=fun hu=>k96 hu p8
   let p10:=nn (fun hu=>k37 hu p7 p9)
   let p11:=fun hu=>k306 p10 hu
   let p12:=nn (fun hu=>k51 p11 a3 hu)
   let p13:=fun hu=>k137 p12 hu
   let p14:=fun hu=>k387 hu p5 p13 p0
   let p15:=fun hu=>k393 hu p13 a4
   let p16:=fun hu=>k388 hu a2 a0
   let p17:=nn (fun hu=>k43 hu p2 p16)
   let p18:=fun hu=>k102 hu p17
   let p19:=nn (fun hu=>k35 p18 p5 hu)
   let p20:=fun hu=>k346 p19 hu
   k40 p14 p15 p20
  have k607:c 43 = 1 → c 23 ≠ 1 → c 38 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k198 a0 hu
   let p2:=nn (fun hu=>k606 hu p1 a1 a2 a3)
   let p3:=fun hu=>k360 p2 hu
   let p4:=nn (fun hu=>k78 hu p1 p3)
   let p5:=fun hu=>k94 hu p4
   let p6:=fun hu=>k599 hu
   let p7:=fun hu=>k213 hu p4
   let p8:=fun hu=>k564 hu
   let p9:=fun hu=>k354 hu p2
   let p10:=nn (fun hu=>k10 p8 hu p9)
   let p11:=fun hu=>k210 p10 hu
   let p12:=nn (fun hu=>k69 p7 p11 hu)
   let p13:=fun hu=>k244 hu p12
   let p14:=nn (fun hu=>k23 p6 hu p13)
   let p15:=fun hu=>k289 p14 hu
   let p16:=nn (fun hu=>k37 p5 p15 hu)
   let p17:=fun hu=>k205 hu p16
   let p18:=nn (fun hu=>k3 p0 hu p17)
   let p19:=fun hu=>k246 p18 hu
   let p20:=fun hu=>k17 hu p2
   let p21:=nn (fun hu=>k409 p20 hu a0 p3)
   let p22:=fun hu=>k104 hu p21
   let p23:=nn (fun hu=>k35 hu p19 p22)
   let p24:=fun hu=>k344 p23 hu
   let p25:=fun hu=>k605 hu a3
   let p26:=fun hu=>k576 hu p22 p25
   let p27:=nn (fun hu=>k440 a0 p3 p15 hu)
   let p28:=fun hu=>k135 p27 hu
   let p29:=fun hu=>k139 p18 hu
   let p30:=nn (fun hu=>k64 p28 p29 hu)
   let p31:=fun hu=>k363 hu p30
   k40 p24 p26 p31
  have k608:c 1 = 1 → c 45 ≠ 0 → c 31 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k35 hu p0 a3)
   let p2:=fun hu=>k344 p1 hu
   let p3:=fun hu=>k139 a0 hu
   let p4:=nn (fun hu=>k64 a1 p3 hu)
   let p5:=fun hu=>k363 hu p4
   k40 p2 a2 p5
  have k609:c 23 ≠ 1 → c 38 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k607 hu a0 a1 a2
   let p1:=nn (fun hu=>k603 hu p0 a0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=nn (fun hu=>k61 p2 p0 hu)
   let p4:=fun hu=>k299 hu p3
   let p5:=nn (fun hu=>k51 hu a1 p4)
   let p6:=fun hu=>k306 hu p5
   let p7:=fun hu=>k574 hu
   let p8:=fun hu=>k135 p5 hu
   let p9:=fun hu=>k180 p1 hu
   let p10:=fun hu=>k605 hu a2
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k104 hu p11
   let p13:=fun hu=>k576 hu p12 p10
   let p14:=fun hu=>k608 hu p8 p13 p12
   let p15:=nn (fun hu=>k3 p7 p14 hu)
   let p16:=fun hu=>k205 p15 hu
   let p17:=nn (fun hu=>k37 p6 hu p16)
   let p18:=fun hu=>k95 p17 hu
   let p19:=fun hu=>k199 p3 hu
   let p20:=nn (fun hu=>k78 hu p18 p19)
   let p21:=fun hu=>k213 hu p20
   let p22:=fun hu=>k564 hu
   let p23:=fun hu=>k32 p1 hu
   let p24:=nn (fun hu=>k567 a0 p23 hu p10)
   let p25:=fun hu=>k354 hu p24
   let p26:=nn (fun hu=>k10 p22 hu p25)
   let p27:=fun hu=>k210 p26 hu
   let p28:=fun hu=>k599 hu
   let p29:=fun hu=>k289 hu p17
   let p30:=nn (fun hu=>k23 p28 p29 hu)
   let p31:=fun hu=>k244 p30 hu
   k69 p21 p27 p31
  have k610:c 38 = 0 → c 29 ≠ 2 → c 23 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k564 hu
   let p1:=fun hu=>k306 hu a0
   let p2:=nn (fun hu=>k37 p1 hu a1)
   let p3:=fun hu=>k95 p2 hu
   let p4:=fun hu=>k297 a0 hu
   let p5:=fun hu=>k317 a2 hu
   let p6:=nn (fun hu=>k61 p4 p5 hu)
   let p7:=fun hu=>k199 p6 hu
   let p8:=nn (fun hu=>k78 hu p3 p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=fun hu=>k599 hu
   let p11:=fun hu=>k289 hu p2
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k244 p12 hu
   let p14:=nn (fun hu=>k69 p9 hu p13)
   let p15:=fun hu=>k210 hu p14
   let p16:=fun hu=>k358 hu p8
   let p17:=fun hu=>k249 hu a2
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k354 hu p18
   k10 p0 p15 p19
  have k611:c 38 = 2 → c 43 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k299 a0 hu
   let p2:=nn (fun hu=>k61 hu a1 p1)
   let p3:=fun hu=>k291 p2 hu
   let p4:=fun hu=>k537 hu
   let p5:=nn (fun hu=>k81 p3 hu p4)
   let p6:=fun hu=>k332 hu p5
   let p7:=fun hu=>k143 hu a0
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k279 p8 hu
   let p10:=fun hu=>k600 hu
   let p11:=fun hu=>k190 hu p5
   let p12:=nn (fun hu=>k11 p10 p11 hu)
   let p13:=fun hu=>k155 p12 hu
   let p14:=nn (fun hu=>k22 p9 hu p13)
   let p15:=fun hu=>k178 p14 hu
   let p16:=fun hu=>k364 p8 hu
   let p17:=nn (fun hu=>k70 p16 a2 hu)
   let p18:=fun hu=>k338 hu p17
   k30 p0 p15 p18
  have k612:c 38 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k574 hu
   let p1:=nn (fun hu=>k609 hu a0 a1)
   let p2:=fun hu=>k317 p1 hu
   let p3:=fun hu=>k611 hu p2 a1
   let p4:=nn (fun hu=>k51 hu a0 p3)
   let p5:=fun hu=>k135 p4 hu
   let p6:=fun hu=>k601 hu
   let p7:=fun hu=>k124 hu p1
   let p8:=nn (fun hu=>k21 p6 p7 hu)
   let p9:=fun hu=>k158 p8 hu
   let p10:=fun hu=>k605 hu a1
   let p11:=fun hu=>k576 hu p9 p10
   let p12:=fun hu=>k608 hu p5 p11 p9
   let p13:=nn (fun hu=>k3 p0 p12 hu)
   let p14:=nn (fun hu=>k610 p4 hu p1)
   k205 p13 p14
  have k613:c 50 = 2 → c 0 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k600 hu
   let p1:=fun hu=>k366 hu a0
   let p2:=nn (fun hu=>k2 hu a1 p1)
   let p3:=fun hu=>k331 p2 hu
   let p4:=fun hu=>k537 hu
   let p5:=nn (fun hu=>k81 p3 hu p4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k279 p2 hu
   let p8:=fun hu=>k373 hu
   let p9:=fun hu=>k338 hu a0
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k22 p7 p11 hu)
   let p13:=fun hu=>k155 hu p12
   k11 p0 p6 p13
  have k614:c 27 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k574 hu
   let p1:=nn (fun hu=>k612 hu a1)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k613 hu p2
   let p4:=nn (fun hu=>k70 hu a1 p3)
   let p5:=fun hu=>k349 hu p4
   let p6:=fun hu=>k605 hu a1
   let p7:=fun hu=>k576 hu a0 p6
   let p8:=fun hu=>k608 hu p5 p7 a0
   let p9:=nn (fun hu=>k3 p0 p8 hu)
   let p10:=fun hu=>k136 p1 hu
   let p11:=nn (fun hu=>k64 p5 p10 hu)
   k140 p9 p11
  have k615:c 50 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k605 hu a0
   let p1:=nn (fun hu=>k614 hu a0)
   let p2:=fun hu=>k104 p1 hu
   let p3:=nn (fun hu=>k43 hu p0 p2)
   let p4:=fun hu=>k180 hu p3
   let p5:=nn (fun hu=>k612 hu a0)
   let p6:=fun hu=>k298 p5 hu
   let p7:=fun hu=>k601 hu
   let p8:=fun hu=>k158 hu p1
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k124 p9 hu
   k603 p4 p6 p10
  have k616:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k350 a0 hu
   k612 p0 p1
  have k617:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=fun hu=>k365 a0 hu
   k612 p0 p1
  have k618:c 27 = 2 → c 38 ≠ 2 → c 29 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k43 hu a3 p0)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k601 hu
   let p4:=fun hu=>k158 hu a0
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k124 p5 hu
   let p7:=nn (fun hu=>k603 p2 hu p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k51 hu p8 a1)
   let p10:=fun hu=>k306 hu p9
   let p11:=fun hu=>k198 p7 hu
   let p12:=nn (fun hu=>k31 p2 p6 hu)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k602 p11 hu p13 a2)
   let p15:=fun hu=>k96 hu p14
   k37 p10 a2 p15
  have k619:c 45 ≠ 0 → c 1 = 1 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 a1 hu
   let p1:=nn (fun hu=>k64 a0 p0 hu)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k204 a1 hu
   let p4:=fun hu=>k618 hu p2 p3 a2
   let p5:=fun hu=>k576 hu p4 a2
   k608 a1 a0 p5 p4
  have k620:c 1 = 1 → c 33 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k617 hu
   let p1:=nn (fun hu=>k615 hu)
   let p2:=nn (fun hu=>k619 hu a0 a1)
   let p3:=fun hu=>k65 p2 hu
   let p4:=nn (fun hu=>k587 p1 hu p3)
   let p5:=nn (fun hu=>k576 p4 hu a1)
   let p6:=fun hu=>k204 a0 hu
   let p7:=nn (fun hu=>k618 p5 hu p6 a1)
   let p8:=fun hu=>k143 hu p7
   let p9:=nn (fun hu=>k2 hu p0 p8)
   let p10:=fun hu=>k331 p9 hu
   let p11:=fun hu=>k601 hu
   let p12:=fun hu=>k158 hu p5
   let p13:=nn (fun hu=>k21 p11 hu p12)
   let p14:=fun hu=>k335 p13 hu
   let p15:=fun hu=>k536 a0 hu
   k81 p10 p14 p15
  have k621:c 33 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k615 hu)
   let p1:=fun hu=>k574 hu
   let p2:=fun hu=>k620 hu a0
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k247 p3 hu
   let p5:=fun hu=>k576 hu p4 a0
   let p6:=fun hu=>k140 p3 hu
   k587 p0 p5 p6
  have k622:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   k621 p0
  have k623:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k181 a0 hu
   k621 p0
  have k624:c 16 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k622 hu
   k24 p0 p1 a0
  have k625:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k113 a0 hu
   k624 p0
  have k626:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k617 hu
   let p1:=fun hu=>k143 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k331 p2 hu
   let p4:=fun hu=>k537 hu
   let p5:=nn (fun hu=>k81 p3 hu p4)
   let p6:=fun hu=>k292 hu p5
   let p7:=fun hu=>k623 hu
   let p8:=nn (fun hu=>k603 hu p6 p7)
   let p9:=fun hu=>k299 a0 hu
   let p10:=nn (fun hu=>k61 hu p6 p9)
   k316 p8 p10
  have k627:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=fun hu=>k625 hu
   let p2:=fun hu=>k307 hu a0
   let p3:=fun hu=>k623 hu
   k604 p0 p1 p2 p3
  have k628:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k627 hu
   let p1:=fun hu=>k626 hu
   k51 a0 p0 p1
  have k629:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k135 hu a0
   k628 p0
  have k630:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   k628 p0
  have k631:c 45 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k629 hu
   let p1:=fun hu=>k616 hu
   k64 p0 p1 a0
  have k632:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k140 a0 hu
   k631 p0
  have k633:c 1 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k632 hu
   k3 p0 a0 p1
  have k634:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k204 hu a0
   k633 p0
  have k635:c 29 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k630 hu
   let p1:=fun hu=>k634 hu
   k37 p0 p1 a0
  have k636:c 43 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k625 hu
   let p1:=fun hu=>k634 hu
   let p2:=fun hu=>k623 hu
   k604 a0 p0 p1 p2
  have k637:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k96 hu a0
   k635 p0
  have k638:c 56 = 1 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   k636 p0
  have k639:False :=
   let p0:=fun hu=>k638 hu
   let p1:=fun hu=>k637 hu
   let p2:=fun hu=>k625 hu
   let p3:=fun hu=>k634 hu
   k602 p0 p1 p2 p3
  exact k639
