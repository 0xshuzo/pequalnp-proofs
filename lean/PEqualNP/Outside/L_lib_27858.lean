import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27858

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

end PEqualNP.Outside.L_lib_27858

open PEqualNP.Outside.L_lib_27858 in
theorem PEqualNP.Outside.L_lib_27858 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 22), (0, 26), (0, 35), (0, 47), (0, 51), (0, 56), (1, 12), (1, 25), (1, 54), (2, 8), (2, 19), (2, 32), (2, 52), (3, 13), (3, 37), (4, 7), (4, 21), (4, 56), (4, 57), (5, 12), (5, 29), (5, 33), (5, 36), (6, 19), (6, 48), (6, 58), (7, 8), (7, 19), (7, 58), (8, 14), (8, 54), (8, 59), (9, 21), (9, 24), (9, 31), (9, 52), (10, 18), (10, 27), (10, 55), (10, 60), (11, 16), (11, 19), (11, 33), (12, 42), (12, 45), (12, 49), (13, 27), (13, 38), (13, 41), (13, 55), (14, 24), (14, 35), (14, 46), (14, 52), (15, 19), (15, 39), (15, 46), (15, 49), (16, 35), (16, 37), (16, 51), (17, 22), (17, 26), (17, 39), (17, 42), (17, 55), (17, 60), (18, 25), (18, 54), (19, 28), (19, 57), (20, 40), (20, 43), (20, 45), (20, 61), (21, 45), (21, 58), (22, 62), (22, 63), (23, 27), (23, 30), (23, 41), (23, 49), (24, 45), (24, 61), (25, 27), (25, 49), (25, 60), (26, 33), (26, 54), (28, 39), (28, 48), (29, 34), (29, 37), (29, 53), (30, 36), (30, 47), (30, 50), (31, 37), (31, 44), (31, 48), (31, 58), (32, 56), (32, 57), (32, 59), (33, 37), (33, 42), (34, 38), (34, 41), (34, 64), (35, 54), (36, 49), (36, 53), (36, 58), (37, 64), (38, 53), (38, 62), (39, 43), (39, 61), (40, 44), (40, 56), (40, 59), (41, 47), (42, 54), (43, 44), (43, 48), (44, 52), (45, 56), (46, 54), (46, 61), (47, 63), (47, 64), (50, 53), (50, 62), (50, 63), (51, 63), (51, 64), (52, 59), (54, 60), (55, 62), (59, 63)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 8) (col0 54) (col0 n)
  have h : ∀ e ∈ [(0, 22), (0, 26), (0, 35), (0, 47), (0, 51), (0, 56), (1, 12), (1, 25), (1, 54), (2, 8), (2, 19), (2, 32), (2, 52), (3, 13), (3, 37), (4, 7), (4, 21), (4, 56), (4, 57), (5, 12), (5, 29), (5, 33), (5, 36), (6, 19), (6, 48), (6, 58), (7, 8), (7, 19), (7, 58), (8, 14), (8, 54), (8, 59), (9, 21), (9, 24), (9, 31), (9, 52), (10, 18), (10, 27), (10, 55), (10, 60), (11, 16), (11, 19), (11, 33), (12, 42), (12, 45), (12, 49), (13, 27), (13, 38), (13, 41), (13, 55), (14, 24), (14, 35), (14, 46), (14, 52), (15, 19), (15, 39), (15, 46), (15, 49), (16, 35), (16, 37), (16, 51), (17, 22), (17, 26), (17, 39), (17, 42), (17, 55), (17, 60), (18, 25), (18, 54), (19, 28), (19, 57), (20, 40), (20, 43), (20, 45), (20, 61), (21, 45), (21, 58), (22, 62), (22, 63), (23, 27), (23, 30), (23, 41), (23, 49), (24, 45), (24, 61), (25, 27), (25, 49), (25, 60), (26, 33), (26, 54), (28, 39), (28, 48), (29, 34), (29, 37), (29, 53), (30, 36), (30, 47), (30, 50), (31, 37), (31, 44), (31, 48), (31, 58), (32, 56), (32, 57), (32, 59), (33, 37), (33, 42), (34, 38), (34, 41), (34, 64), (35, 54), (36, 49), (36, 53), (36, 58), (37, 64), (38, 53), (38, 62), (39, 43), (39, 61), (40, 44), (40, 56), (40, 59), (41, 47), (42, 54), (43, 44), (43, 48), (44, 52), (45, 56), (46, 54), (46, 61), (47, 63), (47, 64), (50, 53), (50, 62), (50, 63), (51, 63), (51, 64), (52, 59), (54, 60), (55, 62), (59, 63)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 8) (col0 54) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 8 = 0 := perm_left (col0 8) (col0 54)
  have cv0 : c 54 = 1 := perm_right (col0 8) (col0 54) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e126, h⟩ := peel h
  have ⟨e127, h⟩ := peel h
  have ⟨e128, h⟩ := peel h
  have ⟨e129, h⟩ := peel h
  have ⟨e130, h⟩ := peel h
  have ⟨e131, h⟩ := peel h
  have ⟨e132, h⟩ := peel h
  have ⟨e133, h⟩ := peel h
  have ⟨e134, h⟩ := peel h
  have ⟨e135, h⟩ := peel h
  have ⟨e136, h⟩ := peel h
  have ⟨e137, h⟩ := peel h
  have ⟨e138, h⟩ := peel h
  have ⟨e139, h⟩ := peel h
  have e140 := (peel h).1
  have k0 : c 8 ≠ 0 → False := fun h => h cu0
  have k1 : c 54 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k36 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k37 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k40 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k42 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k43 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k44 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k46 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k47 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k51 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k55 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k56 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k57 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k59 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k62 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k63 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k64 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k65 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k67 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k68 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k70 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k73 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k75 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k77 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k78 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k79 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k80 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k81 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k82 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k83 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k85 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k86 : c 47 = 0 → c 47 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k88 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k89 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k90 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k91 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k92 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k93 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k94 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k95 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k96 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k97 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k98 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k99 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k100 : c 53 = 0 → c 53 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k101 : c 53 = 0 → c 53 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k102 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k103 : c 55 = 0 → c 55 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k104 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k105 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k106 : c 56 = 1 → c 56 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k107 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k108 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k109 : c 58 = 0 → c 58 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k110 : c 58 = 1 → c 58 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k111 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k112 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k113 : c 61 ≠ 0 → c 61 ≠ 1 → c 61 ≠ 2 → False := fun h0 h1 h2 => fc (c 61) h0 h1 h2
  have k114 : c 62 ≠ 0 → c 62 ≠ 1 → c 62 ≠ 2 → False := fun h0 h1 h2 => fc (c 62) h0 h1 h2
  have k115 : c 62 = 1 → c 62 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k116 : c 63 ≠ 0 → c 63 ≠ 1 → c 63 ≠ 2 → False := fun h0 h1 h2 => fc (c 63) h0 h1 h2
  have k117 : c 64 ≠ 0 → c 64 ≠ 1 → c 64 ≠ 2 → False := fun h0 h1 h2 => fc (c 64) h0 h1 h2
  have k118 : c 64 = 0 → c 64 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k119 : c 64 = 0 → c 64 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k120 : c 0 = 0 → c 22 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k121 : c 0 = 1 → c 22 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k122 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k123 : c 0 = 0 → c 26 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k124 : c 0 = 2 → c 26 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k125 : c 0 = 0 → c 35 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k126 : c 0 = 1 → c 35 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k127 : c 0 = 2 → c 35 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k128 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k129 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k130 : c 0 = 2 → c 47 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k131 : c 0 = 0 → c 51 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k132 : c 0 = 1 → c 51 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k133 : c 0 = 2 → c 51 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k134 : c 0 = 1 → c 56 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k135 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k136 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k137 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k138 : c 1 = 0 → c 25 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k139 : c 1 = 2 → c 25 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k140 : c 1 = 1 → c 54 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k141 : c 2 = 0 → c 8 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k142 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k143 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k144 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k145 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k146 : c 2 = 1 → c 52 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k147 : c 2 = 2 → c 52 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k148 : c 4 = 1 → c 7 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k149 : c 4 = 2 → c 7 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k150 : c 4 = 0 → c 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k151 : c 4 = 1 → c 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k152 : c 4 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k153 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k154 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k155 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k156 : c 4 = 1 → c 57 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k157 : c 4 = 2 → c 57 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k158 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k159 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k160 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k161 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k162 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k163 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k164 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k165 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k166 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k167 : c 5 = 0 → c 36 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k168 : c 5 = 1 → c 36 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k169 : c 5 = 2 → c 36 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k170 : c 6 = 0 → c 19 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k171 : c 6 = 1 → c 19 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k172 : c 6 = 2 → c 19 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k173 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k174 : c 6 = 2 → c 48 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k175 : c 6 = 0 → c 58 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k176 : c 6 = 1 → c 58 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k177 : c 6 = 2 → c 58 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k178 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k179 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k180 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k181 : c 7 = 1 → c 58 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k182 : c 7 = 2 → c 58 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k183 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k184 : c 8 = 0 → c 59 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k185 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k186 : c 9 = 1 → c 21 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k187 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k188 : c 9 = 0 → c 24 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k189 : c 9 = 1 → c 24 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k190 : c 9 = 2 → c 24 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k191 : c 9 = 0 → c 31 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k192 : c 9 = 1 → c 31 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k193 : c 9 = 2 → c 31 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k194 : c 9 = 0 → c 52 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k195 : c 9 = 1 → c 52 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k196 : c 9 = 2 → c 52 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k197 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k198 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k199 : c 10 = 0 → c 27 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k200 : c 10 = 1 → c 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k201 : c 10 = 2 → c 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k202 : c 10 = 0 → c 55 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k203 : c 10 = 1 → c 55 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k204 : c 10 = 2 → c 55 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k205 : c 10 = 0 → c 60 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k206 : c 10 = 2 → c 60 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k207 : c 11 = 0 → c 16 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k208 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k209 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k210 : c 11 = 0 → c 33 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k211 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k212 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k213 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k214 : c 12 = 0 → c 45 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k215 : c 12 = 2 → c 45 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k216 : c 12 = 0 → c 49 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k217 : c 12 = 1 → c 49 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k218 : c 12 = 2 → c 49 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k219 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k220 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k221 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k222 : c 13 = 0 → c 38 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k223 : c 13 = 1 → c 38 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k224 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k225 : c 13 = 0 → c 41 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k226 : c 13 = 1 → c 41 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k227 : c 13 = 2 → c 41 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k228 : c 13 = 0 → c 55 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k229 : c 13 = 1 → c 55 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k230 : c 13 = 2 → c 55 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k231 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k232 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k233 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k234 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 14 = 1 → c 52 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k236 : c 14 = 2 → c 52 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k237 : c 15 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k238 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k239 : c 15 = 1 → c 39 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k240 : c 15 = 2 → c 39 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k241 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k242 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k243 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k244 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k245 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k246 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k247 : c 16 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k248 : c 16 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k249 : c 16 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k250 : c 16 = 0 → c 51 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k251 : c 16 = 1 → c 51 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k252 : c 16 = 2 → c 51 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k253 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k254 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k255 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k256 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k257 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k258 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k259 : c 17 = 0 → c 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k260 : c 17 = 1 → c 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k261 : c 17 = 2 → c 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k262 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k263 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k264 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k265 : c 17 = 0 → c 55 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k266 : c 17 = 1 → c 55 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k267 : c 17 = 2 → c 55 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k268 : c 17 = 0 → c 60 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k269 : c 17 = 2 → c 60 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k270 : c 18 = 0 → c 25 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k271 : c 18 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k272 : c 18 = 1 → c 54 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k273 : c 19 = 0 → c 28 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k274 : c 19 = 2 → c 28 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k275 : c 19 = 0 → c 57 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k276 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k277 : c 20 = 1 → c 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k278 : c 20 = 2 → c 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k279 : c 20 = 0 → c 43 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k280 : c 20 = 1 → c 43 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k281 : c 20 = 2 → c 43 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k282 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k283 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k284 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k285 : c 20 = 0 → c 61 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k286 : c 20 = 1 → c 61 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k287 : c 20 = 2 → c 61 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k288 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k289 : c 21 = 1 → c 45 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k290 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k291 : c 21 = 0 → c 58 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k292 : c 21 = 1 → c 58 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k293 : c 21 = 2 → c 58 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k294 : c 22 = 0 → c 62 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k295 : c 22 = 1 → c 62 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k296 : c 22 = 2 → c 62 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k297 : c 22 = 0 → c 63 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k298 : c 22 = 1 → c 63 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k299 : c 22 = 2 → c 63 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k300 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k301 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k302 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k303 : c 23 = 0 → c 30 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k304 : c 23 = 1 → c 30 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k305 : c 23 = 2 → c 30 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k306 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k307 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k308 : c 23 = 2 → c 41 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k309 : c 23 = 0 → c 49 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k310 : c 23 = 1 → c 49 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k311 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k312 : c 24 = 0 → c 45 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k313 : c 24 = 1 → c 45 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k314 : c 24 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k315 : c 24 = 0 → c 61 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k316 : c 24 = 1 → c 61 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k317 : c 24 = 2 → c 61 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k318 : c 25 = 0 → c 27 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k319 : c 25 = 1 → c 27 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k320 : c 25 = 2 → c 27 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k321 : c 25 = 0 → c 49 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k322 : c 25 = 1 → c 49 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k323 : c 25 = 2 → c 49 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k324 : c 25 = 0 → c 60 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k325 : c 25 = 2 → c 60 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k326 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k327 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k328 : c 26 = 1 → c 54 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k329 : c 28 = 0 → c 39 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k330 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k331 : c 28 = 2 → c 39 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k332 : c 28 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k333 : c 28 = 1 → c 48 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k334 : c 28 = 2 → c 48 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k335 : c 29 = 0 → c 34 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k336 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k337 : c 29 = 2 → c 34 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k338 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k339 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k340 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k341 : c 29 = 0 → c 53 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k342 : c 29 = 1 → c 53 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k343 : c 29 = 2 → c 53 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k344 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k345 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k346 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k347 : c 30 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k348 : c 30 = 1 → c 47 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k349 : c 30 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k350 : c 30 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k351 : c 30 = 1 → c 50 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k352 : c 30 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k353 : c 31 = 1 → c 37 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k354 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k355 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k356 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k357 : c 31 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k358 : c 31 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k359 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k360 : c 31 = 0 → c 58 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k361 : c 31 = 1 → c 58 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k362 : c 31 = 2 → c 58 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k363 : c 32 = 0 → c 56 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k364 : c 32 = 1 → c 57 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k365 : c 32 = 2 → c 57 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k366 : c 32 = 1 → c 59 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k367 : c 32 = 2 → c 59 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k368 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k369 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k370 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k371 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k372 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k373 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k374 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k375 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k376 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k377 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k378 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k379 : c 34 = 0 → c 64 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k380 : c 34 = 1 → c 64 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k381 : c 34 = 2 → c 64 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k382 : c 35 = 1 → c 54 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k383 : c 36 = 0 → c 49 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k384 : c 36 = 1 → c 49 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k385 : c 36 = 2 → c 49 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k386 : c 36 = 0 → c 53 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k387 : c 36 = 1 → c 53 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k388 : c 36 = 2 → c 53 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k389 : c 36 = 0 → c 58 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k390 : c 36 = 1 → c 58 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k391 : c 36 = 2 → c 58 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k392 : c 37 = 0 → c 64 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k393 : c 37 = 1 → c 64 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k394 : c 37 = 2 → c 64 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k395 : c 38 = 0 → c 53 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k396 : c 38 = 1 → c 53 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k397 : c 38 = 2 → c 53 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k398 : c 38 = 0 → c 62 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k399 : c 38 = 1 → c 62 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k400 : c 38 = 2 → c 62 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k401 : c 39 = 0 → c 43 = 0 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k402 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k403 : c 39 = 2 → c 43 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k404 : c 39 = 0 → c 61 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k405 : c 39 = 1 → c 61 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k406 : c 39 = 2 → c 61 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k407 : c 40 = 0 → c 44 = 0 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k408 : c 40 = 1 → c 44 = 1 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k409 : c 40 = 2 → c 44 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k410 : c 40 = 0 → c 56 = 0 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k411 : c 40 = 2 → c 56 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k412 : c 40 = 1 → c 59 = 1 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k413 : c 40 = 2 → c 59 = 2 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k414 : c 41 = 0 → c 47 = 0 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k415 : c 41 = 1 → c 47 = 1 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k416 : c 41 = 2 → c 47 = 2 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k417 : c 42 = 1 → c 54 = 1 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k418 : c 43 = 0 → c 44 = 0 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k419 : c 43 = 1 → c 44 = 1 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k420 : c 43 = 2 → c 44 = 2 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k421 : c 43 = 0 → c 48 = 0 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k422 : c 43 = 1 → c 48 = 1 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k423 : c 43 = 2 → c 48 = 2 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k424 : c 44 = 0 → c 52 = 0 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k425 : c 44 = 1 → c 52 = 1 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k426 : c 44 = 2 → c 52 = 2 → False := fun hu hv => e126 (hu.trans hv.symm)
  have k427 : c 45 = 0 → c 56 = 0 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k428 : c 45 = 1 → c 56 = 1 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k429 : c 45 = 2 → c 56 = 2 → False := fun hu hv => e127 (hu.trans hv.symm)
  have k430 : c 46 = 1 → c 54 = 1 → False := fun hu hv => e128 (hu.trans hv.symm)
  have k431 : c 46 = 0 → c 61 = 0 → False := fun hu hv => e129 (hu.trans hv.symm)
  have k432 : c 46 = 2 → c 61 = 2 → False := fun hu hv => e129 (hu.trans hv.symm)
  have k433 : c 47 = 0 → c 63 = 0 → False := fun hu hv => e130 (hu.trans hv.symm)
  have k434 : c 47 = 1 → c 63 = 1 → False := fun hu hv => e130 (hu.trans hv.symm)
  have k435 : c 47 = 2 → c 63 = 2 → False := fun hu hv => e130 (hu.trans hv.symm)
  have k436 : c 47 = 0 → c 64 = 0 → False := fun hu hv => e131 (hu.trans hv.symm)
  have k437 : c 47 = 1 → c 64 = 1 → False := fun hu hv => e131 (hu.trans hv.symm)
  have k438 : c 47 = 2 → c 64 = 2 → False := fun hu hv => e131 (hu.trans hv.symm)
  have k439 : c 50 = 0 → c 53 = 0 → False := fun hu hv => e132 (hu.trans hv.symm)
  have k440 : c 50 = 1 → c 53 = 1 → False := fun hu hv => e132 (hu.trans hv.symm)
  have k441 : c 50 = 2 → c 53 = 2 → False := fun hu hv => e132 (hu.trans hv.symm)
  have k442 : c 50 = 0 → c 62 = 0 → False := fun hu hv => e133 (hu.trans hv.symm)
  have k443 : c 50 = 1 → c 62 = 1 → False := fun hu hv => e133 (hu.trans hv.symm)
  have k444 : c 50 = 2 → c 62 = 2 → False := fun hu hv => e133 (hu.trans hv.symm)
  have k445 : c 50 = 0 → c 63 = 0 → False := fun hu hv => e134 (hu.trans hv.symm)
  have k446 : c 50 = 1 → c 63 = 1 → False := fun hu hv => e134 (hu.trans hv.symm)
  have k447 : c 50 = 2 → c 63 = 2 → False := fun hu hv => e134 (hu.trans hv.symm)
  have k448 : c 51 = 0 → c 63 = 0 → False := fun hu hv => e135 (hu.trans hv.symm)
  have k449 : c 51 = 1 → c 63 = 1 → False := fun hu hv => e135 (hu.trans hv.symm)
  have k450 : c 51 = 2 → c 63 = 2 → False := fun hu hv => e135 (hu.trans hv.symm)
  have k451 : c 51 = 0 → c 64 = 0 → False := fun hu hv => e136 (hu.trans hv.symm)
  have k452 : c 51 = 2 → c 64 = 2 → False := fun hu hv => e136 (hu.trans hv.symm)
  have k453 : c 52 = 1 → c 59 = 1 → False := fun hu hv => e137 (hu.trans hv.symm)
  have k454 : c 52 = 2 → c 59 = 2 → False := fun hu hv => e137 (hu.trans hv.symm)
  have k455 : c 54 = 1 → c 60 = 1 → False := fun hu hv => e138 (hu.trans hv.symm)
  have k456 : c 55 = 0 → c 62 = 0 → False := fun hu hv => e139 (hu.trans hv.symm)
  have k457 : c 55 = 1 → c 62 = 1 → False := fun hu hv => e139 (hu.trans hv.symm)
  have k458 : c 55 = 2 → c 62 = 2 → False := fun hu hv => e139 (hu.trans hv.symm)
  have k459 : c 59 = 1 → c 63 = 1 → False := fun hu hv => e140 (hu.trans hv.symm)
  have k460 : c 59 = 2 → c 63 = 2 → False := fun hu hv => e140 (hu.trans hv.symm)
  have k461:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 a0 p0
  have k462:c 2 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k141 a0 p0
  have k463:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k178 a0 p0
  have k464:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k183 p0 a0
  have k465:c 59 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k184 p0 a0
  have k466:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k272 a0 p0
  have k467:c 26 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k328 a0 p0
  have k468:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k382 a0 p0
  have k469:c 42 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k417 a0 p0
  have k470:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k430 a0 p0
  have k471:c 60 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k455 p0 a0
  have k472:c 45 = 0 → c 44 ≠ 1 → c 43 ≠ 0 → c 61 = 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu a0
   let p1:=fun hu=>k287 hu a3
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=nn (fun hu=>k79 a2 p3 hu)
   let p5:=fun hu=>k420 p4 hu
   let p6:=nn (fun hu=>k80 hu a1 p5)
   let p7:=fun hu=>k464 hu
   let p8:=fun hu=>k312 hu a0
   let p9:=fun hu=>k317 hu a3
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k231 hu p10
   let p12:=nn (fun hu=>k20 p7 p11 hu)
   let p13:=fun hu=>k236 p12 hu
   let p14:=nn (fun hu=>k97 hu a4 p13)
   k424 p6 p14
  have k473:c 52 = 2 → c 9 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k13 hu a1 p0)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k464 hu
   let p4:=fun hu=>k236 hu a0
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k231 p5 hu
   k39 p2 p6 a2
  have k474:c 48 = 0 → c 44 ≠ 0 → c 31 ≠ 2 → c 20 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu a0
   let p1:=nn (fun hu=>k54 p0 hu a2)
   let p2:=fun hu=>k355 p1 hu
   let p3:=nn (fun hu=>k80 a1 p2 hu)
   let p4:=fun hu=>k409 hu p3
   let p5:=nn (fun hu=>k76 hu a4 p4)
   let p6:=fun hu=>k276 hu p5
   let p7:=fun hu=>k421 hu a0
   let p8:=fun hu=>k420 hu p3
   let p9:=nn (fun hu=>k79 p7 hu p8)
   let p10:=fun hu=>k280 hu p9
   k29 p6 p10 a3
  have k475:c 39 = 1 → c 48 ≠ 0 → c 58 = 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k182 hu a2
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k179 p2 hu
   let p4:=fun hu=>k239 hu a0
   let p5:=nn (fun hu=>k21 a3 p4 hu)
   let p6:=fun hu=>k238 p5 hu
   let p7:=nn (fun hu=>k27 hu p3 p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k177 hu a2
   let p10:=nn (fun hu=>k11 p8 hu p9)
   let p11:=fun hu=>k173 p10 hu
   let p12:=fun hu=>k273 p7 hu
   let p13:=fun hu=>k330 hu a0
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k334 p14 hu
   k88 a1 p11 p15
  have k476:c 48 = 1 → c 28 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k177 hu a2
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k463 hu
   let p5:=fun hu=>k182 hu a2
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k179 p6 hu
   let p8:=fun hu=>k333 hu a0
   let p9:=nn (fun hu=>k45 a1 p8 hu)
   let p10:=fun hu=>k274 hu p9
   k27 p3 p7 p10
  have k477:c 44 ≠ 0 → c 58 = 2 → c 61 = 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu a1
   let p1:=fun hu=>k287 hu a2
   let p2:=fun hu=>k474 hu a0 p0 p1 a3
   let p3:=fun hu=>k470 hu
   let p4:=fun hu=>k432 hu a2
   let p5:=nn (fun hu=>k84 hu p3 p4)
   let p6:=fun hu=>k241 hu p5
   let p7:=fun hu=>k475 hu p2 a1 p6
   let p8:=fun hu=>k406 hu a2
   let p9:=nn (fun hu=>k72 hu p7 p8)
   let p10:=fun hu=>k401 p9 hu
   let p11:=fun hu=>k329 hu p9
   let p12:=fun hu=>k476 hu p11 a1
   let p13:=nn (fun hu=>k88 p2 p12 hu)
   let p14:=fun hu=>k423 hu p13
   let p15:=nn (fun hu=>k79 p10 hu p14)
   let p16:=fun hu=>k280 hu p15
   let p17:=nn (fun hu=>k29 hu p16 p1)
   let p18:=fun hu=>k276 p17 hu
   let p19:=fun hu=>k419 p15 hu
   let p20:=nn (fun hu=>k80 a0 p19 hu)
   let p21:=fun hu=>k409 hu p20
   k76 p18 a3 p21
  have k478:c 58 = 2 → c 61 = 2 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k412 hu a2
   let p1:=nn (fun hu=>k477 hu a0 a1 p0)
   let p2:=fun hu=>k424 p1 hu
   let p3:=fun hu=>k453 hu a2
   let p4:=nn (fun hu=>k97 p2 p3 hu)
   let p5:=fun hu=>k354 hu p1
   let p6:=fun hu=>k362 hu a0
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k192 hu p7
   let p9:=fun hu=>k317 hu a1
   k473 p4 p8 p9
  have k479:c 21 = 0 → c 4 ≠ 1 → c 58 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k108 p1 hu a2)
   let p3:=fun hu=>k181 hu p2
   let p4:=fun hu=>k150 hu a0
   let p5:=nn (fun hu=>k6 p4 a1 hu)
   let p6:=fun hu=>k149 p5 hu
   k12 p0 p3 p6
  have k480:c 4 ≠ 1 → c 21 ≠ 1 → c 56 ≠ 2 → c 45 ≠ 0 → c 58 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k479 hu a0 a4
   let p1:=nn (fun hu=>k30 p0 a1 hu)
   let p2:=fun hu=>k152 hu p1
   let p3:=nn (fun hu=>k6 hu a0 p2)
   let p4:=fun hu=>k153 p3 hu
   let p5:=fun hu=>k290 p1 hu
   let p6:=nn (fun hu=>k82 a3 hu p5)
   let p7:=fun hu=>k428 p6 hu
   k105 p4 p7 a2
  have k481:c 44 = 0 → c 61 = 2 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu
   let p1:=fun hu=>k424 a0 hu
   let p2:=fun hu=>k453 hu a2
   let p3:=nn (fun hu=>k97 p1 p2 hu)
   let p4:=fun hu=>k147 hu p3
   let p5:=nn (fun hu=>k5 p0 hu p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=fun hu=>k463 hu
   let p8:=fun hu=>k317 hu a1
   let p9:=nn (fun hu=>k473 p3 hu p8)
   let p10:=fun hu=>k186 p9 hu
   let p11:=fun hu=>k407 hu a0
   let p12:=fun hu=>k412 hu a2
   let p13:=nn (fun hu=>k76 p11 p12 hu)
   let p14:=fun hu=>k411 p13 hu
   let p15:=fun hu=>k81 a0 hu
   let p16:=fun hu=>k418 hu a0
   let p17:=fun hu=>k472 hu p15 p16 a1 p2
   let p18:=fun hu=>k478 hu a1 a2
   let p19:=nn (fun hu=>k480 hu p10 p14 p17 p18)
   let p20:=fun hu=>k148 p19 hu
   let p21:=nn (fun hu=>k12 p7 p20 hu)
   let p22:=fun hu=>k180 p21 hu
   let p23:=nn (fun hu=>k27 hu p6 p22)
   let p24:=fun hu=>k275 p23 hu
   let p25:=fun hu=>k156 p19 hu
   let p26:=fun hu=>k154 p19 hu
   let p27:=nn (fun hu=>k105 hu p26 p14)
   let p28:=fun hu=>k363 hu p27
   let p29:=fun hu=>k366 hu a2
   let p30:=nn (fun hu=>k55 p28 p29 hu)
   let p31:=fun hu=>k365 p30 hu
   k107 p24 p25 p31
  have k482:c 40 = 0 → c 45 ≠ 0 → c 56 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu a0
   let p1:=nn (fun hu=>k29 p0 hu a3)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k410 a0 hu
   let p4:=nn (fun hu=>k105 p3 a2 hu)
   let p5:=fun hu=>k429 hu p4
   k82 a1 p2 p5
  have k483:c 32 = 2 → c 4 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k156 a1 hu
   let p1:=fun hu=>k365 a0 hu
   let p2:=nn (fun hu=>k107 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k462 hu
   let p5:=fun hu=>k145 hu a0
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k142 p6 hu
   let p8:=fun hu=>k463 hu
   let p9:=fun hu=>k148 a1 hu
   let p10:=nn (fun hu=>k12 p8 p9 hu)
   let p11:=fun hu=>k180 p10 hu
   k27 p3 p7 p11
  have k484:c 45 = 0 → c 21 ≠ 1 → c 24 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a0
   let p1:=nn (fun hu=>k39 p0 hu a2)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k288 hu a0
   let p4:=nn (fun hu=>k30 p3 a1 hu)
   let p5:=fun hu=>k187 hu p4
   let p6:=nn (fun hu=>k13 hu p2 p5)
   let p7:=fun hu=>k473 hu p2 a2
   let p8:=nn (fun hu=>k97 hu a3 p7)
   k194 p6 p8
  have k485:c 56 ≠ 1 → c 21 ≠ 1 → c 61 = 2 → c 59 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu a3
   let p1:=fun hu=>k317 hu a2
   let p2:=fun hu=>k453 hu a3
   let p3:=fun hu=>k484 hu a1 p1 p2
   let p4:=fun hu=>k287 hu a2
   let p5:=fun hu=>k482 hu p3 a0 p4
   let p6:=fun hu=>k412 hu a3
   let p7:=nn (fun hu=>k76 p5 p6 hu)
   let p8:=fun hu=>k411 p7 hu
   let p9:=fun hu=>k478 hu a2 a3
   let p10:=nn (fun hu=>k480 hu a1 p8 p3 p9)
   let p11:=fun hu=>k483 hu p10
   let p12:=nn (fun hu=>k55 hu p0 p11)
   let p13:=nn (fun hu=>k105 hu a0 p8)
   k363 p12 p13
  have k486:c 21 ≠ 1 → c 61 = 2 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k485 hu a0 a1 a2)
   let p1:=fun hu=>k154 hu p0
   let p2:=fun hu=>k106 p0 hu
   let p3:=fun hu=>k317 hu a1
   let p4:=fun hu=>k453 hu a2
   let p5:=fun hu=>k484 hu a0 p3 p4
   let p6:=fun hu=>k478 hu a1 a2
   k480 p1 a0 p2 p5 p6
  have k487:c 61 = 2 → c 59 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k412 hu a1
   let p1:=fun hu=>k481 hu a0 a1
   let p2:=nn (fun hu=>k486 hu a0 a1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k478 hu a0 a1
   let p5:=nn (fun hu=>k108 hu p3 p4)
   let p6:=fun hu=>k360 hu p5
   let p7:=fun hu=>k453 hu a1
   let p8:=fun hu=>k186 hu p2
   let p9:=fun hu=>k317 hu a0
   let p10:=fun hu=>k473 hu p8 p9
   let p11:=nn (fun hu=>k97 hu p7 p10)
   let p12:=fun hu=>k194 hu p11
   let p13:=nn (fun hu=>k13 p12 p8 hu)
   let p14:=fun hu=>k193 p13 hu
   let p15:=nn (fun hu=>k54 p6 hu p14)
   let p16:=fun hu=>k355 p15 hu
   let p17:=nn (fun hu=>k80 p1 p16 hu)
   let p18:=fun hu=>k409 hu p17
   let p19:=nn (fun hu=>k76 hu p0 p18)
   let p20:=fun hu=>k276 hu p19
   let p21:=fun hu=>k287 hu a0
   let p22:=nn (fun hu=>k29 p20 hu p21)
   let p23:=fun hu=>k280 p22 hu
   let p24:=fun hu=>k420 hu p17
   let p25:=nn (fun hu=>k79 hu p23 p24)
   let p26:=fun hu=>k401 hu p25
   let p27:=fun hu=>k406 hu a0
   let p28:=nn (fun hu=>k72 p26 hu p27)
   let p29:=fun hu=>k330 hu p28
   let p30:=fun hu=>k474 hu p1 p14 p21 p0
   let p31:=fun hu=>k358 p15 hu
   let p32:=nn (fun hu=>k88 p30 p31 hu)
   let p33:=fun hu=>k334 hu p32
   let p34:=nn (fun hu=>k45 hu p29 p33)
   let p35:=fun hu=>k273 hu p34
   let p36:=fun hu=>k175 hu p5
   let p37:=fun hu=>k174 hu p32
   let p38:=nn (fun hu=>k11 p36 hu p37)
   let p39:=fun hu=>k171 p38 hu
   let p40:=fun hu=>k470 hu
   let p41:=fun hu=>k432 hu a0
   let p42:=nn (fun hu=>k84 hu p40 p41)
   let p43:=fun hu=>k241 hu p42
   let p44:=fun hu=>k239 hu p28
   let p45:=nn (fun hu=>k21 p43 p44 hu)
   let p46:=fun hu=>k238 p45 hu
   k27 p35 p39 p46
  have k488:c 61 = 0 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k315 hu a0
   let p2:=nn (fun hu=>k39 p1 hu a1)
   let p3:=fun hu=>k231 hu p2
   let p4:=fun hu=>k431 hu a0
   let p5:=fun hu=>k470 hu
   let p6:=nn (fun hu=>k84 p4 p5 hu)
   let p7:=fun hu=>k234 hu p6
   k20 p0 p3 p7
  have k489:c 24 ≠ 2 → c 31 ≠ 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k488 hu a0
   let p1:=fun hu=>k487 hu a3
   let p2:=nn (fun hu=>k113 p0 hu p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=fun hu=>k316 hu p2
   let p5:=nn (fun hu=>k39 hu p4 a0)
   let p6:=fun hu=>k312 p5 hu
   let p7:=fun hu=>k289 a2 hu
   let p8:=nn (fun hu=>k82 p6 p7 hu)
   let p9:=fun hu=>k284 hu p8
   let p10:=nn (fun hu=>k29 hu p3 p9)
   let p11:=fun hu=>k276 p10 hu
   let p12:=fun hu=>k412 hu a3
   let p13:=fun hu=>k453 hu a3
   let p14:=fun hu=>k186 hu a2
   let p15:=fun hu=>k473 hu p14 a0
   let p16:=nn (fun hu=>k97 hu p13 p15)
   let p17:=fun hu=>k424 hu p16
   let p18:=fun hu=>k194 hu p16
   let p19:=nn (fun hu=>k13 p18 p14 hu)
   let p20:=fun hu=>k193 p19 hu
   let p21:=nn (fun hu=>k54 a1 hu p20)
   let p22:=fun hu=>k355 p21 hu
   let p23:=nn (fun hu=>k80 p17 p22 hu)
   let p24:=fun hu=>k409 hu p23
   k76 p11 p12 p24
  have k490:c 61 = 1 → c 19 ≠ 1 → c 44 ≠ 2 → c 20 ≠ 0 → c 31 ≠ 0 → c 6 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k286 hu a0
   let p1:=nn (fun hu=>k29 a3 p0 hu)
   let p2:=fun hu=>k278 p1 hu
   let p3:=nn (fun hu=>k76 hu a6 p2)
   let p4:=fun hu=>k407 p3 hu
   let p5:=nn (fun hu=>k80 p4 hu a2)
   let p6:=fun hu=>k419 hu p5
   let p7:=fun hu=>k281 p1 hu
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k421 p8 hu
   let p10:=fun hu=>k355 hu p5
   let p11:=nn (fun hu=>k54 a4 p10 hu)
   let p12:=fun hu=>k359 p11 hu
   let p13:=nn (fun hu=>k88 p9 hu p12)
   let p14:=fun hu=>k333 hu p13
   let p15:=fun hu=>k401 hu p8
   let p16:=fun hu=>k405 hu a0
   let p17:=nn (fun hu=>k72 p15 p16 hu)
   let p18:=fun hu=>k331 hu p17
   let p19:=nn (fun hu=>k45 hu p14 p18)
   let p20:=fun hu=>k273 hu p19
   let p21:=fun hu=>k173 hu p13
   let p22:=nn (fun hu=>k11 a5 p21 hu)
   let p23:=fun hu=>k172 p22 hu
   k27 p20 a1 p23
  have k491:c 48 = 1 → c 15 ≠ 2 → c 39 ≠ 0 → c 19 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k11 a4 p0 hu)
   let p2:=fun hu=>k172 p1 hu
   let p3:=nn (fun hu=>k27 hu a3 p2)
   let p4:=fun hu=>k237 hu p3
   let p5:=nn (fun hu=>k21 p4 hu a1)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k273 p3 hu
   let p8:=fun hu=>k333 hu a0
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k331 p9 hu
   k72 a2 p6 p10
  have k492:c 44 = 1 → c 48 ≠ 1 → c 15 ≠ 2 → c 39 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k355 hu a0
   let p1:=nn (fun hu=>k54 a5 p0 hu)
   let p2:=fun hu=>k359 p1 hu
   let p3:=nn (fun hu=>k88 hu a1 p2)
   let p4:=fun hu=>k421 hu p3
   let p5:=fun hu=>k419 hu a0
   let p6:=nn (fun hu=>k79 p4 p5 hu)
   let p7:=fun hu=>k403 hu p6
   let p8:=nn (fun hu=>k72 a3 hu p7)
   let p9:=fun hu=>k239 hu p8
   let p10:=nn (fun hu=>k21 hu p9 a2)
   let p11:=fun hu=>k237 p10 hu
   let p12:=fun hu=>k332 hu p3
   let p13:=fun hu=>k330 hu p8
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k274 hu p14
   k27 p11 a4 p15
  have k493:c 58 = 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu
   let p1:=fun hu=>k186 hu a1
   let p2:=fun hu=>k360 hu a0
   let p3:=nn (fun hu=>k489 hu p2 a1 a2)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k13 hu p1 p4)
   let p6:=fun hu=>k194 p5 hu
   let p7:=fun hu=>k453 hu a2
   let p8:=nn (fun hu=>k97 p6 p7 hu)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k5 p0 hu p9)
   let p11:=fun hu=>k142 p10 hu
   let p12:=fun hu=>k426 hu p8
   let p13:=fun hu=>k289 a1 hu
   let p14:=fun hu=>k314 p3 hu
   let p15:=nn (fun hu=>k82 hu p13 p14)
   let p16:=fun hu=>k282 hu p15
   let p17:=fun hu=>k175 hu a0
   let p18:=fun hu=>k412 hu a2
   let p19:=fun hu=>k490 hu p11 p12 p16 p2 p17 p18
   let p20:=fun hu=>k487 hu a2
   let p21:=nn (fun hu=>k113 hu p19 p20)
   let p22:=fun hu=>k404 hu p21
   let p23:=fun hu=>k431 hu p21
   let p24:=fun hu=>k470 hu
   let p25:=nn (fun hu=>k84 p23 p24 hu)
   let p26:=fun hu=>k242 hu p25
   let p27:=fun hu=>k491 hu p26 p22 p11 p17
   let p28:=fun hu=>k492 hu p27 p26 p22 p11 p2
   let p29:=nn (fun hu=>k80 hu p28 p12)
   let p30:=fun hu=>k418 hu p29
   let p31:=fun hu=>k407 hu p29
   let p32:=nn (fun hu=>k76 p31 p18 hu)
   let p33:=fun hu=>k278 hu p32
   let p34:=nn (fun hu=>k29 p16 hu p33)
   let p35:=fun hu=>k280 p34 hu
   let p36:=nn (fun hu=>k79 p30 p35 hu)
   let p37:=fun hu=>k403 hu p36
   let p38:=nn (fun hu=>k72 p22 hu p37)
   let p39:=fun hu=>k239 hu p38
   let p40:=nn (fun hu=>k21 hu p39 p26)
   let p41:=fun hu=>k237 p40 hu
   let p42:=fun hu=>k423 p36 hu
   let p43:=nn (fun hu=>k88 hu p27 p42)
   let p44:=fun hu=>k332 hu p43
   let p45:=fun hu=>k330 hu p38
   let p46:=nn (fun hu=>k45 p44 p45 hu)
   let p47:=fun hu=>k274 hu p46
   k27 p41 p11 p47
  have k494:c 48 = 0 → c 19 = 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k28 a1 hu
   let p1:=fun hu=>k186 hu a2
   let p2:=fun hu=>k357 hu a0
   let p3:=nn (fun hu=>k489 hu p2 a2 a3)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k13 hu p1 p4)
   let p6:=fun hu=>k194 p5 hu
   let p7:=fun hu=>k453 hu a3
   let p8:=nn (fun hu=>k97 p6 p7 hu)
   let p9:=fun hu=>k426 hu p8
   let p10:=fun hu=>k289 a2 hu
   let p11:=fun hu=>k314 p3 hu
   let p12:=nn (fun hu=>k82 hu p10 p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k170 hu a1
   let p15:=fun hu=>k412 hu a3
   let p16:=fun hu=>k490 hu p0 p9 p13 p2 p14 p15
   let p17:=fun hu=>k487 hu a3
   let p18:=nn (fun hu=>k113 hu p16 p17)
   let p19:=fun hu=>k404 hu p18
   let p20:=fun hu=>k237 hu a1
   let p21:=fun hu=>k431 hu p18
   let p22:=fun hu=>k470 hu
   let p23:=nn (fun hu=>k84 p21 p22 hu)
   let p24:=fun hu=>k242 hu p23
   let p25:=nn (fun hu=>k21 p20 hu p24)
   let p26:=fun hu=>k239 p25 hu
   let p27:=nn (fun hu=>k72 p19 p26 hu)
   let p28:=fun hu=>k421 hu a0
   let p29:=fun hu=>k493 hu a2 a3
   let p30:=fun hu=>k292 a2 hu
   let p31:=nn (fun hu=>k108 p29 p30 hu)
   let p32:=fun hu=>k362 hu p31
   let p33:=nn (fun hu=>k54 p2 hu p32)
   let p34:=fun hu=>k355 p33 hu
   let p35:=nn (fun hu=>k80 hu p34 p9)
   let p36:=fun hu=>k407 hu p35
   let p37:=nn (fun hu=>k76 p36 p15 hu)
   let p38:=fun hu=>k278 hu p37
   let p39:=nn (fun hu=>k29 p13 hu p38)
   let p40:=fun hu=>k280 p39 hu
   let p41:=nn (fun hu=>k79 p28 p40 hu)
   k403 p27 p41
  have k495:c 61 = 0 → c 39 ≠ 0 → c 19 = 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k273 a2 hu
   let p2:=fun hu=>k493 hu a3 a4
   let p3:=fun hu=>k292 a3 hu
   let p4:=nn (fun hu=>k108 p2 p3 hu)
   let p5:=fun hu=>k476 hu p1 p4
   let p6:=fun hu=>k431 hu a0
   let p7:=fun hu=>k470 hu
   let p8:=nn (fun hu=>k84 p6 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=fun hu=>k28 a2 hu
   let p11:=fun hu=>k186 hu a3
   let p12:=nn (fun hu=>k488 a0 hu)
   let p13:=fun hu=>k190 hu p12
   let p14:=nn (fun hu=>k13 hu p11 p13)
   let p15:=fun hu=>k191 p14 hu
   let p16:=fun hu=>k492 hu p5 p9 a1 p10 p15
   let p17:=fun hu=>k194 p14 hu
   let p18:=fun hu=>k453 hu a4
   let p19:=nn (fun hu=>k97 p17 p18 hu)
   let p20:=fun hu=>k426 hu p19
   let p21:=nn (fun hu=>k80 hu p16 p20)
   let p22:=fun hu=>k418 hu p21
   let p23:=fun hu=>k494 hu a2 a3 a4
   let p24:=fun hu=>k237 hu a2
   let p25:=fun hu=>k475 hu p23 p4 p24
   let p26:=nn (fun hu=>k72 a1 p25 hu)
   let p27:=fun hu=>k403 p26 hu
   let p28:=nn (fun hu=>k79 p22 hu p27)
   let p29:=fun hu=>k280 hu p28
   let p30:=fun hu=>k407 hu p21
   let p31:=fun hu=>k412 hu a4
   let p32:=nn (fun hu=>k76 p30 p31 hu)
   let p33:=fun hu=>k278 hu p32
   k29 p0 p29 p33
  have k496:c 44 = 0 → c 61 = 1 → c 6 ≠ 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 hu a1
   let p1:=fun hu=>k407 hu a0
   let p2:=fun hu=>k412 hu a4
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k278 hu p3
   let p5:=nn (fun hu=>k29 hu p0 p4)
   let p6:=fun hu=>k289 a3 hu
   let p7:=fun hu=>k354 hu a0
   let p8:=nn (fun hu=>k489 hu p7 a3 a4)
   let p9:=fun hu=>k314 p8 hu
   let p10:=nn (fun hu=>k82 hu p6 p9)
   k282 p5 p10
  have k497:c 44 = 2 → c 61 = 1 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a1
   let p1:=fun hu=>k453 hu a3
   let p2:=fun hu=>k426 a0 hu
   let p3:=nn (fun hu=>k97 hu p1 p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=fun hu=>k186 hu a2
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k190 p6 hu
   let p8:=nn (fun hu=>k39 hu p0 p7)
   let p9:=fun hu=>k289 a2 hu
   let p10:=fun hu=>k412 hu a3
   let p11:=fun hu=>k409 hu a0
   let p12:=nn (fun hu=>k76 hu p10 p11)
   let p13:=fun hu=>k276 hu p12
   let p14:=fun hu=>k286 hu a1
   let p15:=nn (fun hu=>k29 p13 p14 hu)
   let p16:=fun hu=>k284 p15 hu
   let p17:=nn (fun hu=>k82 hu p9 p16)
   k312 p8 p17
  have k498:c 39 ≠ 0 → c 19 = 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k495 hu a0 a1 a2 a3
   let p1:=fun hu=>k487 hu a3
   let p2:=nn (fun hu=>k113 p0 hu p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k170 hu a1
   let p5:=fun hu=>k496 hu p2 p4 a2 a3
   let p6:=fun hu=>k497 hu p2 a2 a3
   let p7:=nn (fun hu=>k80 p5 hu p6)
   let p8:=fun hu=>k273 a1 hu
   let p9:=fun hu=>k493 hu a2 a3
   let p10:=fun hu=>k292 a2 hu
   let p11:=nn (fun hu=>k108 p9 p10 hu)
   let p12:=fun hu=>k476 hu p8 p11
   let p13:=fun hu=>k405 hu p2
   let p14:=nn (fun hu=>k72 a0 p13 hu)
   let p15:=fun hu=>k240 hu p14
   let p16:=fun hu=>k28 a1 hu
   let p17:=nn (fun hu=>k492 p7 p12 p15 a0 p16 hu)
   let p18:=fun hu=>k191 hu p17
   let p19:=fun hu=>k186 hu a2
   let p20:=nn (fun hu=>k13 p18 p19 hu)
   let p21:=fun hu=>k190 p20 hu
   let p22:=nn (fun hu=>k39 hu p3 p21)
   let p23:=fun hu=>k289 a2 hu
   let p24:=fun hu=>k419 hu p7
   let p25:=fun hu=>k403 p14 hu
   let p26:=nn (fun hu=>k79 hu p24 p25)
   let p27:=fun hu=>k279 hu p26
   let p28:=fun hu=>k286 hu p2
   let p29:=nn (fun hu=>k29 p27 p28 hu)
   let p30:=fun hu=>k284 p29 hu
   let p31:=nn (fun hu=>k82 hu p23 p30)
   k312 p22 p31
  have k499:c 19 = 0 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k498 hu a0 a1 a2)
   let p1:=fun hu=>k401 p0 hu
   let p2:=fun hu=>k494 hu a0 a1 a2
   let p3:=fun hu=>k273 a0 hu
   let p4:=fun hu=>k493 hu a1 a2
   let p5:=fun hu=>k292 a1 hu
   let p6:=nn (fun hu=>k108 p4 p5 hu)
   let p7:=fun hu=>k476 hu p3 p6
   let p8:=nn (fun hu=>k88 p2 p7 hu)
   let p9:=fun hu=>k423 hu p8
   let p10:=nn (fun hu=>k79 p1 hu p9)
   let p11:=fun hu=>k404 p0 hu
   let p12:=fun hu=>k487 hu a2
   let p13:=nn (fun hu=>k113 p11 hu p12)
   let p14:=fun hu=>k170 hu a0
   let p15:=fun hu=>k496 hu p13 p14 a1 a2
   let p16:=fun hu=>k497 hu p13 a1 a2
   let p17:=nn (fun hu=>k80 p15 hu p16)
   k419 p10 p17
  have k500:c 44 = 1 → c 61 = 1 → c 58 = 2 → c 45 ≠ 1 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 hu a0
   let p1:=fun hu=>k362 hu a2
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k357 p2 hu
   let p4:=fun hu=>k286 hu a1
   let p5:=fun hu=>k316 hu a1
   let p6:=fun hu=>k191 hu p2
   let p7:=nn (fun hu=>k13 p6 a4 hu)
   let p8:=fun hu=>k190 p7 hu
   let p9:=nn (fun hu=>k39 hu p5 p8)
   let p10:=fun hu=>k312 p9 hu
   let p11:=nn (fun hu=>k82 p10 a3 hu)
   let p12:=fun hu=>k284 hu p11
   let p13:=nn (fun hu=>k29 hu p4 p12)
   let p14:=fun hu=>k279 p13 hu
   let p15:=fun hu=>k419 hu a0
   let p16:=nn (fun hu=>k79 p14 p15 hu)
   let p17:=fun hu=>k423 p16 hu
   let p18:=nn (fun hu=>k88 p3 hu p17)
   let p19:=fun hu=>k405 hu a1
   let p20:=fun hu=>k403 hu p16
   let p21:=nn (fun hu=>k72 hu p19 p20)
   let p22:=fun hu=>k329 hu p21
   k476 p18 p22 a2
  have k501:c 61 = 1 → c 21 = 1 → c 59 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k286 hu a0
   let p1:=fun hu=>k493 hu a1 a2
   let p2:=fun hu=>k292 a1 hu
   let p3:=nn (fun hu=>k108 p1 p2 hu)
   let p4:=fun hu=>k289 a1 hu
   let p5:=fun hu=>k186 hu a1
   let p6:=fun hu=>k500 hu a0 p3 p4 p5
   let p7:=fun hu=>k497 hu a0 a1 a2
   let p8:=nn (fun hu=>k80 hu p6 p7)
   let p9:=fun hu=>k407 hu p8
   let p10:=fun hu=>k412 hu a2
   let p11:=nn (fun hu=>k76 p9 p10 hu)
   let p12:=fun hu=>k278 hu p11
   let p13:=nn (fun hu=>k29 hu p0 p12)
   let p14:=fun hu=>k354 hu p8
   let p15:=nn (fun hu=>k489 hu p14 a1 a2)
   let p16:=fun hu=>k314 p15 hu
   let p17:=nn (fun hu=>k82 hu p4 p16)
   k282 p13 p17
  have k502:c 21 = 1 → c 59 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k186 hu a0
   let p1:=fun hu=>k501 hu a0 a1
   let p2:=fun hu=>k487 hu a1
   let p3:=nn (fun hu=>k113 hu p1 p2)
   let p4:=nn (fun hu=>k488 p3 hu)
   let p5:=fun hu=>k190 hu p4
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k191 p6 hu
   let p8:=fun hu=>k493 hu a0 a1
   let p9:=fun hu=>k292 a0 hu
   let p10:=nn (fun hu=>k108 p8 p9 hu)
   let p11:=fun hu=>k362 hu p10
   let p12:=nn (fun hu=>k54 p7 hu p11)
   let p13:=fun hu=>k358 p12 hu
   let p14:=fun hu=>k355 p12 hu
   let p15:=fun hu=>k194 p6 hu
   let p16:=fun hu=>k453 hu a1
   let p17:=nn (fun hu=>k97 p15 p16 hu)
   let p18:=fun hu=>k426 hu p17
   let p19:=nn (fun hu=>k80 hu p14 p18)
   let p20:=fun hu=>k418 hu p19
   let p21:=fun hu=>k285 hu p3
   let p22:=fun hu=>k407 hu p19
   let p23:=fun hu=>k412 hu a1
   let p24:=nn (fun hu=>k76 p22 p23 hu)
   let p25:=fun hu=>k278 hu p24
   let p26:=nn (fun hu=>k29 p21 hu p25)
   let p27:=fun hu=>k280 p26 hu
   let p28:=nn (fun hu=>k79 p20 p27 hu)
   let p29:=fun hu=>k423 p28 hu
   let p30:=nn (fun hu=>k88 hu p13 p29)
   let p31:=fun hu=>k332 hu p30
   let p32:=fun hu=>k404 hu p3
   let p33:=fun hu=>k403 hu p28
   let p34:=nn (fun hu=>k72 p32 hu p33)
   let p35:=fun hu=>k330 hu p34
   let p36:=fun hu=>k499 hu a0 a1
   let p37:=fun hu=>k463 hu
   let p38:=fun hu=>k182 hu p10
   let p39:=nn (fun hu=>k12 p37 hu p38)
   let p40:=fun hu=>k179 p39 hu
   let p41:=nn (fun hu=>k27 p36 p40 hu)
   let p42:=fun hu=>k274 p41 hu
   k45 p31 p35 p42
  have k503:c 49 = 2 → c 27 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → c 33 ≠ 0 → c 25 ≠ 0 → c 12 ≠ 0 → c 38 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k41 a5 hu p0)
   let p2:=fun hu=>k319 p1 hu
   let p3:=nn (fun hu=>k43 hu p2 a1)
   let p4:=fun hu=>k300 hu p3
   let p5:=fun hu=>k311 hu a0
   let p6:=nn (fun hu=>k35 p4 hu p5)
   let p7:=fun hu=>k307 p6 hu
   let p8:=fun hu=>k219 hu p3
   let p9:=nn (fun hu=>k19 p8 a2 hu)
   let p10:=fun hu=>k227 p9 hu
   let p11:=nn (fun hu=>k77 hu p7 p10)
   let p12:=fun hu=>k376 hu p11
   let p13:=fun hu=>k381 hu a8
   let p14:=nn (fun hu=>k58 p12 hu p13)
   let p15:=fun hu=>k336 hu p14
   let p16:=fun hu=>k374 p14 hu
   let p17:=nn (fun hu=>k69 hu p16 a7)
   let p18:=fun hu=>k395 p17 hu
   let p19:=fun hu=>k385 hu a0
   let p20:=nn (fun hu=>k62 a3 hu p19)
   let p21:=fun hu=>k387 p20 hu
   let p22:=nn (fun hu=>k99 p18 p21 hu)
   let p23:=fun hu=>k343 hu p22
   let p24:=nn (fun hu=>k46 hu p15 p23)
   let p25:=fun hu=>k338 p24 hu
   let p26:=fun hu=>k394 hu a8
   let p27:=nn (fun hu=>k66 p25 hu p26)
   let p28:=fun hu=>k369 hu p27
   let p29:=fun hu=>k161 hu p24
   let p30:=fun hu=>k218 hu a0
   let p31:=nn (fun hu=>k16 a6 hu p30)
   let p32:=fun hu=>k159 hu p31
   let p33:=nn (fun hu=>k7 p29 p32 hu)
   let p34:=fun hu=>k166 p33 hu
   k56 a4 p28 p34
  have k504:c 41 = 0 → c 36 = 2 → c 38 ≠ 2 → c 50 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k414 a0 hu
   let p1:=fun hu=>k438 hu a4
   let p2:=nn (fun hu=>k85 p0 hu p1)
   let p3:=fun hu=>k348 hu p2
   let p4:=fun hu=>k346 hu a1
   let p5:=nn (fun hu=>k50 hu p3 p4)
   let p6:=fun hu=>k350 p5 hu
   let p7:=nn (fun hu=>k93 p6 hu a3)
   let p8:=fun hu=>k376 hu a0
   let p9:=fun hu=>k381 hu a4
   let p10:=nn (fun hu=>k58 p8 hu p9)
   let p11:=fun hu=>k374 p10 hu
   let p12:=nn (fun hu=>k69 hu p11 a2)
   let p13:=fun hu=>k395 p12 hu
   let p14:=fun hu=>k388 a1 hu
   let p15:=nn (fun hu=>k99 p13 hu p14)
   k440 p7 p15
  have k505:c 41 = 1 → c 36 = 2 → c 38 ≠ 2 → c 50 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k415 a0 hu
   let p1:=fun hu=>k438 hu a4
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k347 hu p2
   let p4:=fun hu=>k346 hu a1
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k351 p5 hu
   let p7:=nn (fun hu=>k93 hu p6 a3)
   let p8:=fun hu=>k377 hu a0
   let p9:=fun hu=>k381 hu a4
   let p10:=nn (fun hu=>k58 hu p8 p9)
   let p11:=fun hu=>k373 p10 hu
   let p12:=nn (fun hu=>k69 p11 hu a2)
   let p13:=fun hu=>k396 p12 hu
   let p14:=fun hu=>k388 a1 hu
   let p15:=nn (fun hu=>k99 hu p13 p14)
   k439 p7 p15
  have k506:c 55 = 1 → c 36 ≠ 0 → c 33 ≠ 0 → c 25 ≠ 0 → c 10 ≠ 0 → c 49 ≠ 0 → c 12 ≠ 0 → c 38 ≠ 2 → c 50 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k14 a4 p0 hu)
   let p2:=fun hu=>k201 p1 hu
   let p3:=fun hu=>k229 hu a0
   let p4:=fun hu=>k503 hu p2 p3 a1 a2 a3 a6 a7 a9
   let p5:=nn (fun hu=>k89 a5 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k384 hu p5
   let p8:=nn (fun hu=>k62 a1 p7 hu)
   let p9:=fun hu=>k504 hu p8 a7 a8 a9
   let p10:=fun hu=>k505 hu p8 a7 a8 a9
   let p11:=nn (fun hu=>k77 p9 p10 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=nn (fun hu=>k35 hu p6 p12)
   let p14:=fun hu=>k303 p13 hu
   let p15:=fun hu=>k346 hu p8
   let p16:=nn (fun hu=>k50 p14 hu p15)
   let p17:=fun hu=>k351 p16 hu
   let p18:=nn (fun hu=>k93 hu p17 a8)
   let p19:=fun hu=>k227 hu p11
   let p20:=nn (fun hu=>k19 hu p3 p19)
   let p21:=fun hu=>k222 p20 hu
   let p22:=nn (fun hu=>k69 p21 hu a7)
   let p23:=fun hu=>k396 p22 hu
   let p24:=fun hu=>k388 p8 hu
   let p25:=nn (fun hu=>k99 hu p23 p24)
   k439 p18 p25
  have k507:c 49 = 1 → c 27 ≠ 1 → c 23 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k322 hu a0
   let p4:=nn (fun hu=>k41 a3 p3 hu)
   let p5:=fun hu=>k320 p4 hu
   k43 p2 a1 p5
  have k508:c 41 = 2 → c 13 ≠ 0 → c 36 ≠ 0 → c 33 ≠ 0 → c 25 ≠ 0 → c 49 ≠ 0 → c 12 ≠ 0 → c 38 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k19 a1 hu p0)
   let p2:=fun hu=>k223 p1 hu
   let p3:=nn (fun hu=>k69 hu p2 a7)
   let p4:=fun hu=>k373 hu p3
   let p5:=fun hu=>k378 hu a0
   let p6:=nn (fun hu=>k58 p4 hu p5)
   let p7:=fun hu=>k336 hu p6
   let p8:=fun hu=>k395 p3 hu
   let p9:=fun hu=>k220 p1 hu
   let p10:=fun hu=>k308 hu a0
   let p11:=fun hu=>k507 hu p9 p10 a4
   let p12:=nn (fun hu=>k89 a5 p11 hu)
   let p13:=fun hu=>k385 hu p12
   let p14:=nn (fun hu=>k62 a2 hu p13)
   let p15:=fun hu=>k387 p14 hu
   let p16:=nn (fun hu=>k99 p8 p15 hu)
   let p17:=fun hu=>k343 hu p16
   let p18:=nn (fun hu=>k46 hu p7 p17)
   let p19:=fun hu=>k338 p18 hu
   let p20:=fun hu=>k394 hu a8
   let p21:=nn (fun hu=>k66 p19 hu p20)
   let p22:=fun hu=>k369 hu p21
   let p23:=fun hu=>k161 hu p18
   let p24:=fun hu=>k218 hu p12
   let p25:=nn (fun hu=>k16 a6 hu p24)
   let p26:=fun hu=>k159 hu p25
   let p27:=nn (fun hu=>k7 p23 p26 hu)
   let p28:=fun hu=>k166 p27 hu
   k56 a3 p22 p28
  have k509:c 29 = 0 → c 5 ≠ 1 → c 33 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a3)
   let p2:=fun hu=>k369 hu p1
   let p3:=fun hu=>k161 hu a0
   let p4:=nn (fun hu=>k7 p3 a1 hu)
   let p5:=fun hu=>k166 p4 hu
   k56 a2 p2 p5
  have k510:c 41 = 0 → c 23 ≠ 1 → c 30 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k414 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a3)
   let p2:=fun hu=>k348 hu p1
   let p3:=fun hu=>k306 hu a0
   let p4:=nn (fun hu=>k35 p3 a1 hu)
   let p5:=fun hu=>k305 p4 hu
   k50 a2 p2 p5
  have k511:c 34 = 0 → c 29 ≠ 1 → c 53 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a3)
   let p2:=fun hu=>k396 p1 hu
   let p3:=fun hu=>k335 hu a0
   let p4:=nn (fun hu=>k46 p3 a1 hu)
   let p5:=fun hu=>k343 p4 hu
   k99 a2 p2 p5
  have k512:c 49 = 1 → c 53 ≠ 0 → c 30 ≠ 0 → c 5 ≠ 0 → c 25 ≠ 0 → c 12 ≠ 0 → c 38 ≠ 2 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k16 a5 p0 hu)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k7 a3 hu p2)
   let p4:=fun hu=>k162 p3 hu
   let p5:=fun hu=>k511 hu p4 a1 a6
   let p6:=fun hu=>k381 hu a7
   let p7:=nn (fun hu=>k58 p5 hu p6)
   let p8:=fun hu=>k374 p7 hu
   let p9:=nn (fun hu=>k69 hu p8 a6)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k310 hu a0
   let p12:=fun hu=>k438 hu a7
   let p13:=fun hu=>k510 hu p11 a2 p12
   let p14:=fun hu=>k377 p7 hu
   let p15:=nn (fun hu=>k77 p13 p14 hu)
   let p16:=fun hu=>k227 hu p15
   let p17:=nn (fun hu=>k19 p10 hu p16)
   let p18:=fun hu=>k308 hu p15
   let p19:=nn (fun hu=>k507 a0 hu p18 a4)
   k220 p17 p19
  have k513:c 13 = 0 → c 27 ≠ 1 → c 10 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k102 p0 hu a3)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k219 a0 hu
   let p4:=nn (fun hu=>k43 p3 a1 hu)
   let p5:=fun hu=>k201 hu p4
   k14 a2 p2 p5
  have k514:c 36 = 0 → c 49 ≠ 1 → c 23 ≠ 0 → c 41 ≠ 2 → c 33 ≠ 0 → c 12 ≠ 0 → c 64 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k383 a0 hu
   let p1:=nn (fun hu=>k89 p0 a1 hu)
   let p2:=fun hu=>k218 hu p1
   let p3:=nn (fun hu=>k16 a5 hu p2)
   let p4:=fun hu=>k159 hu p3
   let p5:=fun hu=>k394 hu a6
   let p6:=fun hu=>k509 hu p4 a4 p5
   let p7:=fun hu=>k167 hu a0
   let p8:=nn (fun hu=>k7 p7 p4 hu)
   let p9:=fun hu=>k163 p8 hu
   let p10:=nn (fun hu=>k46 p6 hu p9)
   let p11:=fun hu=>k311 hu p1
   let p12:=nn (fun hu=>k35 a2 hu p11)
   let p13:=fun hu=>k307 p12 hu
   let p14:=nn (fun hu=>k77 hu p13 a3)
   let p15:=fun hu=>k376 hu p14
   let p16:=fun hu=>k381 hu a6
   let p17:=nn (fun hu=>k58 p15 hu p16)
   k336 p10 p17
  have k515:c 62 = 0 → c 30 ≠ 2 → c 47 ≠ 1 → c 10 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k442 hu a0
   let p1:=fun hu=>k467 hu
   let p2:=fun hu=>k471 hu
   let p3:=fun hu=>k456 hu a0
   let p4:=nn (fun hu=>k102 p3 hu a4)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k14 a3 p5 hu)
   let p7:=fun hu=>k206 p6 hu
   let p8:=nn (fun hu=>k112 hu p2 p7)
   let p9:=fun hu=>k268 hu p8
   let p10:=fun hu=>k266 hu p4
   let p11:=nn (fun hu=>k24 p9 p10 hu)
   let p12:=fun hu=>k258 p11 hu
   let p13:=nn (fun hu=>k42 hu p1 p12)
   let p14:=fun hu=>k123 hu p13
   let p15:=fun hu=>k294 hu a0
   let p16:=fun hu=>k255 p11 hu
   let p17:=nn (fun hu=>k31 p15 hu p16)
   let p18:=fun hu=>k121 hu p17
   let p19:=nn (fun hu=>k2 p14 p18 hu)
   let p20:=fun hu=>k130 p19 hu
   let p21:=nn (fun hu=>k85 hu a2 p20)
   let p22:=fun hu=>k347 hu p21
   let p23:=nn (fun hu=>k50 p22 hu a1)
   let p24:=fun hu=>k351 p23 hu
   let p25:=fun hu=>k433 p21 hu
   let p26:=fun hu=>k298 p17 hu
   let p27:=nn (fun hu=>k116 p25 p26 hu)
   let p28:=fun hu=>k447 hu p27
   k93 p0 p24 p28
  have k516:c 30 = 1 → c 50 ≠ 2 → c 53 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k93 hu p0 a1)
   let p2:=fun hu=>k439 p1 hu
   let p3:=fun hu=>k345 a0 hu
   let p4:=nn (fun hu=>k62 a3 p3 hu)
   let p5:=fun hu=>k388 p4 hu
   k99 p2 a2 p5
  have k517:c 17 = 0 → c 10 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k102 p0 hu a2)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k268 a0 hu
   let p4:=fun hu=>k471 hu
   let p5:=nn (fun hu=>k112 p3 p4 hu)
   let p6:=fun hu=>k206 hu p5
   k14 a1 p2 p6
  have k518:c 30 = 0 → c 63 ≠ 0 → c 0 ≠ 0 → c 50 ≠ 2 → c 29 = 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k468 hu
   let p1:=fun hu=>k347 a0 hu
   let p2:=fun hu=>k350 a0 hu
   let p3:=nn (fun hu=>k93 p2 hu a3)
   let p4:=fun hu=>k446 p3 hu
   let p5:=nn (fun hu=>k116 a1 p4 hu)
   let p6:=fun hu=>k435 hu p5
   let p7:=nn (fun hu=>k85 p1 hu p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=nn (fun hu=>k2 a2 p8 hu)
   let p10:=fun hu=>k127 p9 hu
   let p11:=nn (fun hu=>k61 hu p0 p10)
   let p12:=fun hu=>k245 hu p11
   let p13:=fun hu=>k437 p7 hu
   let p14:=fun hu=>k415 hu p7
   let p15:=nn (fun hu=>k77 hu p14 a5)
   let p16:=fun hu=>k376 hu p15
   let p17:=fun hu=>k336 a4 hu
   let p18:=nn (fun hu=>k58 p16 p17 hu)
   let p19:=fun hu=>k381 p18 hu
   let p20:=nn (fun hu=>k117 hu p13 p19)
   let p21:=fun hu=>k451 hu p20
   let p22:=fun hu=>k450 hu p5
   let p23:=nn (fun hu=>k96 p21 hu p22)
   let p24:=fun hu=>k251 hu p23
   let p25:=fun hu=>k392 hu p20
   let p26:=fun hu=>k339 a4 hu
   let p27:=nn (fun hu=>k66 p25 p26 hu)
   let p28:=fun hu=>k249 hu p27
   k23 p12 p24 p28
  have k519:c 62 = 2 → c 22 ≠ 1 → c 29 = 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k468 hu
   let p1:=fun hu=>k296 hu a0
   let p2:=nn (fun hu=>k31 hu a1 p1)
   let p3:=fun hu=>k120 hu p2
   let p4:=fun hu=>k297 p2 hu
   let p5:=fun hu=>k444 hu a0
   let p6:=fun hu=>k518 hu p4 p3 p5 a2 a5
   let p7:=fun hu=>k342 a2 hu
   let p8:=fun hu=>k516 hu p5 p7 a3
   let p9:=nn (fun hu=>k50 p6 p8 hu)
   let p10:=fun hu=>k305 hu p9
   let p11:=nn (fun hu=>k35 a4 hu p10)
   let p12:=fun hu=>k307 p11 hu
   let p13:=nn (fun hu=>k77 hu p12 a5)
   let p14:=fun hu=>k414 p13 hu
   let p15:=fun hu=>k349 p9 hu
   let p16:=nn (fun hu=>k85 p14 hu p15)
   let p17:=fun hu=>k129 hu p16
   let p18:=nn (fun hu=>k2 p3 p17 hu)
   let p19:=fun hu=>k127 p18 hu
   let p20:=nn (fun hu=>k61 hu p0 p19)
   let p21:=fun hu=>k245 hu p20
   let p22:=fun hu=>k437 p16 hu
   let p23:=fun hu=>k376 hu p13
   let p24:=fun hu=>k336 a2 hu
   let p25:=nn (fun hu=>k58 p23 p24 hu)
   let p26:=fun hu=>k381 p25 hu
   let p27:=nn (fun hu=>k117 hu p22 p26)
   let p28:=fun hu=>k451 hu p27
   let p29:=fun hu=>k133 p18 hu
   let p30:=nn (fun hu=>k96 p28 hu p29)
   let p31:=fun hu=>k251 hu p30
   let p32:=fun hu=>k392 hu p27
   let p33:=fun hu=>k339 a2 hu
   let p34:=nn (fun hu=>k66 p32 p33 hu)
   let p35:=fun hu=>k249 hu p34
   k23 p21 p31 p35
  have k520:c 0 = 2 → c 16 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k468 hu
   let p1:=fun hu=>k127 a0 hu
   let p2:=nn (fun hu=>k61 hu p0 p1)
   let p3:=fun hu=>k245 hu p2
   let p4:=fun hu=>k133 a0 hu
   let p5:=nn (fun hu=>k96 a2 hu p4)
   let p6:=fun hu=>k251 hu p5
   k23 p3 p6 a1
  have k521:c 50 ≠ 2 → c 30 ≠ 0 → c 62 ≠ 2 → c 29 = 1 → c 36 ≠ 0 → c 27 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k300 hu a5
   let p1:=fun hu=>k342 a3 hu
   let p2:=fun hu=>k516 hu a0 p1 a4
   let p3:=nn (fun hu=>k50 a1 p2 hu)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k35 p0 hu p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=fun hu=>k227 a6 hu
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k414 p8 hu
   let p10:=fun hu=>k349 p3 hu
   let p11:=nn (fun hu=>k85 p9 hu p10)
   let p12:=fun hu=>k434 p11 hu
   let p13:=fun hu=>k129 hu p11
   let p14:=fun hu=>k437 p11 hu
   let p15:=fun hu=>k376 hu p8
   let p16:=fun hu=>k336 a3 hu
   let p17:=nn (fun hu=>k58 p15 p16 hu)
   let p18:=fun hu=>k381 p17 hu
   let p19:=nn (fun hu=>k117 hu p14 p18)
   let p20:=fun hu=>k392 hu p19
   let p21:=fun hu=>k339 a3 hu
   let p22:=nn (fun hu=>k66 p20 p21 hu)
   let p23:=fun hu=>k249 hu p22
   let p24:=fun hu=>k451 hu p19
   let p25:=fun hu=>k520 hu p23 p24
   let p26:=nn (fun hu=>k2 hu p13 p25)
   let p27:=fun hu=>k120 p26 hu
   let p28:=fun hu=>k199 hu a5
   let p29:=fun hu=>k230 a6 hu
   let p30:=fun hu=>k517 hu p28 p29
   let p31:=fun hu=>k123 p26 hu
   let p32:=fun hu=>k467 hu
   let p33:=nn (fun hu=>k42 p31 p32 hu)
   let p34:=fun hu=>k258 hu p33
   let p35:=nn (fun hu=>k24 p30 hu p34)
   let p36:=fun hu=>k254 p35 hu
   let p37:=nn (fun hu=>k31 p27 p36 hu)
   let p38:=fun hu=>k299 p37 hu
   let p39:=nn (fun hu=>k116 hu p12 p38)
   let p40:=fun hu=>k445 hu p39
   let p41:=fun hu=>k266 p35 hu
   let p42:=nn (fun hu=>k102 hu p41 p29)
   let p43:=fun hu=>k456 p42 hu
   let p44:=nn (fun hu=>k114 p43 hu a2)
   let p45:=fun hu=>k443 hu p44
   k93 p40 p45 a0
  have k522:c 30 ≠ 0 → c 62 ≠ 2 → c 29 = 1 → c 36 ≠ 0 → c 27 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a2 hu
   let p1:=nn (fun hu=>k521 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k441 p1 hu
   let p3:=nn (fun hu=>k99 hu p0 p2)
   let p4:=fun hu=>k395 hu p3
   let p5:=fun hu=>k224 a5 hu
   let p6:=nn (fun hu=>k69 p4 hu p5)
   let p7:=fun hu=>k352 hu p1
   let p8:=nn (fun hu=>k50 a0 hu p7)
   let p9:=fun hu=>k348 p8 hu
   let p10:=fun hu=>k199 hu a4
   let p11:=fun hu=>k230 a5 hu
   let p12:=fun hu=>k515 hu p7 p9 p10 p11
   let p13:=nn (fun hu=>k114 p12 hu a1)
   k399 p6 p13
  have k523:c 50 = 2 → c 30 ≠ 2 → c 62 ≠ 2 → c 29 = 1 → c 10 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k230 a5 hu
   let p2:=fun hu=>k517 hu a4 p1
   let p3:=fun hu=>k342 a3 hu
   let p4:=fun hu=>k441 a0 hu
   let p5:=nn (fun hu=>k99 hu p3 p4)
   let p6:=fun hu=>k395 hu p5
   let p7:=fun hu=>k224 a5 hu
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k399 p8 hu
   let p10:=nn (fun hu=>k114 hu p9 a2)
   let p11:=fun hu=>k456 hu p10
   let p12:=nn (fun hu=>k102 p11 hu p1)
   let p13:=fun hu=>k266 hu p12
   let p14:=nn (fun hu=>k24 p2 p13 hu)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k42 hu p0 p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k515 p10 a1 hu a4 p1)
   let p19:=fun hu=>k129 hu p18
   let p20:=nn (fun hu=>k2 p17 p19 hu)
   let p21:=fun hu=>k434 p18 hu
   let p22:=fun hu=>k447 a0 hu
   let p23:=nn (fun hu=>k116 hu p21 p22)
   let p24:=fun hu=>k448 hu p23
   let p25:=nn (fun hu=>k520 p20 hu p24)
   let p26:=fun hu=>k437 p18 hu
   let p27:=fun hu=>k415 hu p18
   let p28:=fun hu=>k227 a5 hu
   let p29:=nn (fun hu=>k77 hu p27 p28)
   let p30:=fun hu=>k376 hu p29
   let p31:=fun hu=>k336 a3 hu
   let p32:=nn (fun hu=>k58 p30 p31 hu)
   let p33:=fun hu=>k381 p32 hu
   let p34:=nn (fun hu=>k117 hu p26 p33)
   let p35:=fun hu=>k392 hu p34
   let p36:=fun hu=>k339 a3 hu
   let p37:=nn (fun hu=>k66 p35 p36 hu)
   k249 p25 p37
  have k524:c 62 ≠ 2 → c 29 = 1 → c 36 ≠ 0 → c 27 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k199 hu a3
   let p2:=fun hu=>k230 a4 hu
   let p3:=fun hu=>k517 hu p1 p2
   let p4:=nn (fun hu=>k522 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k350 p4 hu
   let p6:=fun hu=>k52 p4 hu
   let p7:=fun hu=>k523 hu p6 a0 a1 p1 a4
   let p8:=nn (fun hu=>k93 p5 hu p7)
   let p9:=fun hu=>k443 p8 hu
   let p10:=nn (fun hu=>k114 hu p9 a0)
   let p11:=fun hu=>k456 hu p10
   let p12:=nn (fun hu=>k102 p11 hu p2)
   let p13:=fun hu=>k266 hu p12
   let p14:=nn (fun hu=>k24 p3 p13 hu)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k42 hu p0 p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k515 p10 p6 hu p1 p2)
   let p19:=fun hu=>k129 hu p18
   let p20:=nn (fun hu=>k2 p17 p19 hu)
   let p21:=fun hu=>k227 a4 hu
   let p22:=nn (fun hu=>k518 p4 hu p17 p7 a1 p21)
   let p23:=fun hu=>k448 hu p22
   let p24:=nn (fun hu=>k520 p20 hu p23)
   let p25:=fun hu=>k437 p18 hu
   let p26:=fun hu=>k415 hu p18
   let p27:=nn (fun hu=>k77 hu p26 p21)
   let p28:=fun hu=>k376 hu p27
   let p29:=fun hu=>k336 a1 hu
   let p30:=nn (fun hu=>k58 p28 p29 hu)
   let p31:=fun hu=>k381 p30 hu
   let p32:=nn (fun hu=>k117 hu p25 p31)
   let p33:=fun hu=>k392 hu p32
   let p34:=fun hu=>k339 a1 hu
   let p35:=nn (fun hu=>k66 p33 p34 hu)
   k249 p24 p35
  have k525:c 17 = 0 → c 5 ≠ 1 → c 30 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 a3 hu
   let p1:=nn (fun hu=>k517 a0 hu p0)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k221 a3 hu
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k319 hu p4
   let p6:=fun hu=>k268 a0 hu
   let p7:=fun hu=>k471 hu
   let p8:=nn (fun hu=>k112 p6 p7 hu)
   let p9:=fun hu=>k325 hu p8
   let p10:=nn (fun hu=>k41 hu p5 p9)
   let p11:=fun hu=>k321 p10 hu
   let p12:=fun hu=>k303 hu a2
   let p13:=fun hu=>k301 hu p4
   let p14:=nn (fun hu=>k35 p12 p13 hu)
   let p15:=fun hu=>k311 p14 hu
   let p16:=nn (fun hu=>k89 p11 hu p15)
   let p17:=fun hu=>k217 hu p16
   let p18:=fun hu=>k262 a0 hu
   let p19:=fun hu=>k469 hu
   let p20:=nn (fun hu=>k78 p18 p19 hu)
   let p21:=fun hu=>k213 hu p20
   let p22:=nn (fun hu=>k16 hu p17 p21)
   let p23:=fun hu=>k158 hu p22
   let p24:=fun hu=>k344 a2 hu
   let p25:=fun hu=>k384 hu p16
   let p26:=nn (fun hu=>k62 p24 p25 hu)
   let p27:=fun hu=>k169 hu p26
   k7 p23 a1 p27
  have k526:c 29 = 1 → c 30 = 0 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 a1 hu
   let p1:=fun hu=>k467 hu
   let p2:=fun hu=>k162 hu a0
   let p3:=fun hu=>k525 hu p2 a1 a3
   let p4:=fun hu=>k344 a1 hu
   let p5:=fun hu=>k303 hu a1
   let p6:=fun hu=>k227 a3 hu
   let p7:=nn (fun hu=>k519 a2 hu a0 p4 p5 p6)
   let p8:=fun hu=>k254 hu p7
   let p9:=nn (fun hu=>k24 p3 p8 hu)
   let p10:=fun hu=>k258 p9 hu
   let p11:=nn (fun hu=>k42 hu p1 p10)
   let p12:=fun hu=>k123 hu p11
   let p13:=fun hu=>k121 hu p7
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k130 p14 hu
   let p16:=nn (fun hu=>k85 p0 hu p15)
   let p17:=fun hu=>k415 hu p16
   let p18:=nn (fun hu=>k77 hu p17 p6)
   let p19:=fun hu=>k376 hu p18
   let p20:=fun hu=>k336 a0 hu
   let p21:=nn (fun hu=>k58 p19 p20 hu)
   let p22:=fun hu=>k339 a0 hu
   let p23:=fun hu=>k444 hu a2
   let p24:=nn (fun hu=>k518 a1 hu p12 p23 a0 p6)
   let p25:=fun hu=>k448 hu p24
   let p26:=nn (fun hu=>k520 p14 hu p25)
   let p27:=fun hu=>k249 p26 hu
   let p28:=nn (fun hu=>k66 hu p22 p27)
   let p29:=fun hu=>k392 p28 hu
   let p30:=fun hu=>k437 p16 hu
   let p31:=nn (fun hu=>k117 p29 p30 hu)
   k381 p21 p31
  have k527:c 29 = 2 → c 34 ≠ 0 → c 53 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a0 hu
   let p1:=nn (fun hu=>k99 hu a2 p0)
   let p2:=fun hu=>k395 hu p1
   let p3:=fun hu=>k337 a0 hu
   let p4:=nn (fun hu=>k58 a1 hu p3)
   let p5:=fun hu=>k374 p4 hu
   k69 p2 p5 a3
  have k528:c 47 = 1 → c 5 ≠ 1 → c 26 = 0 → c 29 ≠ 1 → c 53 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k129 hu a0
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k415 hu a0
   let p4:=fun hu=>k227 a5 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k376 hu p5
   let p7:=fun hu=>k224 a5 hu
   let p8:=fun hu=>k527 hu p6 a4 p7
   let p9:=nn (fun hu=>k46 hu a3 p8)
   let p10:=fun hu=>k326 a2 hu
   let p11:=nn (fun hu=>k509 p9 a1 p10 hu)
   let p12:=fun hu=>k249 hu p11
   let p13:=nn (fun hu=>k520 p2 p12 hu)
   let p14:=fun hu=>k437 a0 hu
   let p15:=fun hu=>k394 p11 hu
   let p16:=nn (fun hu=>k117 hu p14 p15)
   k451 p13 p16
  have k529:c 47 = 2 → c 0 ≠ 0 → c 63 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k435 a0 hu
   let p1:=nn (fun hu=>k116 hu a2 p0)
   let p2:=fun hu=>k297 hu p1
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k2 a1 hu p3)
   let p5:=fun hu=>k121 p4 hu
   k31 p2 p5 a3
  have k530:c 26 = 0 → c 29 ≠ 1 → c 63 ≠ 1 → c 53 ≠ 1 → c 47 ≠ 0 → c 36 ≠ 0 → c 22 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k529 hu p0 a2 a6
   let p2:=nn (fun hu=>k85 a4 hu p1)
   let p3:=fun hu=>k415 hu p2
   let p4:=fun hu=>k227 a7 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k376 hu p5
   let p7:=fun hu=>k224 a7 hu
   let p8:=fun hu=>k527 hu p6 a3 p7
   let p9:=nn (fun hu=>k46 hu a1 p8)
   let p10:=fun hu=>k341 p9 hu
   let p11:=nn (fun hu=>k528 p2 hu a0 a1 a3 a7)
   let p12:=fun hu=>k168 p11 hu
   let p13:=nn (fun hu=>k62 a5 p12 hu)
   let p14:=fun hu=>k388 p13 hu
   k99 p10 a3 p14
  have k531:c 5 = 1 → c 33 ≠ 2 → c 29 ≠ 1 → c 53 ≠ 1 → c 36 ≠ 0 → c 50 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k62 a4 p0 hu)
   let p2:=fun hu=>k388 p1 hu
   let p3:=nn (fun hu=>k99 hu a3 p2)
   let p4:=fun hu=>k341 hu p3
   let p5:=nn (fun hu=>k46 p4 a2 hu)
   let p6:=fun hu=>k224 a6 hu
   let p7:=nn (fun hu=>k527 p5 hu a3 p6)
   let p8:=fun hu=>k376 p7 hu
   let p9:=fun hu=>k227 a6 hu
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k379 p7 hu
   let p12:=fun hu=>k165 a0 hu
   let p13:=nn (fun hu=>k56 hu p12 a1)
   let p14:=fun hu=>k368 p13 hu
   let p15:=fun hu=>k340 p5 hu
   let p16:=nn (fun hu=>k66 p14 hu p15)
   let p17:=fun hu=>k393 p16 hu
   let p18:=nn (fun hu=>k117 p11 p17 hu)
   k505 p10 p1 p6 a5 p18
  have k532:c 30 = 0 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k526 hu a0 a1 a2
   let p1:=fun hu=>k350 a0 hu
   let p2:=fun hu=>k444 hu a1
   let p3:=nn (fun hu=>k93 p1 hu p2)
   let p4:=fun hu=>k446 p3 hu
   let p5:=fun hu=>k440 p3 hu
   let p6:=fun hu=>k347 a0 hu
   let p7:=fun hu=>k344 a0 hu
   let p8:=fun hu=>k296 hu a1
   let p9:=fun hu=>k530 hu p0 p4 p5 p6 p7 p8 a2
   let p10:=fun hu=>k467 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k327 p11 hu
   let p13:=fun hu=>k531 hu p12 p0 p5 p7 p2 a2
   let p14:=fun hu=>k525 hu p13 a0 a2
   let p15:=fun hu=>k258 hu p11
   let p16:=nn (fun hu=>k24 p14 hu p15)
   let p17:=fun hu=>k254 p16 hu
   let p18:=nn (fun hu=>k31 hu p17 p8)
   let p19:=fun hu=>k120 hu p18
   let p20:=fun hu=>k124 hu p11
   let p21:=nn (fun hu=>k2 p19 hu p20)
   let p22:=fun hu=>k529 hu p19 p4 p8
   let p23:=nn (fun hu=>k85 p6 hu p22)
   k129 p21 p23
  have k533:c 17 = 1 → c 49 ≠ 1 → c 0 ≠ 2 → c 30 = 2 → c 22 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k31 hu p0 a4)
   let p2:=fun hu=>k120 hu p1
   let p3:=nn (fun hu=>k2 p2 hu a2)
   let p4:=fun hu=>k129 p3 hu
   let p5:=fun hu=>k349 a3 hu
   let p6:=nn (fun hu=>k85 hu p4 p5)
   let p7:=fun hu=>k414 hu p6
   let p8:=fun hu=>k227 a5 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k307 hu p9
   let p11:=fun hu=>k305 hu a3
   let p12:=nn (fun hu=>k35 hu p10 p11)
   let p13:=fun hu=>k300 p12 hu
   let p14:=fun hu=>k221 a5 hu
   let p15:=nn (fun hu=>k43 p13 hu p14)
   let p16:=fun hu=>k319 hu p15
   let p17:=fun hu=>k309 p12 hu
   let p18:=nn (fun hu=>k89 p17 a1 hu)
   let p19:=fun hu=>k323 hu p18
   let p20:=nn (fun hu=>k41 hu p16 p19)
   let p21:=fun hu=>k270 hu p20
   let p22:=fun hu=>k466 hu
   let p23:=fun hu=>k266 a0 hu
   let p24:=fun hu=>k230 a5 hu
   let p25:=nn (fun hu=>k102 hu p23 p24)
   let p26:=fun hu=>k202 hu p25
   let p27:=fun hu=>k200 hu p15
   let p28:=nn (fun hu=>k14 p26 p27 hu)
   let p29:=fun hu=>k198 p28 hu
   k26 p21 p22 p29
  have k534:c 17 = 0 → c 0 ≠ 2 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k230 a4 hu
   let p1:=nn (fun hu=>k517 a0 hu p0)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k221 a4 hu
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k301 hu p4
   let p6:=fun hu=>k532 hu a3 a4
   let p7:=fun hu=>k510 hu p5 p6 a2
   let p8:=fun hu=>k227 a4 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k253 a0 hu
   let p11:=fun hu=>k296 hu a3
   let p12:=nn (fun hu=>k31 p10 hu p11)
   let p13:=fun hu=>k121 hu p12
   let p14:=nn (fun hu=>k2 hu p13 a1)
   let p15:=fun hu=>k128 p14 hu
   let p16:=nn (fun hu=>k85 p15 hu a2)
   k415 p9 p16
  have k535:c 26 = 2 → c 5 ≠ 1 → c 30 = 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k466 hu
   let p1:=fun hu=>k124 hu a0
   let p2:=fun hu=>k349 a2 hu
   let p3:=fun hu=>k534 hu p1 p2 a3 a4
   let p4:=fun hu=>k258 hu a0
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k266 p5 hu
   let p7:=fun hu=>k230 a4 hu
   let p8:=nn (fun hu=>k102 hu p6 p7)
   let p9:=fun hu=>k202 hu p8
   let p10:=fun hu=>k296 hu a3
   let p11:=nn (fun hu=>k533 p5 hu p1 a2 p10 a4)
   let p12:=fun hu=>k310 hu p11
   let p13:=fun hu=>k305 hu a2
   let p14:=nn (fun hu=>k35 hu p12 p13)
   let p15:=fun hu=>k300 p14 hu
   let p16:=fun hu=>k221 a4 hu
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k200 hu p17
   let p19:=nn (fun hu=>k14 p9 p18 hu)
   let p20:=fun hu=>k198 p19 hu
   let p21:=nn (fun hu=>k26 hu p0 p20)
   let p22:=fun hu=>k270 p21 hu
   let p23:=fun hu=>k322 hu p11
   let p24:=fun hu=>k217 hu p11
   let p25:=fun hu=>k384 hu p11
   let p26:=fun hu=>k346 a2 hu
   let p27:=nn (fun hu=>k62 hu p25 p26)
   let p28:=fun hu=>k167 hu p27
   let p29:=nn (fun hu=>k7 p28 a1 hu)
   let p30:=fun hu=>k160 p29 hu
   let p31:=nn (fun hu=>k16 hu p24 p30)
   let p32:=fun hu=>k136 hu p31
   let p33:=fun hu=>k461 hu
   let p34:=nn (fun hu=>k4 p32 p33 hu)
   let p35:=fun hu=>k139 p34 hu
   k41 p22 p23 p35
  have k536:c 17 = 2 → c 25 ≠ 1 → c 49 ≠ 0 → c 5 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k269 a0 hu
   let p2:=nn (fun hu=>k112 hu p0 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=nn (fun hu=>k41 p3 a1 hu)
   let p5:=fun hu=>k323 p4 hu
   let p6:=nn (fun hu=>k89 a2 hu p5)
   let p7:=fun hu=>k384 hu p6
   let p8:=nn (fun hu=>k62 hu p7 a4)
   let p9:=fun hu=>k167 hu p8
   let p10:=fun hu=>k469 hu
   let p11:=fun hu=>k264 a0 hu
   let p12:=nn (fun hu=>k78 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k217 hu p6
   let p15:=nn (fun hu=>k16 p13 p14 hu)
   let p16:=fun hu=>k160 hu p15
   k7 p9 a3 p16
  have k537:c 5 ≠ 1 → c 29 ≠ 1 → c 50 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k532 hu a3 a4
   let p2:=fun hu=>k351 hu a2
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k535 hu a0 p3 a3 a4
   let p5:=nn (fun hu=>k42 hu p0 p4)
   let p6:=fun hu=>k440 a2 hu
   let p7:=fun hu=>k528 hu a0 p5 a1 p6 a4
   let p8:=fun hu=>k349 p3 hu
   let p9:=nn (fun hu=>k85 hu p7 p8)
   let p10:=fun hu=>k414 hu p9
   let p11:=fun hu=>k227 a4 hu
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k307 hu p12
   let p14:=fun hu=>k305 hu p3
   let p15:=nn (fun hu=>k35 hu p13 p14)
   let p16:=fun hu=>k309 p15 hu
   let p17:=fun hu=>k466 hu
   let p18:=fun hu=>k256 hu p5
   let p19:=fun hu=>k300 p15 hu
   let p20:=fun hu=>k221 a4 hu
   let p21:=nn (fun hu=>k43 p19 hu p20)
   let p22:=fun hu=>k319 hu p21
   let p23:=fun hu=>k346 p3 hu
   let p24:=fun hu=>k536 hu p22 p16 a0 p23
   let p25:=nn (fun hu=>k24 p18 hu p24)
   let p26:=fun hu=>k266 p25 hu
   let p27:=fun hu=>k230 a4 hu
   let p28:=nn (fun hu=>k102 hu p26 p27)
   let p29:=fun hu=>k202 hu p28
   let p30:=fun hu=>k200 hu p21
   let p31:=nn (fun hu=>k14 p29 p30 hu)
   let p32:=fun hu=>k198 p31 hu
   let p33:=nn (fun hu=>k26 hu p17 p32)
   let p34:=fun hu=>k270 p33 hu
   let p35:=nn (fun hu=>k41 p34 p22 hu)
   let p36:=fun hu=>k323 p35 hu
   let p37:=nn (fun hu=>k89 p16 hu p36)
   let p38:=fun hu=>k384 hu p37
   let p39:=nn (fun hu=>k62 hu p38 p23)
   let p40:=fun hu=>k167 hu p39
   let p41:=fun hu=>k461 hu
   let p42:=fun hu=>k139 hu p35
   let p43:=nn (fun hu=>k4 hu p41 p42)
   let p44:=fun hu=>k136 p43 hu
   let p45:=fun hu=>k217 hu p37
   let p46:=nn (fun hu=>k16 p44 p45 hu)
   let p47:=fun hu=>k160 hu p46
   k7 p40 a0 p47
  have k538:c 27 = 1 → c 10 ≠ 0 → c 37 ≠ 0 → c 34 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k510 hu p0 a7 a6
   let p2:=nn (fun hu=>k77 p1 hu a8)
   let p3:=fun hu=>k415 p2 hu
   let p4:=nn (fun hu=>k85 hu p3 a6)
   let p5:=fun hu=>k436 p4 hu
   let p6:=fun hu=>k377 hu p2
   let p7:=nn (fun hu=>k58 a3 p6 hu)
   let p8:=fun hu=>k381 p7 hu
   let p9:=nn (fun hu=>k117 p5 hu p8)
   let p10:=fun hu=>k393 hu p9
   let p11:=nn (fun hu=>k66 a2 p10 hu)
   let p12:=fun hu=>k370 hu p11
   let p13:=nn (fun hu=>k56 hu a4 p12)
   let p14:=fun hu=>k371 p13 hu
   let p15:=fun hu=>k469 hu
   let p16:=fun hu=>k461 hu
   let p17:=fun hu=>k466 hu
   let p18:=fun hu=>k200 hu a0
   let p19:=nn (fun hu=>k14 a1 p18 hu)
   let p20:=fun hu=>k198 p19 hu
   let p21:=nn (fun hu=>k26 hu p17 p20)
   let p22:=fun hu=>k270 p21 hu
   let p23:=fun hu=>k319 hu a0
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k139 hu p24
   let p26:=nn (fun hu=>k4 hu p16 p25)
   let p27:=fun hu=>k136 p26 hu
   let p28:=nn (fun hu=>k16 p27 a5 hu)
   let p29:=fun hu=>k213 p28 hu
   k78 p14 p15 p29
  have k539:c 17 = 1 → c 37 ≠ 0 → c 34 ≠ 0 → c 49 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 1 → c 30 = 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=fun hu=>k266 a0 hu
   let p2:=fun hu=>k230 a8 hu
   let p3:=nn (fun hu=>k102 hu p1 p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k349 a6 hu
   let p6:=fun hu=>k52 hu a6
   let p7:=fun hu=>k227 a8 hu
   let p8:=fun hu=>k538 hu p4 a1 a2 a4 a5 p5 p6 p7
   let p9:=fun hu=>k305 hu a6
   let p10:=fun hu=>k221 a8 hu
   let p11:=nn (fun hu=>k43 hu p8 p10)
   let p12:=fun hu=>k318 hu p11
   let p13:=fun hu=>k507 hu p8 p9 p12
   let p14:=fun hu=>k296 hu a7
   let p15:=nn (fun hu=>k533 a0 p13 hu a6 p14 a8)
   let p16:=fun hu=>k124 p15 hu
   let p17:=nn (fun hu=>k42 hu p0 p16)
   let p18:=fun hu=>k326 p17 hu
   let p19:=nn (fun hu=>k56 p18 a4 hu)
   let p20:=nn (fun hu=>k89 a3 p13 hu)
   let p21:=fun hu=>k218 hu p20
   let p22:=nn (fun hu=>k16 hu a5 p21)
   let p23:=fun hu=>k212 p22 hu
   let p24:=fun hu=>k263 a0 hu
   let p25:=nn (fun hu=>k78 p23 p24 hu)
   k372 p19 p25
  have k540:c 27 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 0 → c 12 ≠ 1 → c 23 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k221 a5 hu
   let p1:=nn (fun hu=>k43 hu a0 p0)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k507 hu a0 a4 p2
   let p4:=nn (fun hu=>k89 a2 p3 hu)
   let p5:=fun hu=>k218 hu p4
   let p6:=nn (fun hu=>k16 hu a3 p5)
   let p7:=fun hu=>k469 hu
   let p8:=fun hu=>k199 hu p1
   let p9:=fun hu=>k230 a5 hu
   let p10:=fun hu=>k517 hu p8 p9
   let p11:=nn (fun hu=>k24 p10 a1 hu)
   let p12:=fun hu=>k264 p11 hu
   let p13:=nn (fun hu=>k78 hu p7 p12)
   k212 p6 p13
  have k541:c 17 = 0 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k534 a0 hu a1 a2 a3)
   let p1:=fun hu=>k256 a0 hu
   let p2:=fun hu=>k467 hu
   let p3:=nn (fun hu=>k42 p1 p2 hu)
   k124 p0 p3
  have k542:c 27 = 1 → c 17 = 2 → c 50 = 1 → c 30 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k301 hu a0
   let p2:=fun hu=>k351 hu a2
   let p3:=nn (fun hu=>k50 a3 p2 hu)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k35 hu p1 p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k346 p3 hu
   let p8:=nn (fun hu=>k536 a1 p0 p6 hu p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=fun hu=>k168 p8 hu
   let p11:=nn (fun hu=>k62 hu p10 p7)
   let p12:=fun hu=>k386 p11 hu
   let p13:=fun hu=>k224 a4 hu
   let p14:=fun hu=>k511 hu p9 p12 p13
   let p15:=fun hu=>k440 a2 hu
   let p16:=fun hu=>k527 hu p14 p15 p13
   let p17:=nn (fun hu=>k46 hu p9 p16)
   let p18:=fun hu=>k471 hu
   let p19:=fun hu=>k269 a1 hu
   let p20:=nn (fun hu=>k112 hu p18 p19)
   let p21:=fun hu=>k205 hu p20
   let p22:=fun hu=>k165 p8 hu
   let p23:=fun hu=>k159 p8 hu
   let p24:=fun hu=>k349 p3 hu
   let p25:=fun hu=>k227 a4 hu
   let p26:=nn (fun hu=>k538 a0 p21 hu p14 p22 p23 p24 a3 p25)
   k338 p17 p26
  have k543:c 5 = 1 → c 27 ≠ 1 → c 26 = 0 → c 17 ≠ 1 → c 23 ≠ 2 → c 63 ≠ 1 → c 53 ≠ 1 → c 22 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k159 a0 hu
   let p2:=nn (fun hu=>k540 a1 a3 hu p1 a4 a8)
   let p3:=fun hu=>k383 hu p2
   let p4:=nn (fun hu=>k530 a2 p0 a5 a6 hu p3 a7 a8)
   let p5:=fun hu=>k347 hu p4
   let p6:=fun hu=>k221 a8 hu
   let p7:=nn (fun hu=>k43 hu a1 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k35 p8 hu a4)
   let p10:=fun hu=>k304 p9 hu
   let p11:=fun hu=>k168 a0 hu
   let p12:=nn (fun hu=>k62 p3 p11 hu)
   let p13:=fun hu=>k346 hu p12
   k50 p5 p10 p13
  have k544:c 17 ≠ 1 → c 50 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k532 hu a2 a3
   let p2:=fun hu=>k351 hu a1
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k349 p3 hu
   let p5:=fun hu=>k541 hu p4 a2 a3
   let p6:=nn (fun hu=>k24 p5 a0 hu)
   let p7:=fun hu=>k258 p6 hu
   let p8:=nn (fun hu=>k42 hu p0 p7)
   let p9:=fun hu=>k123 hu p8
   let p10:=fun hu=>k542 hu p6 a1 p1 a3
   let p11:=fun hu=>k221 a3 hu
   let p12:=nn (fun hu=>k43 hu p10 p11)
   let p13:=fun hu=>k300 hu p12
   let p14:=fun hu=>k305 hu p3
   let p15:=nn (fun hu=>k35 p13 hu p14)
   let p16:=fun hu=>k307 p15 hu
   let p17:=fun hu=>k227 a3 hu
   let p18:=nn (fun hu=>k77 hu p16 p17)
   let p19:=fun hu=>k414 p18 hu
   let p20:=nn (fun hu=>k85 p19 hu p4)
   let p21:=fun hu=>k129 hu p20
   let p22:=nn (fun hu=>k2 p9 p21 hu)
   let p23:=fun hu=>k437 p20 hu
   let p24:=fun hu=>k376 hu p18
   let p25:=fun hu=>k446 a1 hu
   let p26:=fun hu=>k440 a1 hu
   let p27:=fun hu=>k296 hu a2
   let p28:=fun hu=>k543 hu p10 p8 a0 p14 p25 p26 p27 a3
   let p29:=nn (fun hu=>k537 p28 hu a1 a2 a3)
   let p30:=fun hu=>k336 p29 hu
   let p31:=nn (fun hu=>k58 p24 p30 hu)
   let p32:=fun hu=>k381 p31 hu
   let p33:=nn (fun hu=>k117 hu p23 p32)
   let p34:=fun hu=>k451 hu p33
   let p35:=nn (fun hu=>k520 p22 hu p34)
   let p36:=fun hu=>k392 hu p33
   let p37:=fun hu=>k339 p29 hu
   let p38:=nn (fun hu=>k66 p36 p37 hu)
   k249 p35 p38
  have k545:c 29 = 1 → c 64 ≠ 1 → c 34 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 a0 hu
   let p1:=nn (fun hu=>k58 a2 p0 hu)
   let p2:=fun hu=>k381 p1 hu
   let p3:=nn (fun hu=>k117 hu a1 p2)
   let p4:=fun hu=>k451 hu p3
   let p5:=nn (fun hu=>k520 a3 hu p4)
   let p6:=fun hu=>k392 hu p3
   let p7:=fun hu=>k339 a0 hu
   let p8:=nn (fun hu=>k66 p6 p7 hu)
   k249 p5 p8
  have k546:c 27 ≠ 1 → c 50 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k544 hu a1 a2 a3)
   let p1:=fun hu=>k221 a3 hu
   let p2:=nn (fun hu=>k43 hu a0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k532 hu a2 a3
   let p5:=fun hu=>k351 hu a1
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k35 p3 hu p7)
   let p9:=fun hu=>k307 p8 hu
   let p10:=fun hu=>k227 a3 hu
   let p11:=nn (fun hu=>k77 hu p9 p10)
   let p12:=fun hu=>k414 p11 hu
   let p13:=fun hu=>k349 p6 hu
   let p14:=nn (fun hu=>k85 p12 hu p13)
   let p15:=fun hu=>k437 p14 hu
   let p16:=fun hu=>k376 hu p11
   let p17:=fun hu=>k318 hu p2
   let p18:=fun hu=>k507 hu a0 p7 p17
   let p19:=fun hu=>k296 hu a2
   let p20:=nn (fun hu=>k533 p0 p18 hu p6 p19 a3)
   let p21:=fun hu=>k545 hu p15 p16 p20
   let p22:=fun hu=>k440 a1 hu
   let p23:=fun hu=>k224 a3 hu
   let p24:=fun hu=>k527 hu p16 p22 p23
   let p25:=nn (fun hu=>k46 hu p21 p24)
   let p26:=fun hu=>k338 p25 hu
   let p27:=fun hu=>k467 hu
   let p28:=fun hu=>k124 p20 hu
   let p29:=nn (fun hu=>k42 hu p27 p28)
   let p30:=fun hu=>k446 a1 hu
   let p31:=nn (fun hu=>k530 p29 p21 p30 p22 p12 hu p19 a3)
   let p32:=fun hu=>k383 p31 hu
   let p33:=nn (fun hu=>k528 p14 hu p29 p21 p22 a3)
   let p34:=fun hu=>k165 p33 hu
   let p35:=fun hu=>k159 p33 hu
   k539 p0 p26 p16 p32 p34 p35 p6 a2 a3
  have k547:c 50 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k546 hu a0 a1 a2)
   let p1:=fun hu=>k301 hu p0
   let p2:=fun hu=>k532 hu a1 a2
   let p3:=fun hu=>k351 hu a0
   let p4:=nn (fun hu=>k50 p2 p3 hu)
   let p5:=fun hu=>k305 hu p4
   let p6:=nn (fun hu=>k35 hu p1 p5)
   let p7:=fun hu=>k309 p6 hu
   let p8:=fun hu=>k466 hu
   let p9:=nn (fun hu=>k544 hu a0 a1 a2)
   let p10:=fun hu=>k266 p9 hu
   let p11:=fun hu=>k230 a2 hu
   let p12:=nn (fun hu=>k102 hu p10 p11)
   let p13:=fun hu=>k202 hu p12
   let p14:=fun hu=>k200 hu p0
   let p15:=nn (fun hu=>k14 p13 p14 hu)
   let p16:=fun hu=>k198 p15 hu
   let p17:=nn (fun hu=>k26 hu p8 p16)
   let p18:=fun hu=>k270 p17 hu
   let p19:=fun hu=>k319 hu p0
   let p20:=nn (fun hu=>k41 p18 p19 hu)
   let p21:=fun hu=>k323 p20 hu
   let p22:=nn (fun hu=>k89 p7 hu p21)
   let p23:=fun hu=>k384 hu p22
   let p24:=fun hu=>k346 p4 hu
   let p25:=nn (fun hu=>k62 hu p23 p24)
   let p26:=fun hu=>k167 hu p25
   let p27:=fun hu=>k461 hu
   let p28:=fun hu=>k139 hu p20
   let p29:=nn (fun hu=>k4 hu p27 p28)
   let p30:=fun hu=>k136 p29 hu
   let p31:=fun hu=>k217 hu p22
   let p32:=nn (fun hu=>k16 p30 p31 hu)
   let p33:=fun hu=>k160 hu p32
   let p34:=nn (fun hu=>k7 p26 hu p33)
   let p35:=fun hu=>k162 p34 hu
   let p36:=fun hu=>k386 p25 hu
   let p37:=fun hu=>k440 a0 hu
   let p38:=nn (fun hu=>k99 p36 p37 hu)
   let p39:=fun hu=>k343 hu p38
   let p40:=nn (fun hu=>k46 hu p35 p39)
   let p41:=fun hu=>k224 a2 hu
   let p42:=fun hu=>k511 hu p35 p36 p41
   let p43:=fun hu=>k165 p34 hu
   let p44:=fun hu=>k349 p4 hu
   let p45:=fun hu=>k227 a2 hu
   let p46:=nn (fun hu=>k538 p0 p13 hu p42 p43 p31 p44 p2 p45)
   k338 p40 p46
  have k548:c 37 = 0 → c 5 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 a1 hu
   let p1:=fun hu=>k162 a1 hu
   let p2:=fun hu=>k547 hu a2 a3
   let p3:=fun hu=>k444 hu a2
   let p4:=nn (fun hu=>k93 hu p2 p3)
   let p5:=fun hu=>k439 p4 hu
   let p6:=fun hu=>k224 a3 hu
   let p7:=fun hu=>k511 hu p1 p5 p6
   let p8:=fun hu=>k338 hu a0
   let p9:=nn (fun hu=>k46 p8 p1 hu)
   let p10:=fun hu=>k337 p9 hu
   let p11:=nn (fun hu=>k58 p7 hu p10)
   let p12:=fun hu=>k377 p11 hu
   let p13:=fun hu=>k227 a3 hu
   let p14:=nn (fun hu=>k77 hu p12 p13)
   let p15:=fun hu=>k392 a0 hu
   let p16:=fun hu=>k380 p11 hu
   let p17:=nn (fun hu=>k117 p15 p16 hu)
   let p18:=fun hu=>k504 p14 hu p6 p3 p17
   let p19:=nn (fun hu=>k62 hu p0 p18)
   let p20:=fun hu=>k532 hu a2 a3
   let p21:=fun hu=>k438 hu p17
   let p22:=nn (fun hu=>k510 p14 hu p20 p21)
   let p23:=fun hu=>k310 p22 hu
   let p24:=fun hu=>k306 hu p14
   let p25:=fun hu=>k368 hu a0
   let p26:=fun hu=>k469 hu
   let p27:=fun hu=>k165 a1 hu
   let p28:=nn (fun hu=>k56 p25 p27 hu)
   let p29:=fun hu=>k372 p28 hu
   let p30:=nn (fun hu=>k78 hu p26 p29)
   let p31:=fun hu=>k212 hu p30
   k514 p19 p23 p24 p13 p25 p31 p17
  have k549:c 30 = 2 → c 5 = 1 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k548 hu a1 a3 a4
   let p1:=fun hu=>k162 a1 hu
   let p2:=fun hu=>k168 a1 hu
   let p3:=fun hu=>k346 a0 hu
   let p4:=nn (fun hu=>k62 hu p2 p3)
   let p5:=fun hu=>k386 p4 hu
   let p6:=fun hu=>k224 a4 hu
   let p7:=fun hu=>k511 hu p1 p5 p6
   let p8:=fun hu=>k383 p4 hu
   let p9:=fun hu=>k165 a1 hu
   let p10:=fun hu=>k159 a1 hu
   k539 a2 p0 p7 p8 p9 p10 a0 a3 a4
  have k550:c 49 = 2 → c 23 ≠ 1 → c 10 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k35 hu a1 p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=nn (fun hu=>k43 p2 hu a3)
   let p4:=fun hu=>k319 hu p3
   let p5:=fun hu=>k323 hu a0
   let p6:=nn (fun hu=>k41 hu p4 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k466 hu
   let p9:=fun hu=>k200 hu p3
   let p10:=nn (fun hu=>k14 a2 p9 hu)
   let p11:=fun hu=>k198 p10 hu
   k26 p7 p8 p11
  have k551:c 58 = 1 → c 15 ≠ 2 → c 39 ≠ 0 → c 44 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k181 hu a0
   let p2:=nn (fun hu=>k12 p0 p1 hu)
   let p3:=fun hu=>k180 p2 hu
   let p4:=nn (fun hu=>k27 hu a4 p3)
   let p5:=fun hu=>k170 hu p4
   let p6:=fun hu=>k491 hu a1 a2 a4 p5
   let p7:=fun hu=>k176 hu a0
   let p8:=nn (fun hu=>k11 p5 p7 hu)
   let p9:=fun hu=>k174 p8 hu
   let p10:=nn (fun hu=>k88 hu p6 p9)
   let p11:=fun hu=>k357 hu p10
   let p12:=nn (fun hu=>k54 p11 a5 hu)
   let p13:=fun hu=>k492 hu p6 a1 a2 a4 p11
   let p14:=nn (fun hu=>k80 a3 p13 hu)
   k356 p12 p14
  have k552:c 39 ≠ 0 → c 44 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → c 58 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k72 a0 a5 hu)
   let p1:=fun hu=>k240 hu p0
   let p2:=fun hu=>k551 hu p1 a0 a1 a2 a3
   let p3:=nn (fun hu=>k108 hu p2 a4)
   let p4:=fun hu=>k360 hu p3
   let p5:=nn (fun hu=>k54 p4 a3 hu)
   let p6:=fun hu=>k175 hu p3
   let p7:=fun hu=>k491 hu p1 a0 a2 p6
   let p8:=fun hu=>k492 hu p7 p1 a0 a2 p4
   let p9:=nn (fun hu=>k80 a1 p8 hu)
   k356 p5 p9
  have k553:c 44 = 1 → c 45 ≠ 0 → c 43 ≠ 0 → c 40 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k408 hu a0
   let p1:=nn (fun hu=>k76 hu p0 a3)
   let p2:=fun hu=>k419 hu a0
   let p3:=nn (fun hu=>k79 a2 p2 hu)
   let p4:=fun hu=>k281 hu p3
   k482 p1 a1 a4 p4
  have k554:c 44 = 2 → c 43 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → c 58 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k54 hu a3 p0)
   let p2:=fun hu=>k360 p1 hu
   let p3:=nn (fun hu=>k108 p2 hu a4)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k357 p1 hu
   let p6:=fun hu=>k420 hu a0
   let p7:=nn (fun hu=>k79 a1 hu p6)
   let p8:=fun hu=>k422 p7 hu
   let p9:=nn (fun hu=>k88 p5 p8 hu)
   let p10:=fun hu=>k174 hu p9
   let p11:=nn (fun hu=>k11 hu p4 p10)
   let p12:=fun hu=>k170 p11 hu
   let p13:=fun hu=>k463 hu
   let p14:=fun hu=>k181 hu p3
   let p15:=nn (fun hu=>k12 p13 p14 hu)
   let p16:=fun hu=>k180 p15 hu
   k27 p12 a2 p16
  have k555:c 47 = 2 → c 64 ≠ 1 → c 31 ≠ 1 → c 16 ≠ 1 → c 11 ≠ 2 → c 58 ≠ 2 → c 17 = 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k438 a0 hu
   let p2:=nn (fun hu=>k117 hu a1 p1)
   let p3:=fun hu=>k451 hu p2
   let p4:=fun hu=>k254 a6 hu
   let p5:=nn (fun hu=>k31 hu p4 a7)
   let p6:=fun hu=>k120 hu p5
   let p7:=fun hu=>k130 hu a0
   let p8:=nn (fun hu=>k2 p6 hu p7)
   let p9:=fun hu=>k132 p8 hu
   let p10:=nn (fun hu=>k96 p3 p9 hu)
   let p11:=fun hu=>k252 hu p10
   let p12:=nn (fun hu=>k23 hu a3 p11)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k468 hu
   let p15:=nn (fun hu=>k61 p13 p14 hu)
   let p16:=fun hu=>k233 hu p15
   let p17:=nn (fun hu=>k20 p0 hu p16)
   let p18:=fun hu=>k235 p17 hu
   let p19:=fun hu=>k465 hu
   let p20:=nn (fun hu=>k529 a0 p6 hu a7)
   let p21:=fun hu=>k459 hu p20
   let p22:=nn (fun hu=>k111 p19 p21 hu)
   let p23:=fun hu=>k454 hu p22
   let p24:=nn (fun hu=>k97 hu p18 p23)
   let p25:=fun hu=>k424 hu p24
   let p26:=fun hu=>k207 hu p12
   let p27:=nn (fun hu=>k15 p26 hu a4)
   let p28:=fun hu=>k209 p27 hu
   let p29:=fun hu=>k260 a6 hu
   let p30:=nn (fun hu=>k552 hu p25 p28 a2 a5 p29)
   let p31:=fun hu=>k404 p30 hu
   let p32:=fun hu=>k401 p30 hu
   let p33:=fun hu=>k554 hu p32 p28 a2 a5
   let p34:=nn (fun hu=>k80 p25 hu p33)
   let p35:=fun hu=>k408 hu p34
   let p36:=fun hu=>k413 hu p22
   let p37:=nn (fun hu=>k76 hu p35 p36)
   let p38:=fun hu=>k276 hu p37
   let p39:=fun hu=>k419 hu p34
   let p40:=nn (fun hu=>k79 p32 p39 hu)
   let p41:=fun hu=>k281 hu p40
   let p42:=nn (fun hu=>k29 p38 hu p41)
   let p43:=fun hu=>k286 p42 hu
   let p44:=fun hu=>k134 p8 hu
   let p45:=nn (fun hu=>k553 p34 hu p32 p36 p44)
   let p46:=fun hu=>k312 hu p45
   let p47:=fun hu=>k231 p17 hu
   let p48:=nn (fun hu=>k39 p46 p47 hu)
   let p49:=fun hu=>k317 p48 hu
   k113 p31 p43 p49
  have k556:c 49 = 0 → c 5 = 1 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k532 hu a3 a4
   let p1:=fun hu=>k549 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k348 p2 hu
   let p4:=fun hu=>k548 hu a1 a3 a4
   let p5:=fun hu=>k263 a2 hu
   let p6:=fun hu=>k216 hu a0
   let p7:=fun hu=>k159 a1 hu
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k213 p8 hu
   let p10:=nn (fun hu=>k78 hu p5 p9)
   let p11:=fun hu=>k371 hu p10
   let p12:=fun hu=>k165 a1 hu
   let p13:=nn (fun hu=>k56 p11 p12 hu)
   let p14:=fun hu=>k370 p13 hu
   let p15:=nn (fun hu=>k66 p4 hu p14)
   let p16:=fun hu=>k393 p15 hu
   let p17:=fun hu=>k353 hu p15
   let p18:=fun hu=>k248 hu p15
   let p19:=fun hu=>k211 hu p13
   let p20:=fun hu=>k383 hu a0
   let p21:=fun hu=>k168 a1 hu
   let p22:=nn (fun hu=>k62 p20 p21 hu)
   let p23:=fun hu=>k391 p22 hu
   let p24:=fun hu=>k296 hu a3
   let p25:=fun hu=>k555 hu p16 p17 p18 p19 p23 a2 p24
   let p26:=nn (fun hu=>k85 hu p3 p25)
   let p27:=fun hu=>k414 hu p26
   let p28:=fun hu=>k227 a4 hu
   let p29:=nn (fun hu=>k77 p27 hu p28)
   let p30:=fun hu=>k224 a4 hu
   let p31:=fun hu=>k444 hu a3
   let p32:=fun hu=>k436 p26 hu
   let p33:=nn (fun hu=>k117 p32 p16 hu)
   k505 p29 p22 p30 p31 p33
  have k557:c 47 ≠ 2 → c 36 ≠ 0 → c 64 ≠ 1 → c 30 ≠ 2 → c 10 ≠ 0 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k532 hu a5 a6
   let p1:=nn (fun hu=>k50 p0 hu a3)
   let p2:=fun hu=>k348 p1 hu
   let p3:=nn (fun hu=>k85 hu p2 a0)
   let p4:=fun hu=>k436 p3 hu
   let p5:=fun hu=>k304 hu p1
   let p6:=fun hu=>k510 hu p5 p0 a0
   let p7:=fun hu=>k227 a6 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k345 p1 hu
   let p10:=nn (fun hu=>k62 a1 p9 hu)
   let p11:=fun hu=>k224 a6 hu
   let p12:=fun hu=>k444 hu a5
   let p13:=fun hu=>k505 p8 p10 p11 p12 hu
   k117 p4 a2 p13
  have k558:c 25 = 0 → c 10 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=nn (fun hu=>k43 p0 hu a2)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k270 hu a0
   let p4:=fun hu=>k466 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k198 hu p5
   k14 a1 p2 p6
  have k559:c 4 = 2 → c 57 ≠ 0 → c 32 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k105 hu a3 p0)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k157 a0 hu
   let p4:=nn (fun hu=>k107 a1 hu p3)
   let p5:=fun hu=>k364 hu p4
   k55 p2 p5 a2
  have k560:c 21 = 1 → c 24 ≠ 1 → c 9 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k82 hu p0 a3)
   let p2:=fun hu=>k312 hu p1
   let p3:=fun hu=>k186 hu a0
   let p4:=nn (fun hu=>k13 a2 p3 hu)
   let p5:=fun hu=>k190 p4 hu
   k39 p2 a1 p5
  have k561:c 37 = 1 → c 11 ≠ 2 → c 45 ≠ 2 → c 64 ≠ 2 → c 47 ≠ 1 → c 17 = 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k462 hu
   let p1:=fun hu=>k254 a5 hu
   let p2:=nn (fun hu=>k31 hu p1 a6)
   let p3:=fun hu=>k120 hu p2
   let p4:=fun hu=>k393 a0 hu
   let p5:=nn (fun hu=>k117 hu p4 a3)
   let p6:=fun hu=>k436 hu p5
   let p7:=nn (fun hu=>k85 p6 a4 hu)
   let p8:=fun hu=>k130 hu p7
   let p9:=nn (fun hu=>k2 p3 hu p8)
   let p10:=fun hu=>k134 p9 hu
   let p11:=fun hu=>k464 hu
   let p12:=fun hu=>k248 hu a0
   let p13:=fun hu=>k451 hu p5
   let p14:=fun hu=>k132 p9 hu
   let p15:=nn (fun hu=>k96 p13 p14 hu)
   let p16:=fun hu=>k252 hu p15
   let p17:=nn (fun hu=>k23 hu p12 p16)
   let p18:=fun hu=>k245 p17 hu
   let p19:=fun hu=>k468 hu
   let p20:=nn (fun hu=>k61 p18 p19 hu)
   let p21:=fun hu=>k233 hu p20
   let p22:=nn (fun hu=>k20 p11 hu p21)
   let p23:=fun hu=>k231 p22 hu
   let p24:=fun hu=>k353 hu a0
   let p25:=nn (fun hu=>k555 p7 p4 p24 p12 a1 hu a5 a6)
   let p26:=fun hu=>k362 hu p25
   let p27:=nn (fun hu=>k54 hu p24 p26)
   let p28:=fun hu=>k191 hu p27
   let p29:=fun hu=>k560 hu p23 p28 a2
   let p30:=fun hu=>k293 hu p25
   let p31:=nn (fun hu=>k30 hu p29 p30)
   let p32:=fun hu=>k150 hu p31
   let p33:=fun hu=>k463 hu
   let p34:=fun hu=>k182 hu p25
   let p35:=nn (fun hu=>k12 p33 hu p34)
   let p36:=fun hu=>k148 hu p35
   let p37:=nn (fun hu=>k6 p32 p36 hu)
   let p38:=fun hu=>k155 p37 hu
   let p39:=nn (fun hu=>k105 hu p10 p38)
   let p40:=fun hu=>k363 hu p39
   let p41:=fun hu=>k465 hu
   let p42:=nn (fun hu=>k529 p7 p3 hu a6)
   let p43:=fun hu=>k459 hu p42
   let p44:=nn (fun hu=>k111 p41 p43 hu)
   let p45:=fun hu=>k367 hu p44
   let p46:=nn (fun hu=>k55 p40 hu p45)
   let p47:=fun hu=>k144 hu p46
   let p48:=nn (fun hu=>k559 p37 hu p45 p10)
   let p49:=fun hu=>k275 hu p48
   let p50:=fun hu=>k179 p35 hu
   let p51:=nn (fun hu=>k27 p49 p50 hu)
   let p52:=fun hu=>k143 hu p51
   k5 p0 p47 p52
  have k562:c 5 = 1 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k548 hu a0 a2 a3
   let p1:=fun hu=>k263 a1 hu
   let p2:=fun hu=>k461 hu
   let p3:=fun hu=>k266 a1 hu
   let p4:=fun hu=>k230 a3 hu
   let p5:=nn (fun hu=>k102 hu p3 p4)
   let p6:=fun hu=>k202 hu p5
   let p7:=fun hu=>k221 a3 hu
   let p8:=fun hu=>k558 hu p6 p7
   let p9:=fun hu=>k556 hu a0 a1 a2 a3
   let p10:=fun hu=>k532 hu a2 a3
   let p11:=fun hu=>k549 hu a0 a1 a2 a3
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k304 hu p12
   let p14:=fun hu=>k550 hu p13 p6 p7
   let p15:=nn (fun hu=>k89 p9 hu p14)
   let p16:=fun hu=>k322 hu p15
   let p17:=nn (fun hu=>k41 p8 p16 hu)
   let p18:=fun hu=>k139 hu p17
   let p19:=nn (fun hu=>k4 hu p2 p18)
   let p20:=fun hu=>k136 p19 hu
   let p21:=fun hu=>k159 a0 hu
   let p22:=nn (fun hu=>k16 p20 p21 hu)
   let p23:=fun hu=>k213 p22 hu
   let p24:=nn (fun hu=>k78 hu p1 p23)
   let p25:=fun hu=>k371 hu p24
   let p26:=fun hu=>k165 a0 hu
   let p27:=nn (fun hu=>k56 p25 p26 hu)
   let p28:=fun hu=>k211 hu p27
   let p29:=fun hu=>k215 p22 hu
   let p30:=fun hu=>k547 hu a2 a3
   let p31:=fun hu=>k444 hu a2
   let p32:=nn (fun hu=>k93 hu p30 p31)
   let p33:=fun hu=>k439 p32 hu
   let p34:=fun hu=>k8 hu a0
   let p35:=fun hu=>k224 a3 hu
   let p36:=fun hu=>k512 p15 p33 p10 p34 p8 p20 p35 hu
   let p37:=fun hu=>k348 p12 hu
   let p38:=fun hu=>k296 hu a2
   let p39:=fun hu=>k561 hu p28 p29 p36 p37 a1 p38
   let p40:=fun hu=>k370 p27 hu
   k66 p0 p39 p40
  have k563:c 29 ≠ 1 → c 34 ≠ 1 → c 29 ≠ 0 → c 53 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a0 a3 a4
   let p1:=nn (fun hu=>k46 a2 a0 hu)
   let p2:=fun hu=>k337 p1 hu
   k58 p0 a1 p2
  have k564:c 29 = 1 → c 36 ≠ 0 → c 49 ≠ 2 → c 22 ≠ 1 → c 53 ≠ 0 → c 62 = 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=nn (fun hu=>k99 a4 p0 hu)
   let p2:=fun hu=>k388 hu p1
   let p3:=nn (fun hu=>k62 a1 hu p2)
   let p4:=nn (fun hu=>k519 a5 a3 a0 a1 hu a6)
   let p5:=fun hu=>k309 p4 hu
   let p6:=nn (fun hu=>k89 p5 hu a2)
   k384 p3 p6
  have k565:c 12 = 2 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k562 hu a1 a2 a3
   let p1:=fun hu=>k160 hu a0
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k218 a0 hu
   let p5:=fun hu=>k254 a1 hu
   let p6:=fun hu=>k547 hu a2 a3
   let p7:=fun hu=>k444 hu a2
   let p8:=nn (fun hu=>k93 hu p6 p7)
   let p9:=fun hu=>k439 p8 hu
   let p10:=fun hu=>k227 a3 hu
   let p11:=fun hu=>k564 hu p3 p4 p5 p9 a2 p10
   let p12:=fun hu=>k161 p2 hu
   let p13:=fun hu=>k224 a3 hu
   let p14:=nn (fun hu=>k563 p11 hu p12 p9 p13)
   let p15:=fun hu=>k380 p14 hu
   let p16:=nn (fun hu=>k46 p12 p11 hu)
   let p17:=fun hu=>k511 hu p11 p9 p13
   let p18:=nn (fun hu=>k527 p16 p17 hu p13)
   let p19:=fun hu=>k387 hu p18
   let p20:=nn (fun hu=>k62 p3 p19 hu)
   let p21:=fun hu=>k346 hu p20
   let p22:=fun hu=>k266 a1 hu
   let p23:=fun hu=>k230 a3 hu
   let p24:=nn (fun hu=>k102 hu p22 p23)
   let p25:=fun hu=>k202 hu p24
   let p26:=nn (fun hu=>k557 hu p3 p15 p21 p25 a2 a3)
   let p27:=fun hu=>k377 p14 hu
   let p28:=nn (fun hu=>k77 hu p27 p10)
   let p29:=fun hu=>k504 p28 p20 p13 p7 hu
   let p30:=nn (fun hu=>k117 hu p15 p29)
   let p31:=fun hu=>k392 hu p30
   let p32:=fun hu=>k340 p16 hu
   let p33:=nn (fun hu=>k66 p31 hu p32)
   let p34:=fun hu=>k353 hu p33
   let p35:=fun hu=>k248 hu p33
   let p36:=fun hu=>k391 p20 hu
   let p37:=fun hu=>k296 hu a2
   let p38:=nn (fun hu=>k555 p26 p15 p34 p35 hu p36 a1 p37)
   let p39:=fun hu=>k164 p2 hu
   let p40:=fun hu=>k369 hu p33
   let p41:=nn (fun hu=>k56 p39 p40 hu)
   k211 p38 p41
  have k566:c 29 ≠ 1 → c 5 = 0 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 a1 hu
   let p1:=fun hu=>k161 a1 hu
   let p2:=fun hu=>k547 hu a3 a4
   let p3:=fun hu=>k444 hu a3
   let p4:=nn (fun hu=>k93 hu p2 p3)
   let p5:=fun hu=>k439 p4 hu
   let p6:=fun hu=>k224 a4 hu
   let p7:=nn (fun hu=>k563 a0 hu p1 p5 p6)
   let p8:=fun hu=>k380 p7 hu
   let p9:=nn (fun hu=>k46 p1 a0 hu)
   let p10:=fun hu=>k511 hu a0 p5 p6
   let p11:=nn (fun hu=>k527 p9 p10 hu p6)
   let p12:=fun hu=>k387 hu p11
   let p13:=nn (fun hu=>k62 p0 p12 hu)
   let p14:=fun hu=>k346 hu p13
   let p15:=fun hu=>k266 a2 hu
   let p16:=fun hu=>k230 a4 hu
   let p17:=nn (fun hu=>k102 hu p15 p16)
   let p18:=fun hu=>k202 hu p17
   let p19:=nn (fun hu=>k557 hu p0 p8 p14 p18 a3 a4)
   let p20:=fun hu=>k377 p7 hu
   let p21:=fun hu=>k227 a4 hu
   let p22:=nn (fun hu=>k77 hu p20 p21)
   let p23:=fun hu=>k504 p22 p13 p6 p3 hu
   let p24:=nn (fun hu=>k117 hu p8 p23)
   let p25:=fun hu=>k392 hu p24
   let p26:=fun hu=>k340 p9 hu
   let p27:=nn (fun hu=>k66 p25 hu p26)
   let p28:=fun hu=>k353 hu p27
   let p29:=fun hu=>k248 hu p27
   let p30:=fun hu=>k391 p13 hu
   let p31:=fun hu=>k296 hu a3
   let p32:=nn (fun hu=>k555 p19 p8 p28 p29 hu p30 a2 p31)
   let p33:=fun hu=>k164 a1 hu
   let p34:=fun hu=>k369 hu p27
   let p35:=nn (fun hu=>k56 p33 p34 hu)
   k211 p32 p35
  have k567:c 5 = 0 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k566 hu a0 a1 a2 a3)
   let p1:=fun hu=>k167 a0 hu
   let p2:=fun hu=>k254 a1 hu
   let p3:=fun hu=>k547 hu a2 a3
   let p4:=fun hu=>k444 hu a2
   let p5:=nn (fun hu=>k93 hu p3 p4)
   let p6:=fun hu=>k439 p5 hu
   let p7:=fun hu=>k227 a3 hu
   let p8:=nn (fun hu=>k564 p0 p1 hu p2 p6 a2 p7)
   let p9:=nn (fun hu=>k519 a2 p2 p0 p1 hu p7)
   let p10:=fun hu=>k36 p9 hu
   let p11:=fun hu=>k266 a1 hu
   let p12:=fun hu=>k230 a3 hu
   let p13:=nn (fun hu=>k102 hu p11 p12)
   let p14:=fun hu=>k202 hu p13
   let p15:=fun hu=>k221 a3 hu
   k550 p8 p10 p14 p15
  have k568:c 49 = 2 → c 29 = 1 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k266 a2 hu
   let p1:=fun hu=>k230 a4 hu
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k202 hu p2
   let p4:=fun hu=>k221 a4 hu
   let p5:=nn (fun hu=>k550 a0 hu p3 p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=fun hu=>k227 a4 hu
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k414 p8 hu
   let p10:=fun hu=>k532 hu a3 a4
   let p11:=fun hu=>k304 p5 hu
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k349 p12 hu
   let p14:=nn (fun hu=>k85 p9 hu p13)
   let p15:=fun hu=>k376 hu p8
   let p16:=fun hu=>k92 hu a0
   let p17:=fun hu=>k296 hu a3
   let p18:=nn (fun hu=>k533 a2 p16 hu p12 p17 a4)
   let p19:=nn (fun hu=>k545 a1 hu p15 p18)
   k437 p14 p19
  have k569:c 49 = 1 → c 12 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a1)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k461 hu
   let p4:=fun hu=>k322 hu a0
   let p5:=nn (fun hu=>k41 a2 p4 hu)
   let p6:=fun hu=>k139 hu p5
   k4 p2 p3 p6
  have k570:c 49 = 0 → c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu a0
   let p1:=fun hu=>k532 hu a2 a3
   let p2:=fun hu=>k383 hu a0
   let p3:=fun hu=>k567 hu a1 a2 a3
   let p4:=fun hu=>k562 hu a1 a2 a3
   let p5:=nn (fun hu=>k7 p3 p4 hu)
   let p6:=fun hu=>k169 p5 hu
   let p7:=nn (fun hu=>k62 p2 hu p6)
   let p8:=fun hu=>k345 hu p7
   let p9:=nn (fun hu=>k50 p1 p8 hu)
   let p10:=fun hu=>k305 hu p9
   let p11:=nn (fun hu=>k35 p0 hu p10)
   let p12:=fun hu=>k307 p11 hu
   let p13:=fun hu=>k227 a3 hu
   let p14:=nn (fun hu=>k77 hu p12 p13)
   let p15:=fun hu=>k257 a1 hu
   let p16:=fun hu=>k535 hu p4 p9 a2 a3
   let p17:=nn (fun hu=>k42 hu p15 p16)
   let p18:=fun hu=>k254 a1 hu
   let p19:=fun hu=>k519 a2 p18 hu p2 p0 p13
   let p20:=fun hu=>k387 p7 hu
   let p21:=fun hu=>k528 hu p4 p17 p19 p20 a3
   let p22:=fun hu=>k349 p9 hu
   let p23:=nn (fun hu=>k85 hu p21 p22)
   k414 p14 p23
  have k571:c 17 = 1 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k565 hu a0 a1 a2
   let p1:=fun hu=>k266 a0 hu
   let p2:=fun hu=>k230 a2 hu
   let p3:=nn (fun hu=>k102 hu p1 p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k221 a2 hu
   let p6:=fun hu=>k558 hu p4 p5
   let p7:=fun hu=>k569 hu p0 p6
   let p8:=fun hu=>k532 hu a1 a2
   let p9:=fun hu=>k570 hu a0 a1 a2
   let p10:=nn (fun hu=>k89 p9 p7 hu)
   let p11:=nn (fun hu=>k550 p10 hu p4 p5)
   let p12:=fun hu=>k304 p11 hu
   let p13:=nn (fun hu=>k50 p8 p12 hu)
   let p14:=fun hu=>k296 hu a1
   let p15:=nn (fun hu=>k533 a0 p7 hu p13 p14 a2)
   let p16:=fun hu=>k568 p10 hu a0 a1 a2
   let p17:=fun hu=>k567 hu a0 a1 a2
   let p18:=fun hu=>k562 hu a0 a1 a2
   let p19:=nn (fun hu=>k7 p17 p18 hu)
   let p20:=fun hu=>k163 p19 hu
   let p21:=nn (fun hu=>k46 hu p16 p20)
   let p22:=fun hu=>k257 a0 hu
   let p23:=fun hu=>k535 hu p18 p13 a1 a2
   let p24:=nn (fun hu=>k42 hu p22 p23)
   let p25:=fun hu=>k326 p24 hu
   let p26:=nn (fun hu=>k509 p21 p18 p25 hu)
   let p27:=fun hu=>k249 hu p26
   let p28:=nn (fun hu=>k520 p15 p27 hu)
   let p29:=fun hu=>k307 p11 hu
   let p30:=fun hu=>k227 a2 hu
   let p31:=nn (fun hu=>k77 hu p29 p30)
   let p32:=fun hu=>k414 p31 hu
   let p33:=fun hu=>k349 p13 hu
   let p34:=nn (fun hu=>k85 p32 hu p33)
   let p35:=fun hu=>k437 p34 hu
   let p36:=fun hu=>k394 p26 hu
   let p37:=nn (fun hu=>k117 hu p35 p36)
   k451 p28 p37
  have k572:c 23 = 1 → c 29 ≠ 1 → c 49 = 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k227 a4 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k414 p2 hu
   let p4:=fun hu=>k532 hu a3 a4
   let p5:=fun hu=>k304 a0 hu
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k349 p6 hu
   let p8:=nn (fun hu=>k85 p3 hu p7)
   let p9:=fun hu=>k301 a0 hu
   let p10:=fun hu=>k571 hu a3 a4
   let p11:=fun hu=>k91 hu a2
   let p12:=fun hu=>k38 a0 hu
   let p13:=nn (fun hu=>k540 p9 p10 p11 hu p12 a4)
   let p14:=fun hu=>k159 hu p13
   let p15:=fun hu=>k467 hu
   let p16:=fun hu=>k221 a4 hu
   let p17:=nn (fun hu=>k43 hu p9 p16)
   let p18:=fun hu=>k199 hu p17
   let p19:=fun hu=>k230 a4 hu
   let p20:=fun hu=>k517 hu p18 p19
   let p21:=nn (fun hu=>k24 p20 p10 hu)
   let p22:=fun hu=>k258 p21 hu
   let p23:=nn (fun hu=>k42 hu p15 p22)
   let p24:=nn (fun hu=>k528 p8 p14 p23 a1 hu a4)
   let p25:=fun hu=>k387 hu p24
   let p26:=fun hu=>k385 hu a2
   let p27:=nn (fun hu=>k62 hu p25 p26)
   let p28:=fun hu=>k167 hu p27
   let p29:=nn (fun hu=>k7 p28 p14 hu)
   let p30:=fun hu=>k163 p29 hu
   let p31:=nn (fun hu=>k46 hu a1 p30)
   let p32:=fun hu=>k326 p23 hu
   let p33:=fun hu=>k123 hu p23
   let p34:=fun hu=>k129 hu p8
   let p35:=nn (fun hu=>k2 p33 p34 hu)
   let p36:=fun hu=>k437 p8 hu
   let p37:=fun hu=>k92 hu a2
   let p38:=fun hu=>k36 hu a0
   let p39:=fun hu=>k17 hu p13
   let p40:=fun hu=>k514 p27 p37 p38 p1 p32 p39 hu
   let p41:=nn (fun hu=>k117 hu p36 p40)
   let p42:=fun hu=>k451 hu p41
   let p43:=nn (fun hu=>k520 p35 hu p42)
   let p44:=fun hu=>k249 p43 hu
   k509 p31 p14 p32 p44
  have k573:c 17 = 0 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k547 hu a1 a2
   let p1:=fun hu=>k444 hu a1
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k445 p2 hu
   let p4:=fun hu=>k253 a0 hu
   let p5:=fun hu=>k296 hu a1
   let p6:=nn (fun hu=>k31 p4 hu p5)
   let p7:=fun hu=>k298 p6 hu
   let p8:=nn (fun hu=>k541 a0 hu a1 a2)
   let p9:=fun hu=>k435 p8 hu
   k116 p3 p7 p9
  have k574:c 49 = 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k573 hu a1 a2
   let p2:=fun hu=>k571 hu a1 a2
   let p3:=nn (fun hu=>k24 p1 p2 hu)
   let p4:=fun hu=>k258 p3 hu
   let p5:=nn (fun hu=>k42 hu p0 p4)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k471 hu
   let p8:=fun hu=>k269 p3 hu
   let p9:=nn (fun hu=>k112 hu p7 p8)
   let p10:=fun hu=>k205 hu p9
   let p11:=fun hu=>k221 a2 hu
   let p12:=nn (fun hu=>k550 a0 hu p10 p11)
   let p13:=fun hu=>k307 p12 hu
   let p14:=fun hu=>k227 a2 hu
   let p15:=nn (fun hu=>k77 hu p13 p14)
   let p16:=fun hu=>k414 p15 hu
   let p17:=fun hu=>k532 hu a1 a2
   let p18:=fun hu=>k304 p12 hu
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k349 p19 hu
   let p21:=nn (fun hu=>k85 p16 hu p20)
   let p22:=fun hu=>k129 hu p21
   let p23:=nn (fun hu=>k572 p12 hu a0 a1 a2)
   let p24:=fun hu=>k437 p21 hu
   let p25:=fun hu=>k376 hu p15
   let p26:=fun hu=>k545 p23 p24 p25 hu
   k2 p6 p22 p26
  have k575:c 41 = 0 → c 29 = 1 → c 47 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k414 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a2)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k437 p1 hu
   let p4:=fun hu=>k376 hu a0
   let p5:=fun hu=>k545 a1 p3 p4 hu
   k2 a3 p2 p5
  have k576:c 23 = 0 → c 36 ≠ 2 → c 5 ≠ 1 → c 17 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=nn (fun hu=>k536 a3 hu p0 a2 a1)
   let p2:=fun hu=>k300 a0 hu
   let p3:=nn (fun hu=>k43 p2 hu a4)
   k319 p1 p3
  have k577:c 64 ≠ 1 → c 29 = 1 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k547 hu a3 a4
   let p1:=fun hu=>k444 hu a3
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k439 p2 hu
   let p4:=fun hu=>k342 a1 hu
   let p5:=nn (fun hu=>k99 p3 p4 hu)
   let p6:=fun hu=>k388 hu p5
   let p7:=fun hu=>k162 hu a1
   let p8:=fun hu=>k541 hu a2 a3 a4
   let p9:=fun hu=>k571 hu a3 a4
   let p10:=nn (fun hu=>k24 p8 p9 hu)
   let p11:=fun hu=>k221 a4 hu
   let p12:=fun hu=>k576 hu p6 p7 p10 p11
   let p13:=fun hu=>k467 hu
   let p14:=fun hu=>k258 p10 hu
   let p15:=nn (fun hu=>k42 hu p13 p14)
   let p16:=fun hu=>k123 hu p15
   let p17:=fun hu=>k575 hu a1 a2 p16
   let p18:=fun hu=>k227 a4 hu
   let p19:=nn (fun hu=>k77 p17 hu p18)
   let p20:=fun hu=>k307 hu p19
   let p21:=nn (fun hu=>k35 p12 p20 hu)
   let p22:=fun hu=>k305 p21 hu
   let p23:=fun hu=>k471 hu
   let p24:=fun hu=>k269 p10 hu
   let p25:=nn (fun hu=>k112 hu p23 p24)
   let p26:=fun hu=>k205 hu p25
   let p27:=nn (fun hu=>k557 a2 hu a0 p22 p26 a3 a4)
   let p28:=fun hu=>k532 hu a3 a4
   let p29:=fun hu=>k167 hu p27
   let p30:=fun hu=>k324 hu p25
   let p31:=fun hu=>k469 hu
   let p32:=fun hu=>k264 p10 hu
   let p33:=nn (fun hu=>k78 hu p31 p32)
   let p34:=fun hu=>k212 hu p33
   let p35:=fun hu=>k224 a4 hu
   let p36:=fun hu=>k415 p19 hu
   let p37:=nn (fun hu=>k85 hu p36 a2)
   let p38:=fun hu=>k436 p37 hu
   let p39:=nn (fun hu=>k117 p38 a0 hu)
   let p40:=fun hu=>k512 hu p3 p28 p29 p30 p34 p35 p39
   let p41:=fun hu=>k326 p15 hu
   k514 p27 p40 p12 p18 p41 p34 p39
  have k578:c 29 = 1 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k541 hu a1 a2 a3
   let p1:=fun hu=>k571 hu a2 a3
   let p2:=nn (fun hu=>k24 p0 p1 hu)
   let p3:=fun hu=>k532 hu a2 a3
   let p4:=fun hu=>k547 hu a2 a3
   let p5:=fun hu=>k444 hu a2
   let p6:=nn (fun hu=>k93 hu p4 p5)
   let p7:=fun hu=>k439 p6 hu
   let p8:=fun hu=>k342 a0 hu
   let p9:=nn (fun hu=>k99 p7 p8 hu)
   let p10:=fun hu=>k388 hu p9
   let p11:=fun hu=>k162 hu a0
   let p12:=fun hu=>k221 a3 hu
   let p13:=fun hu=>k576 hu p10 p11 p2 p12
   let p14:=nn (fun hu=>k577 hu a0 a1 a2 a3)
   let p15:=fun hu=>k437 hu p14
   let p16:=nn (fun hu=>k85 hu p15 a1)
   let p17:=fun hu=>k414 hu p16
   let p18:=fun hu=>k227 a3 hu
   let p19:=nn (fun hu=>k77 p17 hu p18)
   let p20:=fun hu=>k307 hu p19
   let p21:=nn (fun hu=>k35 p13 p20 hu)
   let p22:=fun hu=>k305 p21 hu
   let p23:=nn (fun hu=>k50 p3 hu p22)
   let p24:=nn (fun hu=>k516 p23 p5 p8 hu)
   let p25:=fun hu=>k383 p24 hu
   let p26:=nn (fun hu=>k536 p2 hu p25 p11 p10)
   let p27:=fun hu=>k574 hu a2 a3
   let p28:=nn (fun hu=>k89 p25 hu p27)
   k322 p26 p28
  have k579:c 30 = 1 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 a0 hu
   let p1:=fun hu=>k578 hu a1 a2 a3
   let p2:=fun hu=>k304 hu a0
   let p3:=fun hu=>k51 hu a0
   let p4:=fun hu=>k510 hu p2 p3 a1
   let p5:=fun hu=>k227 a3 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k377 hu p6
   let p8:=fun hu=>k351 a0 hu
   let p9:=fun hu=>k444 hu a2
   let p10:=nn (fun hu=>k93 hu p8 p9)
   let p11:=fun hu=>k439 p10 hu
   let p12:=fun hu=>k224 a3 hu
   let p13:=nn (fun hu=>k563 p1 p7 hu p11 p12)
   let p14:=fun hu=>k161 hu p13
   let p15:=fun hu=>k467 hu
   let p16:=fun hu=>k541 hu a1 a2 a3
   let p17:=fun hu=>k571 hu a2 a3
   let p18:=nn (fun hu=>k24 p16 p17 hu)
   let p19:=fun hu=>k258 p18 hu
   let p20:=nn (fun hu=>k42 hu p15 p19)
   let p21:=fun hu=>k326 p20 hu
   let p22:=fun hu=>k338 p13 hu
   let p23:=fun hu=>k348 a0 hu
   let p24:=nn (fun hu=>k85 hu p23 a1)
   let p25:=fun hu=>k436 p24 hu
   let p26:=fun hu=>k511 hu p1 p11 p12
   let p27:=nn (fun hu=>k58 p26 p7 hu)
   let p28:=fun hu=>k381 p27 hu
   let p29:=nn (fun hu=>k117 p25 hu p28)
   let p30:=fun hu=>k393 hu p29
   let p31:=nn (fun hu=>k66 p22 p30 hu)
   let p32:=fun hu=>k370 hu p31
   let p33:=nn (fun hu=>k56 p21 hu p32)
   let p34:=fun hu=>k165 hu p33
   let p35:=nn (fun hu=>k7 p14 p34 hu)
   let p36:=fun hu=>k169 p35 hu
   let p37:=nn (fun hu=>k62 hu p0 p36)
   let p38:=fun hu=>k160 p35 hu
   let p39:=fun hu=>k471 hu
   let p40:=fun hu=>k269 p18 hu
   let p41:=nn (fun hu=>k112 hu p39 p40)
   let p42:=fun hu=>k324 hu p41
   let p43:=fun hu=>k569 hu p38 p42
   let p44:=fun hu=>k574 hu a2 a3
   let p45:=nn (fun hu=>k89 hu p43 p44)
   k383 p37 p45
  have k580:c 23 = 1 → c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k227 a3 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k414 p2 hu
   let p4:=nn (fun hu=>k85 p3 hu a1)
   let p5:=fun hu=>k310 a0 hu
   let p6:=fun hu=>k574 hu a2 a3
   let p7:=nn (fun hu=>k89 hu p5 p6)
   let p8:=fun hu=>k383 hu p7
   let p9:=fun hu=>k532 hu a2 a3
   let p10:=fun hu=>k304 a0 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k346 p11 hu
   let p13:=nn (fun hu=>k62 p8 hu p12)
   let p14:=fun hu=>k168 hu p13
   let p15:=fun hu=>k467 hu
   let p16:=fun hu=>k541 hu a1 a2 a3
   let p17:=fun hu=>k571 hu a2 a3
   let p18:=nn (fun hu=>k24 p16 p17 hu)
   let p19:=fun hu=>k258 p18 hu
   let p20:=nn (fun hu=>k42 hu p15 p19)
   let p21:=fun hu=>k578 hu a1 a2 a3
   let p22:=fun hu=>k387 p13 hu
   k528 p4 p14 p20 p21 p22 a3
  have k581:c 47 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k580 hu a0 a1 a2
   let p1:=fun hu=>k532 hu a1 a2
   let p2:=fun hu=>k579 hu a0 a1 a2
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k35 hu p0 p4)
   let p6:=fun hu=>k300 p5 hu
   let p7:=fun hu=>k221 a2 hu
   let p8:=nn (fun hu=>k43 p6 hu p7)
   let p9:=fun hu=>k471 hu
   let p10:=fun hu=>k541 hu a0 a1 a2
   let p11:=fun hu=>k571 hu a1 a2
   let p12:=nn (fun hu=>k24 p10 p11 hu)
   let p13:=fun hu=>k269 p12 hu
   let p14:=nn (fun hu=>k112 hu p9 p13)
   let p15:=fun hu=>k205 hu p14
   let p16:=fun hu=>k578 hu a0 a1 a2
   let p17:=fun hu=>k510 hu p0 p1 a0
   let p18:=fun hu=>k227 a2 hu
   let p19:=nn (fun hu=>k77 p17 hu p18)
   let p20:=fun hu=>k377 hu p19
   let p21:=fun hu=>k547 hu a1 a2
   let p22:=fun hu=>k444 hu a1
   let p23:=nn (fun hu=>k93 hu p21 p22)
   let p24:=fun hu=>k439 p23 hu
   let p25:=fun hu=>k224 a2 hu
   let p26:=nn (fun hu=>k563 p16 p20 hu p24 p25)
   let p27:=fun hu=>k338 p26 hu
   let p28:=fun hu=>k511 hu p16 p24 p25
   let p29:=fun hu=>k346 p3 hu
   let p30:=nn (fun hu=>k576 p5 p29 hu p12 p7)
   let p31:=fun hu=>k165 p30 hu
   let p32:=fun hu=>k159 p30 hu
   k538 p8 p15 p27 p28 p31 p32 a0 p1 p18
  have k582:c 31 ≠ 0 → c 61 ≠ 0 → c 6 ≠ 0 → c 21 ≠ 1 → c 44 ≠ 0 → c 52 ≠ 1 → c 19 ≠ 1 → c 31 ≠ 1 → c 40 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k54 a0 a7 hu)
   let p1:=fun hu=>k356 p0 hu
   let p2:=nn (fun hu=>k80 a4 hu p1)
   let p3:=fun hu=>k408 hu p2
   let p4:=nn (fun hu=>k76 hu p3 a8)
   let p5:=fun hu=>k276 hu p4
   let p6:=fun hu=>k490 hu a6 p1 p5 a0 a2 p3
   let p7:=nn (fun hu=>k113 a1 p6 hu)
   let p8:=fun hu=>k287 hu p7
   let p9:=nn (fun hu=>k482 p4 hu a9 p8)
   let p10:=fun hu=>k317 hu p7
   k484 p9 a3 p10 a5
  have k583:c 45 = 0 → c 43 ≠ 1 → c 61 ≠ 0 → c 21 ≠ 1 → c 52 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k484 a0 a3 hu a4)
   let p1:=fun hu=>k317 p0 hu
   let p2:=nn (fun hu=>k113 a2 hu p1)
   let p3:=fun hu=>k405 hu p2
   let p4:=nn (fun hu=>k72 hu p3 a5)
   let p5:=fun hu=>k401 p4 hu
   let p6:=fun hu=>k282 hu a0
   let p7:=fun hu=>k286 hu p2
   let p8:=nn (fun hu=>k29 p6 p7 hu)
   let p9:=fun hu=>k281 p8 hu
   k79 p5 a1 p9
  have k584:c 43 ≠ 0 → c 45 ≠ 0 → c 58 ≠ 2 → c 44 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → c 40 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k553 hu a1 a0 a6 a7
   let p1:=fun hu=>k554 hu a0 a4 a5 a2
   k80 a3 p0 p1
  have k585:c 58 ≠ 2 → c 21 ≠ 1 → c 44 ≠ 0 → c 52 ≠ 1 → c 19 ≠ 1 → c 31 ≠ 1 → c 45 ≠ 2 → c 15 ≠ 1 → c 58 ≠ 0 → c 40 ≠ 2 → c 56 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k470 hu
   let p1:=fun hu=>k463 hu
   let p2:=nn (fun hu=>k108 a8 hu a0)
   let p3:=fun hu=>k181 hu p2
   let p4:=nn (fun hu=>k12 p1 p3 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=nn (fun hu=>k27 hu a4 p5)
   let p7:=fun hu=>k237 hu p6
   let p8:=nn (fun hu=>k21 p7 a7 hu)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k84 hu p0 p9)
   let p11:=fun hu=>k431 p10 hu
   let p12:=fun hu=>k170 hu p6
   let p13:=nn (fun hu=>k582 hu p11 p12 a1 a2 a3 a4 a5 a9 a10)
   let p14:=fun hu=>k357 p13 hu
   let p15:=fun hu=>k176 hu p2
   let p16:=nn (fun hu=>k11 p12 p15 hu)
   let p17:=fun hu=>k174 p16 hu
   let p18:=nn (fun hu=>k88 p14 hu p17)
   let p19:=fun hu=>k422 hu p18
   let p20:=fun hu=>k583 hu p19 p11 a1 a3 a11
   let p21:=nn (fun hu=>k584 hu p20 a0 a2 a4 a5 a9 a10)
   let p22:=fun hu=>k401 hu p21
   let p23:=nn (fun hu=>k552 p22 a2 a4 a5 a0 hu)
   let p24:=fun hu=>k405 p23 hu
   let p25:=fun hu=>k279 hu p21
   let p26:=nn (fun hu=>k82 p20 hu a6)
   let p27:=fun hu=>k283 hu p26
   let p28:=nn (fun hu=>k29 p25 p27 hu)
   let p29:=fun hu=>k287 p28 hu
   k113 p11 p24 p29
  have k586:c 36 ≠ 2 → c 62 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu
   let p1:=fun hu=>k467 hu
   let p2:=fun hu=>k573 hu a1 a2
   let p3:=fun hu=>k571 hu a1 a2
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   let p5:=fun hu=>k258 p4 hu
   let p6:=nn (fun hu=>k42 hu p1 p5)
   let p7:=fun hu=>k123 hu p6
   let p8:=nn (fun hu=>k581 hu a1 a2)
   let p9:=fun hu=>k130 hu p8
   let p10:=nn (fun hu=>k2 p7 hu p9)
   let p11:=fun hu=>k134 p10 hu
   let p12:=fun hu=>k464 hu
   let p13:=fun hu=>k532 hu a1 a2
   let p14:=fun hu=>k349 hu p8
   let p15:=nn (fun hu=>k50 p13 hu p14)
   let p16:=fun hu=>k345 p15 hu
   let p17:=nn (fun hu=>k62 hu p16 a0)
   let p18:=fun hu=>k383 p17 hu
   let p19:=fun hu=>k574 hu a1 a2
   let p20:=nn (fun hu=>k89 p18 hu p19)
   let p21:=fun hu=>k322 hu p20
   let p22:=nn (fun hu=>k536 p4 p21 p18 hu a0)
   let p23:=fun hu=>k548 hu p22 a1 a2
   let p24:=fun hu=>k326 p6 hu
   let p25:=fun hu=>k165 p22 hu
   let p26:=nn (fun hu=>k56 p24 p25 hu)
   let p27:=fun hu=>k370 p26 hu
   let p28:=nn (fun hu=>k66 p23 hu p27)
   let p29:=fun hu=>k248 hu p28
   let p30:=fun hu=>k393 p28 hu
   let p31:=fun hu=>k438 p8 hu
   let p32:=nn (fun hu=>k117 hu p30 p31)
   let p33:=fun hu=>k451 hu p32
   let p34:=fun hu=>k547 hu a1 a2
   let p35:=fun hu=>k444 hu a1
   let p36:=nn (fun hu=>k93 hu p34 p35)
   let p37:=fun hu=>k445 p36 hu
   let p38:=fun hu=>k435 p8 hu
   let p39:=nn (fun hu=>k116 p37 hu p38)
   let p40:=fun hu=>k449 hu p39
   let p41:=nn (fun hu=>k96 p33 p40 hu)
   let p42:=fun hu=>k252 hu p41
   let p43:=nn (fun hu=>k23 hu p29 p42)
   let p44:=fun hu=>k245 p43 hu
   let p45:=fun hu=>k468 hu
   let p46:=nn (fun hu=>k61 p44 p45 hu)
   let p47:=fun hu=>k233 hu p46
   let p48:=nn (fun hu=>k20 p12 hu p47)
   let p49:=fun hu=>k231 p48 hu
   let p50:=fun hu=>k235 p48 hu
   let p51:=fun hu=>k465 hu
   let p52:=fun hu=>k459 hu p39
   let p53:=nn (fun hu=>k111 p51 p52 hu)
   let p54:=fun hu=>k454 hu p53
   let p55:=nn (fun hu=>k97 hu p50 p54)
   let p56:=fun hu=>k194 hu p55
   let p57:=fun hu=>k471 hu
   let p58:=fun hu=>k269 p4 hu
   let p59:=nn (fun hu=>k112 hu p57 p58)
   let p60:=fun hu=>k324 hu p59
   let p61:=nn (fun hu=>k569 p20 hu p60)
   let p62:=fun hu=>k215 p61 hu
   let p63:=fun hu=>k560 hu p49 p56 p62
   let p64:=fun hu=>k424 hu p55
   let p65:=fun hu=>k207 hu p43
   let p66:=fun hu=>k211 hu p26
   let p67:=nn (fun hu=>k15 p65 hu p66)
   let p68:=fun hu=>k209 p67 hu
   let p69:=fun hu=>k353 hu p28
   let p70:=fun hu=>k243 hu p20
   let p71:=fun hu=>k389 p17 hu
   let p72:=fun hu=>k413 hu p53
   let p73:=fun hu=>k261 p4 hu
   let p74:=nn (fun hu=>k585 hu p63 p64 p50 p68 p69 p62 p70 p71 p72 p11 p73)
   let p75:=fun hu=>k293 hu p74
   let p76:=nn (fun hu=>k30 hu p63 p75)
   let p77:=fun hu=>k150 hu p76
   let p78:=fun hu=>k463 hu
   let p79:=fun hu=>k182 hu p74
   let p80:=nn (fun hu=>k12 p78 hu p79)
   let p81:=fun hu=>k148 hu p80
   let p82:=nn (fun hu=>k6 p77 p81 hu)
   let p83:=fun hu=>k155 p82 hu
   let p84:=nn (fun hu=>k105 hu p11 p83)
   let p85:=fun hu=>k363 hu p84
   let p86:=fun hu=>k367 hu p53
   let p87:=nn (fun hu=>k55 p85 hu p86)
   let p88:=fun hu=>k144 hu p87
   let p89:=nn (fun hu=>k559 p82 hu p86 p11)
   let p90:=fun hu=>k275 hu p89
   let p91:=nn (fun hu=>k27 p90 p68 hu)
   let p92:=fun hu=>k143 hu p91
   k5 p0 p88 p92
  have k587:c 19 = 2 → c 19 ≠ 1 → c 31 ≠ 1 → c 44 ≠ 0 → c 52 ≠ 1 → c 21 ≠ 1 → c 58 ≠ 2 → c 40 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k180 hu a0
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k108 hu p3 a6)
   let p5:=fun hu=>k175 hu p4
   let p6:=fun hu=>k172 hu a0
   let p7:=nn (fun hu=>k11 p5 hu p6)
   let p8:=fun hu=>k173 p7 hu
   let p9:=fun hu=>k238 hu a0
   let p10:=fun hu=>k360 hu p4
   let p11:=nn (fun hu=>k582 p10 hu p5 a5 a3 a4 a1 a2 a7 a8)
   let p12:=fun hu=>k404 hu p11
   let p13:=fun hu=>k492 hu p8 p9 p12 a1 p10
   let p14:=nn (fun hu=>k54 p10 a2 hu)
   let p15:=fun hu=>k356 p14 hu
   k80 a3 p13 p15
  have k588:c 61 = 0 → c 15 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k404 hu a0
   let p1:=nn (fun hu=>k72 p0 hu a2)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k431 hu a0
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k242 hu p5
   k21 a1 p2 p6
  have k589:c 37 = 1 → c 44 ≠ 0 → c 52 ≠ 1 → c 21 ≠ 1 → c 58 ≠ 2 → c 40 ≠ 2 → c 56 ≠ 1 → c 51 ≠ 1 → c 64 ≠ 2 → c 33 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k393 a0 hu
   let p2:=nn (fun hu=>k117 hu p1 a8)
   let p3:=fun hu=>k451 hu p2
   let p4:=nn (fun hu=>k96 p3 a7 hu)
   let p5:=fun hu=>k252 hu p4
   let p6:=nn (fun hu=>k23 hu p0 p5)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k369 hu a0
   let p9:=nn (fun hu=>k56 a9 p8 hu)
   let p10:=fun hu=>k211 hu p9
   let p11:=nn (fun hu=>k15 p7 hu p10)
   let p12:=fun hu=>k209 p11 hu
   let p13:=fun hu=>k353 hu a0
   let p14:=fun hu=>k587 hu p12 p13 a1 a2 a3 a4 a5 a6
   let p15:=nn (fun hu=>k27 hu p12 p14)
   let p16:=fun hu=>k237 hu p15
   let p17:=fun hu=>k588 hu p16 a10
   let p18:=fun hu=>k170 hu p15
   let p19:=nn (fun hu=>k582 hu p17 p18 a3 a1 a2 p12 p13 a5 a6)
   let p20:=fun hu=>k357 p19 hu
   let p21:=fun hu=>k360 p19 hu
   let p22:=nn (fun hu=>k108 p21 hu a4)
   let p23:=fun hu=>k176 hu p22
   let p24:=nn (fun hu=>k11 p18 p23 hu)
   let p25:=fun hu=>k174 p24 hu
   let p26:=nn (fun hu=>k88 p20 hu p25)
   let p27:=fun hu=>k422 hu p26
   let p28:=fun hu=>k583 hu p27 p17 a3 a2 a10
   let p29:=nn (fun hu=>k584 hu p28 a4 a1 p12 p13 a5 a6)
   let p30:=fun hu=>k279 hu p29
   let p31:=fun hu=>k401 hu p29
   let p32:=nn (fun hu=>k491 p26 hu p31 p12 p18)
   let p33:=fun hu=>k22 hu p32
   let p34:=nn (fun hu=>k585 a4 a3 a1 a2 p12 p13 hu p33 p21 a5 a6 a10)
   let p35:=fun hu=>k284 hu p34
   let p36:=nn (fun hu=>k29 p30 hu p35)
   let p37:=fun hu=>k482 hu p28 a6 p35
   let p38:=nn (fun hu=>k76 p37 hu a5)
   k277 p36 p38
  have k590:c 37 = 2 → c 29 ≠ 1 → c 5 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k46 hu a1 p0)
   let p2:=fun hu=>k161 hu p1
   let p3:=fun hu=>k370 hu a0
   let p4:=nn (fun hu=>k56 a3 hu p3)
   let p5:=fun hu=>k165 hu p4
   k7 p2 p5 a2
  have k591:c 37 = 0 → c 29 ≠ 1 → c 64 ≠ 2 → c 53 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k563 a1 hu p0 a3 a4)
   let p2:=fun hu=>k392 a0 hu
   let p3:=nn (fun hu=>k117 p2 hu a2)
   k380 p1 p3
  have k592:c 37 = 1 → c 58 ≠ 2 → c 52 ≠ 2 → c 40 ≠ 2 → c 56 ≠ 1 → c 51 ≠ 1 → c 64 ≠ 2 → c 33 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k248 hu a0
   let p2:=fun hu=>k393 a0 hu
   let p3:=nn (fun hu=>k117 hu p2 a6)
   let p4:=fun hu=>k451 hu p3
   let p5:=nn (fun hu=>k96 p4 a5 hu)
   let p6:=fun hu=>k252 hu p5
   let p7:=nn (fun hu=>k23 hu p1 p6)
   let p8:=fun hu=>k245 p7 hu
   let p9:=fun hu=>k468 hu
   let p10:=nn (fun hu=>k61 p8 p9 hu)
   let p11:=fun hu=>k233 hu p10
   let p12:=nn (fun hu=>k20 p0 hu p11)
   let p13:=fun hu=>k235 p12 hu
   let p14:=nn (fun hu=>k97 hu p13 a2)
   let p15:=fun hu=>k424 hu p14
   let p16:=nn (fun hu=>k589 a0 p15 p13 hu a1 a3 a4 a5 a6 a7 a8)
   let p17:=fun hu=>k292 p16 hu
   let p18:=nn (fun hu=>k108 hu p17 a1)
   let p19:=fun hu=>k360 hu p18
   let p20:=fun hu=>k353 hu a0
   let p21:=fun hu=>k194 hu p14
   let p22:=fun hu=>k186 hu p16
   let p23:=nn (fun hu=>k13 p21 p22 hu)
   let p24:=fun hu=>k193 p23 hu
   k54 p19 p20 p24
  have k593:c 62 = 2 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k547 hu a0 a1
   let p1:=fun hu=>k444 hu a0
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k439 p2 hu
   let p4:=nn (fun hu=>k586 hu a0 a1)
   let p5:=fun hu=>k388 p4 hu
   let p6:=nn (fun hu=>k99 p3 hu p5)
   let p7:=fun hu=>k342 hu p6
   let p8:=nn (fun hu=>k581 hu a0 a1)
   let p9:=fun hu=>k438 p8 hu
   let p10:=fun hu=>k224 a1 hu
   let p11:=fun hu=>k591 hu p7 p9 p3 p10
   let p12:=fun hu=>k169 hu p4
   let p13:=fun hu=>k467 hu
   let p14:=fun hu=>k573 hu a0 a1
   let p15:=fun hu=>k571 hu a0 a1
   let p16:=nn (fun hu=>k24 p14 p15 hu)
   let p17:=fun hu=>k258 p16 hu
   let p18:=nn (fun hu=>k42 hu p13 p17)
   let p19:=fun hu=>k326 p18 hu
   let p20:=fun hu=>k590 hu p7 p12 p19
   let p21:=nn (fun hu=>k66 p11 hu p20)
   let p22:=fun hu=>k391 p4 hu
   let p23:=fun hu=>k465 hu
   let p24:=fun hu=>k445 p2 hu
   let p25:=fun hu=>k435 p8 hu
   let p26:=nn (fun hu=>k116 p24 hu p25)
   let p27:=fun hu=>k459 hu p26
   let p28:=nn (fun hu=>k111 p23 p27 hu)
   let p29:=fun hu=>k454 hu p28
   let p30:=fun hu=>k413 hu p28
   let p31:=fun hu=>k123 hu p18
   let p32:=fun hu=>k130 hu p8
   let p33:=nn (fun hu=>k2 p31 hu p32)
   let p34:=fun hu=>k134 p33 hu
   let p35:=fun hu=>k449 hu p26
   let p36:=fun hu=>k261 p16 hu
   k592 p21 p22 p29 p30 p34 p35 p9 p19 p36
  have k594:c 33 ≠ 0 → c 36 = 2 → c 47 = 2 → c 37 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k169 hu a1
   let p1:=nn (fun hu=>k590 a3 hu p0 a0)
   let p2:=fun hu=>k162 hu p1
   let p3:=nn (fun hu=>k7 hu p2 p0)
   let p4:=fun hu=>k158 p3 hu
   let p5:=fun hu=>k593 hu a4
   let p6:=fun hu=>k64 hu a1
   let p7:=fun hu=>k524 p5 p1 p6 hu a4
   let p8:=fun hu=>k221 a4 hu
   let p9:=nn (fun hu=>k43 p7 hu p8)
   let p10:=fun hu=>k319 hu p9
   let p11:=fun hu=>k342 p1 hu
   let p12:=fun hu=>k388 a1 hu
   let p13:=nn (fun hu=>k99 hu p11 p12)
   let p14:=fun hu=>k395 hu p13
   let p15:=fun hu=>k224 a4 hu
   let p16:=nn (fun hu=>k69 p14 hu p15)
   let p17:=fun hu=>k399 p16 hu
   let p18:=nn (fun hu=>k114 hu p17 p5)
   let p19:=fun hu=>k346 hu a1
   let p20:=fun hu=>k87 hu a2
   let p21:=fun hu=>k230 a4 hu
   let p22:=nn (fun hu=>k515 p18 p19 p20 hu p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=fun hu=>k466 hu
   let p25:=nn (fun hu=>k26 p23 p24 hu)
   let p26:=fun hu=>k271 p25 hu
   let p27:=nn (fun hu=>k41 hu p10 p26)
   let p28:=fun hu=>k321 p27 hu
   let p29:=fun hu=>k385 a1 hu
   let p30:=nn (fun hu=>k89 p28 hu p29)
   let p31:=fun hu=>k217 hu p30
   let p32:=fun hu=>k138 hu p27
   let p33:=fun hu=>k461 hu
   let p34:=nn (fun hu=>k4 p32 p33 hu)
   let p35:=fun hu=>k137 p34 hu
   k16 p4 p31 p35
  have k595:c 36 = 2 → c 47 = 2 → c 37 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k594 hu a0 a1 a2 a3)
   let p1:=fun hu=>k164 hu p0
   let p2:=fun hu=>k169 hu a0
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k371 p0 hu
   let p6:=fun hu=>k469 hu
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k213 hu p7
   let p9:=nn (fun hu=>k16 hu p4 p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=fun hu=>k385 a0 hu
   let p12:=nn (fun hu=>k89 p10 hu p11)
   let p13:=nn (fun hu=>k569 p12 p8 hu)
   let p14:=fun hu=>k221 a3 hu
   let p15:=nn (fun hu=>k558 p13 hu p14)
   let p16:=fun hu=>k202 p15 hu
   let p17:=fun hu=>k162 p3 hu
   let p18:=fun hu=>k340 hu a2
   let p19:=nn (fun hu=>k46 hu p17 p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k388 a0 hu
   let p22:=nn (fun hu=>k99 p20 hu p21)
   let p23:=fun hu=>k396 hu p22
   let p24:=fun hu=>k224 a3 hu
   let p25:=nn (fun hu=>k69 hu p23 p24)
   let p26:=fun hu=>k398 p25 hu
   let p27:=fun hu=>k593 hu a3
   let p28:=nn (fun hu=>k114 p26 hu p27)
   let p29:=fun hu=>k457 hu p28
   let p30:=fun hu=>k230 a3 hu
   k102 p16 p29 p30
  have k596:c 62 = 0 → c 50 ≠ 1 → c 53 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu a0
   let p1:=nn (fun hu=>k69 p0 hu a3)
   let p2:=fun hu=>k396 p1 hu
   let p3:=fun hu=>k442 hu a0
   let p4:=nn (fun hu=>k93 p3 a1 hu)
   let p5:=fun hu=>k441 p4 hu
   k99 a2 p2 p5
  have k597:c 5 = 1 → c 53 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k159 a0 hu
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k168 a0 hu
   let p4:=nn (fun hu=>k62 hu p3 a3)
   let p5:=fun hu=>k344 hu p4
   let p6:=nn (fun hu=>k50 p5 hu a4)
   let p7:=fun hu=>k351 p6 hu
   let p8:=fun hu=>k224 a5 hu
   let p9:=fun hu=>k596 hu p7 a1 p8
   let p10:=fun hu=>k593 hu a5
   let p11:=nn (fun hu=>k114 p9 hu p10)
   let p12:=fun hu=>k457 hu p11
   let p13:=fun hu=>k230 a5 hu
   let p14:=nn (fun hu=>k102 hu p12 p13)
   let p15:=fun hu=>k202 hu p14
   let p16:=fun hu=>k221 a5 hu
   let p17:=fun hu=>k558 hu p15 p16
   let p18:=fun hu=>k569 hu a2 p17
   let p19:=fun hu=>k304 hu p6
   let p20:=fun hu=>k550 hu p19 p15 p16
   k89 p2 p18 p20
  have k598:c 30 = 1 → c 49 ≠ 1 → c 10 ≠ 0 → c 36 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k345 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k304 hu a0
   let p3:=fun hu=>k550 hu p2 a2 a4
   let p4:=nn (fun hu=>k89 hu a1 p3)
   k383 p1 p4
  have k599:c 62 = 1 → c 53 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k457 hu a0
   let p1:=fun hu=>k230 a5 hu
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k202 hu p2
   let p4:=fun hu=>k221 a5 hu
   let p5:=fun hu=>k558 hu p3 p4
   let p6:=fun hu=>k569 hu a2 p5
   let p7:=fun hu=>k598 hu p6 p3 a3 p4
   let p8:=nn (fun hu=>k50 hu p7 a4)
   let p9:=fun hu=>k344 p8 hu
   let p10:=nn (fun hu=>k62 p9 hu a3)
   let p11:=fun hu=>k387 p10 hu
   let p12:=fun hu=>k350 p8 hu
   let p13:=fun hu=>k443 hu a0
   let p14:=nn (fun hu=>k93 p12 p13 hu)
   let p15:=fun hu=>k441 p14 hu
   k99 a1 p11 p15
  have k600:c 53 ≠ 0 → c 33 = 0 → c 36 ≠ 2 → c 30 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k371 a1 hu
   let p1:=fun hu=>k469 hu
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k213 hu p2
   let p4:=fun hu=>k599 hu a0 p3 a2 a3 a4
   let p5:=fun hu=>k593 hu a4
   let p6:=nn (fun hu=>k114 hu p4 p5)
   let p7:=fun hu=>k456 hu p6
   let p8:=fun hu=>k230 a4 hu
   let p9:=nn (fun hu=>k102 p7 hu p8)
   let p10:=fun hu=>k266 hu p9
   let p11:=fun hu=>k326 hu a1
   let p12:=fun hu=>k467 hu
   let p13:=nn (fun hu=>k42 p11 p12 hu)
   let p14:=fun hu=>k258 hu p13
   let p15:=nn (fun hu=>k24 hu p10 p14)
   let p16:=fun hu=>k597 hu a0 p3 a2 a3 a4
   let p17:=fun hu=>k224 a4 hu
   let p18:=nn (fun hu=>k596 p6 hu a0 p17)
   let p19:=fun hu=>k351 hu p18
   let p20:=nn (fun hu=>k50 hu p19 a3)
   k525 p15 p16 p20 a4
  have k601:c 33 = 0 → c 36 ≠ 2 → c 30 ≠ 2 → c 29 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k600 hu a0 a1 a2 a4)
   let p1:=fun hu=>k341 hu p0
   let p2:=nn (fun hu=>k46 p1 hu a3)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k386 hu p0
   let p5:=nn (fun hu=>k62 p4 hu a1)
   let p6:=fun hu=>k345 hu p5
   let p7:=nn (fun hu=>k50 hu p6 a2)
   let p8:=fun hu=>k525 hu p3 p7 a4
   let p9:=fun hu=>k326 hu a0
   let p10:=fun hu=>k467 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k258 hu p11
   let p13:=nn (fun hu=>k24 p8 hu p12)
   let p14:=fun hu=>k395 hu p0
   let p15:=fun hu=>k224 a4 hu
   let p16:=nn (fun hu=>k69 p14 hu p15)
   let p17:=fun hu=>k399 p16 hu
   let p18:=fun hu=>k593 hu a4
   let p19:=nn (fun hu=>k114 hu p17 p18)
   let p20:=fun hu=>k456 hu p19
   let p21:=fun hu=>k230 a4 hu
   let p22:=nn (fun hu=>k102 p20 hu p21)
   k266 p13 p22
  have k602:c 55 = 1 → c 17 ≠ 0 → c 47 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k457 a0 hu
   let p1:=fun hu=>k593 hu a3
   let p2:=nn (fun hu=>k114 hu p0 p1)
   let p3:=fun hu=>k349 hu a2
   let p4:=fun hu=>k87 hu a2
   let p5:=fun hu=>k104 a0 hu
   let p6:=nn (fun hu=>k515 p2 p3 p4 hu p5)
   let p7:=fun hu=>k471 hu
   let p8:=fun hu=>k266 hu a0
   let p9:=nn (fun hu=>k24 a1 p8 hu)
   let p10:=fun hu=>k269 p9 hu
   let p11:=nn (fun hu=>k112 hu p7 p10)
   k205 p6 p11
  have k603:c 30 = 0 → c 5 ≠ 1 → c 36 ≠ 2 → c 47 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k525 hu a1 a0 a4
   let p1:=fun hu=>k602 hu p0 a3 a4
   let p2:=fun hu=>k230 a4 hu
   let p3:=nn (fun hu=>k102 hu p1 p2)
   let p4:=fun hu=>k456 p3 hu
   let p5:=fun hu=>k532 a0 hu a4
   let p6:=nn (fun hu=>k114 p4 hu p5)
   let p7:=fun hu=>k399 hu p6
   let p8:=fun hu=>k224 a4 hu
   let p9:=nn (fun hu=>k69 hu p7 p8)
   let p10:=fun hu=>k395 p9 hu
   let p11:=fun hu=>k344 a0 hu
   let p12:=nn (fun hu=>k62 p11 hu a2)
   let p13:=fun hu=>k387 p12 hu
   let p14:=fun hu=>k350 a0 hu
   let p15:=fun hu=>k443 hu p6
   let p16:=nn (fun hu=>k93 p14 p15 hu)
   let p17:=fun hu=>k441 p16 hu
   k99 p10 p13 p17
  have k604:c 47 = 2 → c 37 = 2 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k595 hu a0 a1 a2
   let p1:=fun hu=>k349 hu a0
   let p2:=fun hu=>k340 hu a1
   let p3:=fun hu=>k601 hu p0 p1 p2 a2
   let p4:=fun hu=>k370 hu a1
   let p5:=nn (fun hu=>k56 p3 hu p4)
   let p6:=fun hu=>k165 hu p5
   let p7:=fun hu=>k603 hu p6 p0 a0 a2
   let p8:=nn (fun hu=>k50 p7 hu p1)
   let p9:=fun hu=>k351 p8 hu
   let p10:=fun hu=>k345 p8 hu
   let p11:=nn (fun hu=>k62 hu p10 p0)
   let p12:=fun hu=>k386 p11 hu
   let p13:=fun hu=>k224 a2 hu
   let p14:=fun hu=>k596 hu p9 p12 p13
   let p15:=fun hu=>k593 hu a2
   let p16:=nn (fun hu=>k114 p14 hu p15)
   let p17:=fun hu=>k167 hu p11
   let p18:=nn (fun hu=>k7 p17 p6 hu)
   let p19:=fun hu=>k160 p18 hu
   k599 p16 p12 p19 p0 p1 a2
  have k605:c 36 ≠ 2 → c 5 ≠ 1 → c 36 ≠ 1 → c 30 ≠ 2 → c 62 = 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k62 hu a2 a0)
   let p1:=fun hu=>k167 hu p0
   let p2:=nn (fun hu=>k7 p1 a1 hu)
   let p3:=fun hu=>k386 p0 hu
   let p4:=nn (fun hu=>k599 a4 p3 hu a0 a3 a5)
   k160 p2 p4
  have k606:c 5 ≠ 1 → c 36 ≠ 1 → c 30 ≠ 2 → c 62 = 1 → c 29 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k605 hu a0 a1 a2 a3 a5)
   let p1:=fun hu=>k169 hu p0
   let p2:=nn (fun hu=>k7 hu a0 p1)
   let p3:=fun hu=>k161 p2 hu
   let p4:=fun hu=>k399 hu a3
   let p5:=fun hu=>k224 a5 hu
   let p6:=nn (fun hu=>k69 hu p4 p5)
   let p7:=fun hu=>k395 p6 hu
   let p8:=fun hu=>k388 p0 hu
   let p9:=nn (fun hu=>k99 p7 hu p8)
   let p10:=fun hu=>k342 hu p9
   k46 p3 p10 a4
  have k607:c 30 = 1 → c 30 ≠ 2 → c 62 = 1 → c 37 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k345 a0 hu
   let p1:=fun hu=>k340 hu a3
   let p2:=nn (fun hu=>k606 hu p0 a1 a2 p1 a4)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k162 p2 hu
   let p5:=fun hu=>k10 p2 hu
   let p6:=nn (fun hu=>k590 a3 p4 p5 hu)
   let p7:=fun hu=>k371 p6 hu
   let p8:=fun hu=>k469 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k16 hu p3 p10)
   let p12:=fun hu=>k457 hu a2
   let p13:=fun hu=>k230 a4 hu
   let p14:=nn (fun hu=>k102 hu p12 p13)
   let p15:=fun hu=>k202 hu p14
   let p16:=fun hu=>k221 a4 hu
   let p17:=fun hu=>k558 hu p15 p16
   let p18:=fun hu=>k569 hu p10 p17
   let p19:=fun hu=>k304 hu a0
   let p20:=fun hu=>k550 hu p19 p15 p16
   let p21:=nn (fun hu=>k89 hu p18 p20)
   k216 p11 p21
  have k608:c 30 ≠ 2 → c 62 = 1 → c 37 = 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k399 hu a1
   let p1:=fun hu=>k224 a3 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k395 p2 hu
   let p4:=fun hu=>k607 hu a0 a1 a2 a3
   let p5:=nn (fun hu=>k50 hu p4 a0)
   let p6:=fun hu=>k350 p5 hu
   let p7:=fun hu=>k443 hu a1
   let p8:=nn (fun hu=>k93 p6 p7 hu)
   let p9:=fun hu=>k441 p8 hu
   let p10:=nn (fun hu=>k99 p3 hu p9)
   let p11:=fun hu=>k387 hu p10
   let p12:=fun hu=>k340 hu a2
   let p13:=nn (fun hu=>k606 hu p11 a0 a1 p12 a3)
   let p14:=fun hu=>k159 p13 hu
   let p15:=fun hu=>k115 a1 hu
   let p16:=fun hu=>k457 hu a1
   let p17:=fun hu=>k230 a3 hu
   let p18:=nn (fun hu=>k102 hu p16 p17)
   let p19:=fun hu=>k202 hu p18
   let p20:=fun hu=>k523 p8 a0 p15 hu p19 a3
   let p21:=fun hu=>k10 p13 hu
   let p22:=nn (fun hu=>k590 a2 p20 p21 hu)
   let p23:=fun hu=>k371 p22 hu
   let p24:=fun hu=>k469 hu
   let p25:=nn (fun hu=>k78 p23 p24 hu)
   let p26:=fun hu=>k213 hu p25
   let p27:=nn (fun hu=>k16 hu p14 p26)
   let p28:=fun hu=>k221 a3 hu
   let p29:=fun hu=>k558 hu p19 p28
   let p30:=fun hu=>k569 hu p26 p29
   let p31:=fun hu=>k344 p5 hu
   let p32:=nn (fun hu=>k62 p31 p11 hu)
   let p33:=fun hu=>k385 p32 hu
   let p34:=nn (fun hu=>k89 hu p30 p33)
   k216 p27 p34
  have k609:c 5 = 1 → c 62 = 1 → c 37 = 2 → c 37 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k457 hu a1
   let p1:=fun hu=>k230 a4 hu
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k202 hu p2
   let p4:=fun hu=>k162 a0 hu
   let p5:=fun hu=>k340 hu a2
   let p6:=nn (fun hu=>k46 hu p4 p5)
   let p7:=fun hu=>k335 p6 hu
   let p8:=fun hu=>k165 a0 hu
   let p9:=fun hu=>k159 a0 hu
   let p10:=fun hu=>k604 hu a2 a4
   let p11:=nn (fun hu=>k608 hu a1 a2 a4)
   let p12:=fun hu=>k52 hu p11
   let p13:=fun hu=>k227 a4 hu
   let p14:=fun hu=>k538 hu p3 a3 p7 p8 p9 p10 p12 p13
   let p15:=fun hu=>k221 a4 hu
   let p16:=nn (fun hu=>k43 hu p14 p15)
   let p17:=fun hu=>k300 hu p16
   let p18:=fun hu=>k305 hu p11
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k307 p19 hu
   let p21:=nn (fun hu=>k77 hu p20 p13)
   let p22:=fun hu=>k414 p21 hu
   let p23:=nn (fun hu=>k85 p22 hu p10)
   let p24:=fun hu=>k443 hu a1
   let p25:=fun hu=>k352 p11 hu
   let p26:=nn (fun hu=>k93 hu p24 p25)
   let p27:=fun hu=>k445 p26 hu
   let p28:=fun hu=>k168 a0 hu
   let p29:=fun hu=>k346 p11 hu
   let p30:=nn (fun hu=>k62 hu p28 p29)
   let p31:=fun hu=>k383 p30 hu
   let p32:=nn (fun hu=>k540 p14 hu p31 p9 p18 a4)
   let p33:=fun hu=>k558 hu p3 p15
   let p34:=fun hu=>k507 hu p14 p18 p33
   let p35:=fun hu=>k10 a0 hu
   let p36:=nn (fun hu=>k590 a2 p4 p35 hu)
   let p37:=fun hu=>k326 hu p36
   let p38:=fun hu=>k467 hu
   let p39:=nn (fun hu=>k42 p37 p38 hu)
   let p40:=fun hu=>k124 hu p39
   let p41:=nn (fun hu=>k533 p32 p34 p40 p11 hu a4)
   let p42:=fun hu=>k299 p41 hu
   let p43:=nn (fun hu=>k116 p27 hu p42)
   k434 p23 p43
  have k610:c 47 = 1 → c 63 ≠ 0 → c 22 ≠ 1 → c 37 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k249 hu a3
   let p2:=fun hu=>k437 a0 hu
   let p3:=fun hu=>k394 a3 hu
   let p4:=nn (fun hu=>k117 hu p2 p3)
   let p5:=fun hu=>k451 hu p4
   let p6:=fun hu=>k520 hu p1 p5
   let p7:=nn (fun hu=>k2 hu p0 p6)
   let p8:=fun hu=>k434 a0 hu
   let p9:=nn (fun hu=>k116 a1 p8 hu)
   let p10:=fun hu=>k299 hu p9
   let p11:=nn (fun hu=>k31 hu a2 p10)
   k120 p7 p11
  have k611:c 62 = 1 → c 37 = 2 → c 37 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k443 hu a0
   let p1:=nn (fun hu=>k608 hu a0 a1 a3)
   let p2:=fun hu=>k352 p1 hu
   let p3:=nn (fun hu=>k93 hu p0 p2)
   let p4:=fun hu=>k445 p3 hu
   let p5:=fun hu=>k295 hu a0
   let p6:=fun hu=>k610 hu p4 p5 a1
   let p7:=fun hu=>k604 hu a1 a3
   let p8:=nn (fun hu=>k85 hu p6 p7)
   let p9:=fun hu=>k414 hu p8
   let p10:=fun hu=>k227 a3 hu
   let p11:=nn (fun hu=>k77 p9 hu p10)
   let p12:=fun hu=>k307 hu p11
   let p13:=fun hu=>k305 hu p1
   let p14:=nn (fun hu=>k35 hu p12 p13)
   let p15:=fun hu=>k309 p14 hu
   let p16:=fun hu=>k457 hu a0
   let p17:=fun hu=>k230 a3 hu
   let p18:=nn (fun hu=>k102 hu p16 p17)
   let p19:=fun hu=>k202 hu p18
   let p20:=fun hu=>k221 a3 hu
   let p21:=fun hu=>k550 hu p12 p19 p20
   let p22:=nn (fun hu=>k89 p15 hu p21)
   let p23:=fun hu=>k384 hu p22
   let p24:=fun hu=>k346 p1 hu
   let p25:=nn (fun hu=>k62 hu p23 p24)
   let p26:=fun hu=>k167 hu p25
   let p27:=fun hu=>k609 hu a0 a1 a2 a3
   let p28:=fun hu=>k558 hu p19 p20
   let p29:=nn (fun hu=>k569 p22 hu p28)
   let p30:=fun hu=>k160 hu p29
   k7 p26 p27 p30
  have k612:c 22 = 2 → c 47 = 0 → c 62 = 0 → c 29 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k433 a1 hu
   let p1:=fun hu=>k299 a0 hu
   let p2:=nn (fun hu=>k116 p0 hu p1)
   let p3:=fun hu=>k446 hu p2
   let p4:=fun hu=>k224 a4 hu
   let p5:=nn (fun hu=>k596 a2 p3 hu p4)
   let p6:=fun hu=>k341 hu p5
   let p7:=nn (fun hu=>k46 p6 hu a3)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k386 hu p5
   let p10:=fun hu=>k347 hu a1
   let p11:=fun hu=>k442 hu a2
   let p12:=nn (fun hu=>k93 p11 p3 hu)
   let p13:=fun hu=>k352 hu p12
   let p14:=nn (fun hu=>k50 p10 hu p13)
   let p15:=fun hu=>k345 p14 hu
   let p16:=nn (fun hu=>k62 p9 p15 hu)
   let p17:=fun hu=>k169 hu p16
   let p18:=nn (fun hu=>k7 hu p8 p17)
   let p19:=fun hu=>k158 p18 hu
   let p20:=fun hu=>k456 hu a2
   let p21:=fun hu=>k230 a4 hu
   let p22:=nn (fun hu=>k102 p20 hu p21)
   let p23:=fun hu=>k266 hu p22
   let p24:=fun hu=>k255 hu a0
   let p25:=nn (fun hu=>k24 hu p23 p24)
   let p26:=fun hu=>k262 p25 hu
   let p27:=fun hu=>k469 hu
   let p28:=nn (fun hu=>k78 p26 p27 hu)
   let p29:=fun hu=>k213 hu p28
   let p30:=nn (fun hu=>k16 p19 hu p29)
   let p31:=fun hu=>k86 a1 hu
   let p32:=nn (fun hu=>k515 a2 p13 p31 hu p21)
   let p33:=fun hu=>k199 p32 hu
   let p34:=fun hu=>k221 a4 hu
   let p35:=nn (fun hu=>k43 p33 hu p34)
   let p36:=fun hu=>k319 hu p35
   let p37:=fun hu=>k268 p25 hu
   let p38:=fun hu=>k471 hu
   let p39:=nn (fun hu=>k112 p37 p38 hu)
   let p40:=fun hu=>k325 hu p39
   let p41:=nn (fun hu=>k41 hu p36 p40)
   let p42:=fun hu=>k321 p41 hu
   let p43:=fun hu=>k385 p16 hu
   let p44:=nn (fun hu=>k89 p42 hu p43)
   k217 p30 p44
  have k613:c 47 = 0 → c 62 = 0 → c 33 ≠ 2 → c 29 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a0
   let p1:=fun hu=>k442 hu a1
   let p2:=fun hu=>k433 a0 hu
   let p3:=fun hu=>k294 hu a1
   let p4:=fun hu=>k612 hu a0 a1 a3 a4
   let p5:=nn (fun hu=>k31 p3 hu p4)
   let p6:=fun hu=>k298 p5 hu
   let p7:=nn (fun hu=>k116 p2 p6 hu)
   let p8:=fun hu=>k447 hu p7
   let p9:=nn (fun hu=>k93 p1 hu p8)
   let p10:=fun hu=>k351 hu p9
   let p11:=nn (fun hu=>k50 p0 p10 hu)
   let p12:=fun hu=>k346 p11 hu
   let p13:=fun hu=>k467 hu
   let p14:=fun hu=>k128 hu a0
   let p15:=fun hu=>k121 hu p5
   let p16:=nn (fun hu=>k2 p14 p15 hu)
   let p17:=fun hu=>k124 p16 hu
   let p18:=nn (fun hu=>k42 hu p13 p17)
   let p19:=fun hu=>k326 p18 hu
   let p20:=nn (fun hu=>k56 p19 hu a2)
   let p21:=fun hu=>k165 hu p20
   let p22:=fun hu=>k256 hu p18
   let p23:=fun hu=>k254 hu p5
   let p24:=nn (fun hu=>k24 p22 p23 hu)
   let p25:=fun hu=>k221 a4 hu
   let p26:=fun hu=>k576 hu p12 p21 p24 p25
   let p27:=fun hu=>k414 hu a0
   let p28:=fun hu=>k227 a4 hu
   let p29:=nn (fun hu=>k77 p27 hu p28)
   let p30:=fun hu=>k307 hu p29
   let p31:=fun hu=>k305 hu p11
   k35 p26 p30 p31
  have k614:c 37 ≠ 0 → c 37 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k66 a0 a1 hu)
   let p1:=fun hu=>k611 hu p0 a0 a2
   let p2:=fun hu=>k593 hu a2
   let p3:=nn (fun hu=>k114 hu p1 p2)
   let p4:=fun hu=>k456 hu p3
   let p5:=fun hu=>k230 a2 hu
   let p6:=nn (fun hu=>k102 p4 hu p5)
   let p7:=fun hu=>k266 hu p6
   let p8:=fun hu=>k370 hu p0
   let p9:=fun hu=>k340 hu p0
   let p10:=fun hu=>k613 hu p3 p8 p9 a2
   let p11:=fun hu=>k604 hu p0 a2
   let p12:=nn (fun hu=>k85 p10 hu p11)
   let p13:=fun hu=>k129 hu p12
   let p14:=fun hu=>k249 hu p0
   let p15:=fun hu=>k437 p12 hu
   let p16:=fun hu=>k394 p0 hu
   let p17:=nn (fun hu=>k117 hu p15 p16)
   let p18:=fun hu=>k451 hu p17
   let p19:=fun hu=>k520 hu p14 p18
   let p20:=nn (fun hu=>k2 hu p13 p19)
   let p21:=fun hu=>k123 p20 hu
   let p22:=fun hu=>k467 hu
   let p23:=nn (fun hu=>k42 p21 p22 hu)
   let p24:=fun hu=>k258 hu p23
   let p25:=nn (fun hu=>k24 hu p7 p24)
   let p26:=fun hu=>k415 hu p12
   let p27:=fun hu=>k227 a2 hu
   let p28:=nn (fun hu=>k77 hu p26 p27)
   let p29:=nn (fun hu=>k517 p25 hu p5)
   let p30:=fun hu=>k199 p29 hu
   let p31:=fun hu=>k221 a2 hu
   let p32:=nn (fun hu=>k43 p30 hu p31)
   let p33:=fun hu=>k301 hu p32
   let p34:=nn (fun hu=>k510 p28 p33 hu p11)
   let p35:=nn (fun hu=>k525 p25 hu p34 a2)
   let p36:=fun hu=>k162 p35 hu
   let p37:=fun hu=>k398 hu p3
   let p38:=fun hu=>k224 a2 hu
   let p39:=nn (fun hu=>k69 p37 hu p38)
   let p40:=fun hu=>k396 p39 hu
   let p41:=fun hu=>k344 p34 hu
   let p42:=nn (fun hu=>k531 p35 p8 p36 p40 p41 hu a2)
   let p43:=fun hu=>k95 hu p42
   let p44:=nn (fun hu=>k46 hu p36 p9)
   let p45:=fun hu=>k341 p44 hu
   k596 p3 p43 p45 p38
  have k615:c 47 = 1 → c 34 ≠ 1 → c 64 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k415 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a3)
   let p2:=fun hu=>k376 hu p1
   let p3:=fun hu=>k437 a0 hu
   let p4:=nn (fun hu=>k117 a2 p3 hu)
   let p5:=fun hu=>k381 hu p4
   k58 p2 a1 p5
  have k616:c 5 = 1 → c 34 = 0 → c 47 ≠ 1 → c 62 = 0 → c 33 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k224 a5 hu
   let p2:=nn (fun hu=>k511 a1 p0 hu p1)
   let p3:=fun hu=>k386 hu p2
   let p4:=fun hu=>k168 a0 hu
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=fun hu=>k346 hu p5
   let p7:=fun hu=>k230 a5 hu
   let p8:=nn (fun hu=>k515 a3 p6 a2 hu p7)
   let p9:=fun hu=>k205 p8 hu
   let p10:=fun hu=>k471 hu
   let p11:=fun hu=>k467 hu
   let p12:=fun hu=>k165 a0 hu
   let p13:=nn (fun hu=>k56 a4 p12 hu)
   let p14:=fun hu=>k327 hu p13
   let p15:=nn (fun hu=>k42 hu p11 p14)
   let p16:=fun hu=>k256 hu p15
   let p17:=fun hu=>k456 hu a3
   let p18:=nn (fun hu=>k102 p17 hu p7)
   let p19:=fun hu=>k266 hu p18
   let p20:=nn (fun hu=>k24 p16 p19 hu)
   let p21:=fun hu=>k269 p20 hu
   k112 p9 p10 p21
  have k617:c 17 = 2 → c 5 ≠ 1 → c 23 ≠ 1 → c 47 ≠ 1 → c 62 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k269 a0 hu
   let p2:=nn (fun hu=>k112 hu p0 p1)
   let p3:=fun hu=>k205 hu p2
   let p4:=fun hu=>k230 a5 hu
   let p5:=nn (fun hu=>k515 a4 hu a3 p3 p4)
   let p6:=fun hu=>k346 p5 hu
   let p7:=fun hu=>k221 a5 hu
   let p8:=fun hu=>k576 hu p6 a1 a0 p7
   let p9:=fun hu=>k305 hu p5
   k35 p8 a2 p9
  have k618:c 34 = 0 → c 47 = 0 → c 47 ≠ 1 → c 62 = 0 → c 33 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k347 hu a1
   let p1:=fun hu=>k442 hu a3
   let p2:=fun hu=>k433 a1 hu
   let p3:=fun hu=>k294 hu a3
   let p4:=fun hu=>k128 hu a1
   let p5:=fun hu=>k456 hu a3
   let p6:=fun hu=>k230 a5 hu
   let p7:=nn (fun hu=>k102 p5 hu p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k616 hu a0 a2 a3 a4 a5
   let p10:=fun hu=>k376 a0 hu
   let p11:=fun hu=>k227 a5 hu
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k307 hu p12
   let p14:=fun hu=>k617 hu p9 p13 a2 a3 a5
   let p15:=nn (fun hu=>k24 hu p8 p14)
   let p16:=fun hu=>k256 p15 hu
   let p17:=fun hu=>k467 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k2 p4 hu p19)
   let p21:=fun hu=>k121 p20 hu
   let p22:=nn (fun hu=>k31 p3 p21 hu)
   let p23:=fun hu=>k299 p22 hu
   let p24:=nn (fun hu=>k116 p2 hu p23)
   let p25:=fun hu=>k446 hu p24
   let p26:=nn (fun hu=>k93 p1 p25 hu)
   let p27:=fun hu=>k352 hu p26
   let p28:=nn (fun hu=>k50 p0 hu p27)
   let p29:=fun hu=>k327 p18 hu
   let p30:=nn (fun hu=>k613 a1 a3 p29 hu a5)
   let p31:=fun hu=>k163 hu p30
   let p32:=nn (fun hu=>k7 hu p9 p31)
   let p33:=fun hu=>k167 p32 hu
   let p34:=nn (fun hu=>k517 p15 hu p6)
   let p35:=fun hu=>k199 p34 hu
   let p36:=fun hu=>k221 a5 hu
   let p37:=nn (fun hu=>k43 p35 hu p36)
   let p38:=fun hu=>k319 hu p37
   let p39:=fun hu=>k268 p15 hu
   let p40:=fun hu=>k471 hu
   let p41:=nn (fun hu=>k112 p39 p40 hu)
   let p42:=fun hu=>k325 hu p41
   let p43:=nn (fun hu=>k41 hu p38 p42)
   let p44:=fun hu=>k321 p43 hu
   let p45:=fun hu=>k158 p32 hu
   let p46:=fun hu=>k262 p15 hu
   let p47:=fun hu=>k469 hu
   let p48:=nn (fun hu=>k78 p46 p47 hu)
   let p49:=fun hu=>k213 hu p48
   let p50:=nn (fun hu=>k16 p45 hu p49)
   let p51:=fun hu=>k217 p50 hu
   let p52:=nn (fun hu=>k89 p44 p51 hu)
   let p53:=fun hu=>k385 hu p52
   let p54:=nn (fun hu=>k62 p33 hu p53)
   k345 p28 p54
  have k619:c 47 = 0 → c 62 = 0 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k456 hu a1
   let p1:=fun hu=>k230 a3 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k266 hu p2
   let p4:=fun hu=>k338 hu a2
   let p5:=fun hu=>k86 a0 hu
   let p6:=fun hu=>k368 hu a2
   let p7:=fun hu=>k618 hu a0 p5 a1 p6 a3
   let p8:=fun hu=>k398 hu a1
   let p9:=fun hu=>k224 a3 hu
   let p10:=nn (fun hu=>k69 p8 hu p9)
   let p11:=fun hu=>k396 p10 hu
   let p12:=fun hu=>k527 hu p7 p11 p9
   let p13:=nn (fun hu=>k46 p4 hu p12)
   let p14:=fun hu=>k162 hu p13
   let p15:=fun hu=>k414 hu a0
   let p16:=fun hu=>k227 a3 hu
   let p17:=nn (fun hu=>k77 p15 hu p16)
   let p18:=fun hu=>k307 hu p17
   let p19:=fun hu=>k617 hu p14 p18 p5 a1 a3
   let p20:=nn (fun hu=>k24 hu p3 p19)
   let p21:=fun hu=>k467 hu
   let p22:=nn (fun hu=>k613 a0 a1 hu p12 a3)
   let p23:=fun hu=>k327 hu p22
   let p24:=nn (fun hu=>k42 hu p21 p23)
   k256 p20 p24
  have k620:c 62 = 0 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu a1
   let p1:=fun hu=>k456 hu a0
   let p2:=fun hu=>k230 a2 hu
   let p3:=nn (fun hu=>k102 p1 hu p2)
   let p4:=fun hu=>k619 hu a0 a1 a2
   let p5:=fun hu=>k398 hu a0
   let p6:=fun hu=>k224 a2 hu
   let p7:=nn (fun hu=>k69 p5 hu p6)
   let p8:=fun hu=>k374 hu p7
   let p9:=fun hu=>k392 a1 hu
   let p10:=fun hu=>k227 a2 hu
   let p11:=fun hu=>k615 hu p8 p9 p10
   let p12:=nn (fun hu=>k85 p4 p11 hu)
   let p13:=nn (fun hu=>k602 p3 hu p12 a2)
   let p14:=fun hu=>k256 p13 hu
   let p15:=fun hu=>k467 hu
   let p16:=nn (fun hu=>k42 p14 p15 hu)
   let p17:=fun hu=>k327 p16 hu
   let p18:=nn (fun hu=>k56 p0 hu p17)
   let p19:=fun hu=>k165 hu p18
   let p20:=fun hu=>k525 p13 p19 hu a2
   let p21:=fun hu=>k349 hu p12
   let p22:=nn (fun hu=>k50 p20 hu p21)
   let p23:=fun hu=>k351 p22 hu
   let p24:=nn (fun hu=>k596 a0 p23 hu p6)
   let p25:=fun hu=>k386 hu p24
   let p26:=fun hu=>k345 p22 hu
   let p27:=nn (fun hu=>k62 p25 p26 hu)
   let p28:=fun hu=>k169 hu p27
   let p29:=nn (fun hu=>k7 hu p19 p28)
   let p30:=fun hu=>k158 p29 hu
   let p31:=nn (fun hu=>k515 a0 p21 p11 hu p2)
   let p32:=fun hu=>k199 p31 hu
   let p33:=fun hu=>k221 a2 hu
   let p34:=nn (fun hu=>k43 p32 hu p33)
   let p35:=fun hu=>k319 hu p34
   let p36:=fun hu=>k197 p31 hu
   let p37:=fun hu=>k466 hu
   let p38:=nn (fun hu=>k26 p36 p37 hu)
   let p39:=fun hu=>k271 p38 hu
   let p40:=nn (fun hu=>k41 hu p35 p39)
   let p41:=fun hu=>k321 p40 hu
   let p42:=fun hu=>k385 p27 hu
   let p43:=nn (fun hu=>k89 p41 hu p42)
   let p44:=fun hu=>k217 hu p43
   let p45:=fun hu=>k262 p13 hu
   let p46:=fun hu=>k469 hu
   let p47:=nn (fun hu=>k78 p45 p46 hu)
   let p48:=fun hu=>k213 hu p47
   k16 p30 p44 p48
  have k621:c 47 = 2 → c 5 ≠ 1 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k620 hu a2 a3
   let p1:=fun hu=>k593 hu a3
   let p2:=nn (fun hu=>k114 p0 hu p1)
   let p3:=fun hu=>k443 hu p2
   let p4:=fun hu=>k349 hu a0
   let p5:=fun hu=>k392 a2 hu
   let p6:=fun hu=>k438 a0 hu
   let p7:=nn (fun hu=>k117 p5 hu p6)
   let p8:=fun hu=>k380 hu p7
   let p9:=fun hu=>k338 hu a2
   let p10:=fun hu=>k399 hu p2
   let p11:=fun hu=>k224 a3 hu
   let p12:=nn (fun hu=>k69 hu p10 p11)
   let p13:=fun hu=>k395 p12 hu
   let p14:=nn (fun hu=>k563 hu p8 p9 p13 p11)
   let p15:=fun hu=>k457 hu p2
   let p16:=fun hu=>k230 a3 hu
   let p17:=nn (fun hu=>k102 hu p15 p16)
   let p18:=fun hu=>k202 hu p17
   let p19:=fun hu=>k523 hu p4 p1 p14 p18 a3
   let p20:=nn (fun hu=>k93 hu p3 p19)
   let p21:=fun hu=>k350 hu p20
   let p22:=fun hu=>k49 p14 hu
   let p23:=nn (fun hu=>k606 a1 hu p4 p2 p22 a3)
   let p24:=fun hu=>k345 hu p23
   k50 p21 p24 p4
  have k622:c 30 ≠ 2 → c 29 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 1 → c 62 = 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 a2 hu a0)
   let p1:=fun hu=>k345 p0 hu
   k606 a3 p1 a0 a4 a1 a5
  have k623:c 5 ≠ 1 → c 47 ≠ 1 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k621 hu a0 a2 a3
   let p1:=nn (fun hu=>k85 hu a1 p0)
   let p2:=fun hu=>k414 hu p1
   let p3:=fun hu=>k227 a3 hu
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=fun hu=>k307 hu p4
   let p6:=fun hu=>k377 hu p4
   let p7:=fun hu=>k338 hu a2
   let p8:=fun hu=>k620 hu a2 a3
   let p9:=fun hu=>k593 hu a3
   let p10:=nn (fun hu=>k114 p8 hu p9)
   let p11:=fun hu=>k399 hu p10
   let p12:=fun hu=>k224 a3 hu
   let p13:=nn (fun hu=>k69 hu p11 p12)
   let p14:=fun hu=>k395 p13 hu
   let p15:=nn (fun hu=>k563 hu p6 p7 p14 p12)
   let p16:=fun hu=>k49 p15 hu
   let p17:=fun hu=>k347 hu p1
   let p18:=nn (fun hu=>k622 hu p16 p17 a0 p10 a3)
   let p19:=fun hu=>k305 hu p18
   let p20:=nn (fun hu=>k35 hu p5 p19)
   let p21:=fun hu=>k309 p20 hu
   let p22:=fun hu=>k457 hu p10
   let p23:=fun hu=>k230 a3 hu
   let p24:=nn (fun hu=>k102 hu p22 p23)
   let p25:=fun hu=>k202 hu p24
   let p26:=fun hu=>k221 a3 hu
   let p27:=fun hu=>k550 hu p5 p25 p26
   let p28:=nn (fun hu=>k89 p21 hu p27)
   let p29:=fun hu=>k384 hu p28
   let p30:=fun hu=>k346 p18 hu
   let p31:=nn (fun hu=>k62 hu p29 p30)
   let p32:=fun hu=>k167 hu p31
   let p33:=fun hu=>k558 hu p25 p26
   let p34:=nn (fun hu=>k569 p28 hu p33)
   let p35:=fun hu=>k160 hu p34
   k7 p32 a0 p35
  have k624:c 47 ≠ 1 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k623 hu a0 a1 a2)
   let p1:=fun hu=>k162 p0 hu
   let p2:=fun hu=>k338 hu a1
   let p3:=fun hu=>k620 hu a1 a2
   let p4:=fun hu=>k593 hu a2
   let p5:=nn (fun hu=>k114 p3 hu p4)
   let p6:=fun hu=>k399 hu p5
   let p7:=fun hu=>k224 a2 hu
   let p8:=nn (fun hu=>k69 hu p6 p7)
   let p9:=fun hu=>k395 p8 hu
   let p10:=nn (fun hu=>k563 p1 hu p2 p9 p7)
   let p11:=fun hu=>k377 p10 hu
   let p12:=fun hu=>k227 a2 hu
   let p13:=nn (fun hu=>k77 hu p11 p12)
   let p14:=nn (fun hu=>k591 a1 p1 hu p9 p7)
   let p15:=fun hu=>k438 hu p14
   let p16:=nn (fun hu=>k85 hu a0 p15)
   k414 p13 p16
  have k625:c 5 = 1 → c 37 = 0 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k624 hu a1 a2)
   let p2:=fun hu=>k415 hu p1
   let p3:=fun hu=>k227 a2 hu
   let p4:=nn (fun hu=>k77 hu p2 p3)
   let p5:=fun hu=>k224 a2 hu
   let p6:=fun hu=>k620 hu a1 a2
   let p7:=fun hu=>k548 a1 a0 hu a2
   let p8:=nn (fun hu=>k114 p6 hu p7)
   let p9:=fun hu=>k295 hu p8
   let p10:=fun hu=>k467 hu
   let p11:=fun hu=>k368 hu a1
   let p12:=fun hu=>k165 a0 hu
   let p13:=nn (fun hu=>k56 p11 p12 hu)
   let p14:=fun hu=>k327 hu p13
   let p15:=nn (fun hu=>k42 hu p10 p14)
   let p16:=fun hu=>k123 hu p15
   let p17:=fun hu=>k129 hu p1
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k122 p18 hu
   let p20:=nn (fun hu=>k31 hu p9 p19)
   let p21:=fun hu=>k297 p20 hu
   let p22:=fun hu=>k434 p1 hu
   let p23:=nn (fun hu=>k116 p21 p22 hu)
   let p24:=fun hu=>k447 hu p23
   let p25:=fun hu=>k392 a1 hu
   let p26:=fun hu=>k437 p1 hu
   let p27:=nn (fun hu=>k117 p25 p26 hu)
   let p28:=fun hu=>k504 p4 hu p5 p24 p27
   let p29:=nn (fun hu=>k62 hu p0 p28)
   let p30:=fun hu=>k399 hu p8
   let p31:=nn (fun hu=>k69 hu p30 p5)
   let p32:=fun hu=>k395 p31 hu
   let p33:=fun hu=>k344 hu p29
   let p34:=fun hu=>k8 hu a0
   let p35:=fun hu=>k457 hu p8
   let p36:=fun hu=>k230 a2 hu
   let p37:=nn (fun hu=>k102 hu p35 p36)
   let p38:=fun hu=>k202 hu p37
   let p39:=fun hu=>k221 a2 hu
   let p40:=fun hu=>k558 hu p38 p39
   let p41:=fun hu=>k469 hu
   let p42:=fun hu=>k372 p13 hu
   let p43:=nn (fun hu=>k78 hu p41 p42)
   let p44:=fun hu=>k212 hu p43
   let p45:=fun hu=>k512 hu p32 p33 p34 p40 p44 p5 p27
   let p46:=fun hu=>k306 hu p4
   k514 p29 p45 p46 p3 p11 p44 p27
  have k626:c 37 = 0 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k624 hu a0 a1)
   let p1:=fun hu=>k129 hu p0
   let p2:=fun hu=>k434 p0 hu
   let p3:=fun hu=>k415 hu p0
   let p4:=fun hu=>k227 a1 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k625 hu a0 a1
   let p7:=fun hu=>k338 hu a0
   let p8:=fun hu=>k392 a0 hu
   let p9:=nn (fun hu=>k615 p0 hu p8 p4)
   let p10:=fun hu=>k336 hu p9
   let p11:=nn (fun hu=>k46 p7 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k7 hu p6 p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=fun hu=>k59 hu p9
   let p16:=fun hu=>k224 a1 hu
   let p17:=nn (fun hu=>k527 p11 p15 hu p16)
   let p18:=fun hu=>k387 hu p17
   let p19:=nn (fun hu=>k62 p14 p18 hu)
   let p20:=fun hu=>k437 p0 hu
   let p21:=nn (fun hu=>k117 p8 p20 hu)
   let p22:=nn (fun hu=>k504 p5 p19 p16 hu p21)
   let p23:=fun hu=>k447 p22 hu
   let p24:=nn (fun hu=>k116 hu p2 p23)
   let p25:=fun hu=>k297 hu p24
   let p26:=fun hu=>k620 hu a0 a1
   let p27:=fun hu=>k593 hu a1
   let p28:=nn (fun hu=>k114 p26 hu p27)
   let p29:=fun hu=>k295 hu p28
   let p30:=nn (fun hu=>k31 p25 p29 hu)
   let p31:=fun hu=>k122 hu p30
   let p32:=nn (fun hu=>k2 hu p1 p31)
   let p33:=fun hu=>k125 p32 hu
   let p34:=fun hu=>k468 hu
   let p35:=fun hu=>k247 hu a0
   let p36:=fun hu=>k448 hu p24
   let p37:=fun hu=>k452 hu p21
   let p38:=nn (fun hu=>k96 p36 hu p37)
   let p39:=fun hu=>k251 hu p38
   let p40:=nn (fun hu=>k23 p35 p39 hu)
   let p41:=fun hu=>k246 p40 hu
   k61 p33 p34 p41
  have k627:c 36 = 2 → c 64 = 2 → c 41 = 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=nn (fun hu=>k7 hu a3 p1)
   let p3:=fun hu=>k164 p2 hu
   let p4:=fun hu=>k626 hu a4
   let p5:=fun hu=>k394 hu a1
   let p6:=nn (fun hu=>k66 p4 hu p5)
   let p7:=fun hu=>k369 hu p6
   let p8:=nn (fun hu=>k56 p3 p7 hu)
   let p9:=fun hu=>k327 hu p8
   let p10:=nn (fun hu=>k42 hu p0 p9)
   let p11:=fun hu=>k123 hu p10
   let p12:=fun hu=>k414 a2 hu
   let p13:=fun hu=>k438 hu a1
   let p14:=nn (fun hu=>k85 p12 hu p13)
   let p15:=fun hu=>k129 hu p14
   let p16:=nn (fun hu=>k2 p11 p15 hu)
   let p17:=fun hu=>k434 p14 hu
   let p18:=fun hu=>k224 a4 hu
   let p19:=nn (fun hu=>k504 a2 a0 p18 hu a1)
   let p20:=fun hu=>k447 p19 hu
   let p21:=nn (fun hu=>k116 hu p17 p20)
   let p22:=fun hu=>k297 hu p21
   let p23:=fun hu=>k376 hu a2
   let p24:=fun hu=>k381 hu a1
   let p25:=nn (fun hu=>k58 p23 hu p24)
   let p26:=fun hu=>k374 p25 hu
   let p27:=nn (fun hu=>k69 hu p26 p18)
   let p28:=fun hu=>k398 p27 hu
   let p29:=fun hu=>k593 hu a4
   let p30:=nn (fun hu=>k114 p28 hu p29)
   let p31:=fun hu=>k295 hu p30
   let p32:=nn (fun hu=>k31 p22 p31 hu)
   k122 p16 p32
  have k628:c 36 ≠ 1 → c 36 ≠ 2 → c 62 = 1 → c 63 ≠ 1 → c 0 ≠ 1 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k295 hu a2
   let p1:=fun hu=>k443 hu a2
   let p2:=nn (fun hu=>k605 a1 a5 a0 hu a2 a6)
   let p3:=fun hu=>k352 p2 hu
   let p4:=nn (fun hu=>k93 hu p1 p3)
   let p5:=fun hu=>k445 p4 hu
   let p6:=nn (fun hu=>k116 p5 a3 hu)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k31 hu p0 p7)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k626 hu a6
   let p11:=nn (fun hu=>k614 p10 hu a6)
   let p12:=fun hu=>k369 hu p11
   let p13:=nn (fun hu=>k62 hu a0 a1)
   let p14:=fun hu=>k167 hu p13
   let p15:=nn (fun hu=>k7 p14 a5 hu)
   let p16:=fun hu=>k166 p15 hu
   let p17:=nn (fun hu=>k56 hu p12 p16)
   let p18:=fun hu=>k326 hu p17
   let p19:=fun hu=>k467 hu
   let p20:=nn (fun hu=>k42 p18 p19 hu)
   let p21:=fun hu=>k124 hu p20
   k2 p9 a4 p21
  have k629:c 64 = 2 → c 41 = 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 hu a1
   let p1:=fun hu=>k381 hu a0
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k374 p2 hu
   let p4:=fun hu=>k224 a3 hu
   let p5:=nn (fun hu=>k69 hu p3 p4)
   let p6:=fun hu=>k398 p5 hu
   let p7:=fun hu=>k593 hu a3
   let p8:=nn (fun hu=>k114 p6 hu p7)
   let p9:=fun hu=>k457 hu p8
   let p10:=fun hu=>k230 a3 hu
   let p11:=nn (fun hu=>k102 hu p9 p10)
   let p12:=fun hu=>k265 hu p11
   let p13:=fun hu=>k414 a1 hu
   let p14:=fun hu=>k438 hu a0
   let p15:=nn (fun hu=>k85 p13 hu p14)
   let p16:=fun hu=>k336 hu p2
   let p17:=fun hu=>k627 hu a0 a1 a2 a3
   let p18:=fun hu=>k434 p15 hu
   let p19:=fun hu=>k129 hu p15
   let p20:=nn (fun hu=>k628 hu p17 p8 p18 p19 a2 a3)
   let p21:=fun hu=>k387 p20 hu
   let p22:=fun hu=>k528 p15 a2 hu p16 p21 a3
   let p23:=fun hu=>k467 hu
   let p24:=nn (fun hu=>k42 p22 p23 hu)
   let p25:=fun hu=>k258 hu p24
   let p26:=nn (fun hu=>k24 p12 hu p25)
   let p27:=fun hu=>k384 p20 hu
   let p28:=fun hu=>k124 hu p24
   let p29:=fun hu=>k395 p5 hu
   let p30:=fun hu=>k527 hu p0 p21 p4
   let p31:=nn (fun hu=>k46 hu p16 p30)
   let p32:=fun hu=>k394 hu a0
   let p33:=nn (fun hu=>k509 p31 a2 hu p32)
   let p34:=nn (fun hu=>k600 p29 p33 p17 hu a3)
   let p35:=nn (fun hu=>k533 p26 p27 p28 p34 hu a3)
   let p36:=fun hu=>k443 hu p8
   let p37:=nn (fun hu=>k99 p29 p21 hu)
   let p38:=fun hu=>k441 hu p37
   let p39:=nn (fun hu=>k93 hu p36 p38)
   let p40:=fun hu=>k445 p39 hu
   let p41:=nn (fun hu=>k116 p40 p18 hu)
   k299 p35 p41
  have k630:c 26 = 2 → c 0 ≠ 2 → c 50 ≠ 2 → c 36 ≠ 2 → c 41 = 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k414 a4 hu
   let p1:=fun hu=>k626 hu a6
   let p2:=nn (fun hu=>k614 p1 hu a6)
   let p3:=fun hu=>k369 hu p2
   let p4:=fun hu=>k327 a0 hu
   let p5:=nn (fun hu=>k56 hu p3 p4)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k7 p6 a5 hu)
   let p8:=fun hu=>k163 p7 hu
   let p9:=nn (fun hu=>k601 p5 a3 hu p8 a6)
   let p10:=fun hu=>k349 p9 hu
   let p11:=nn (fun hu=>k85 p0 hu p10)
   let p12:=fun hu=>k434 p11 hu
   let p13:=fun hu=>k52 hu p9
   let p14:=nn (fun hu=>k510 a4 hu p13 p10)
   let p15:=fun hu=>k301 p14 hu
   let p16:=fun hu=>k221 a6 hu
   let p17:=nn (fun hu=>k43 hu p15 p16)
   let p18:=fun hu=>k199 hu p17
   let p19:=fun hu=>k230 a6 hu
   let p20:=fun hu=>k517 hu p18 p19
   let p21:=fun hu=>k258 hu a0
   let p22:=nn (fun hu=>k24 p20 hu p21)
   let p23:=fun hu=>k310 p14 hu
   let p24:=nn (fun hu=>k533 p22 p23 a1 p9 hu a6)
   let p25:=fun hu=>k299 p24 hu
   let p26:=nn (fun hu=>k116 hu p12 p25)
   let p27:=fun hu=>k445 hu p26
   let p28:=fun hu=>k266 p22 hu
   let p29:=nn (fun hu=>k102 hu p28 p19)
   let p30:=fun hu=>k456 p29 hu
   let p31:=fun hu=>k593 hu a6
   let p32:=nn (fun hu=>k114 p30 hu p31)
   let p33:=fun hu=>k443 hu p32
   k93 p27 p33 a2
  have k631:c 33 ≠ 0 → c 36 ≠ 2 → c 34 ≠ 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k626 hu a4
   let p1:=nn (fun hu=>k614 p0 hu a4)
   let p2:=fun hu=>k68 p1 hu
   let p3:=fun hu=>k509 hu a3 a0 p2
   let p4:=fun hu=>k339 hu p1
   let p5:=nn (fun hu=>k46 p3 p4 hu)
   let p6:=fun hu=>k163 hu p5
   let p7:=nn (fun hu=>k7 hu a3 p6)
   let p8:=fun hu=>k167 p7 hu
   let p9:=fun hu=>k224 a4 hu
   let p10:=nn (fun hu=>k527 p5 a2 hu p9)
   let p11:=fun hu=>k387 hu p10
   k62 p8 p11 a1
  have k632:c 36 ≠ 2 → c 41 = 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 hu a1
   let p1:=nn (fun hu=>k631 hu a0 p0 a2 a3)
   let p2:=fun hu=>k164 hu p1
   let p3:=nn (fun hu=>k7 p2 a2 hu)
   let p4:=fun hu=>k163 p3 hu
   let p5:=nn (fun hu=>k601 p1 a0 hu p4 a3)
   let p6:=fun hu=>k326 hu p1
   let p7:=fun hu=>k467 hu
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k124 hu p8
   let p10:=nn (fun hu=>k630 p8 p9 hu a0 a1 a2 a3)
   k352 p5 p10
  have k633:c 39 ≠ 2 → c 40 ≠ 2 → c 0 = 1 → c 33 ≠ 0 → c 58 ≠ 2 → c 64 ≠ 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k465 hu
   let p1:=fun hu=>k134 a2 hu
   let p2:=fun hu=>k132 a2 hu
   let p3:=nn (fun hu=>k592 a6 a4 hu a1 p1 p2 a5 a3 a0)
   let p4:=fun hu=>k454 p3 hu
   let p5:=nn (fun hu=>k111 p0 hu p4)
   let p6:=fun hu=>k412 hu p5
   let p7:=nn (fun hu=>k76 hu p6 a1)
   let p8:=fun hu=>k98 hu p3
   let p9:=fun hu=>k502 hu p5
   let p10:=nn (fun hu=>k589 a6 hu p8 p9 a4 a1 p1 p2 a5 a3 a0)
   k407 p7 p10
  have k634:c 40 ≠ 2 → c 39 ≠ 1 → c 0 = 1 → c 33 ≠ 0 → c 58 ≠ 2 → c 64 ≠ 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k465 hu
   let p1:=nn (fun hu=>k633 hu a0 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k74 hu p1
   let p3:=fun hu=>k248 hu a6
   let p4:=fun hu=>k393 a6 hu
   let p5:=nn (fun hu=>k117 hu p4 a5)
   let p6:=fun hu=>k451 hu p5
   let p7:=fun hu=>k132 a2 hu
   let p8:=nn (fun hu=>k96 p6 p7 hu)
   let p9:=fun hu=>k252 hu p8
   let p10:=nn (fun hu=>k23 hu p3 p9)
   let p11:=fun hu=>k207 hu p10
   let p12:=fun hu=>k369 hu a6
   let p13:=nn (fun hu=>k56 a3 p12 hu)
   let p14:=fun hu=>k211 hu p13
   let p15:=nn (fun hu=>k15 p11 hu p14)
   let p16:=fun hu=>k209 p15 hu
   let p17:=fun hu=>k353 hu a6
   let p18:=nn (fun hu=>k552 p2 hu p16 p17 a4 a1)
   let p19:=fun hu=>k407 hu p18
   let p20:=nn (fun hu=>k76 p19 hu a0)
   let p21:=fun hu=>k412 p20 hu
   let p22:=fun hu=>k424 p18 hu
   let p23:=fun hu=>k464 hu
   let p24:=fun hu=>k245 p10 hu
   let p25:=fun hu=>k126 a2 hu
   let p26:=nn (fun hu=>k61 p24 p25 hu)
   let p27:=fun hu=>k233 hu p26
   let p28:=nn (fun hu=>k20 p23 hu p27)
   let p29:=fun hu=>k235 p28 hu
   let p30:=nn (fun hu=>k97 p22 p29 hu)
   let p31:=fun hu=>k454 p30 hu
   k111 p0 p21 p31
  have k635:c 40 = 2 → c 56 ≠ 1 → c 58 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k411 a0 hu
   let p1:=nn (fun hu=>k105 hu a1 p0)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k465 hu
   let p4:=fun hu=>k413 a0 hu
   let p5:=nn (fun hu=>k111 p3 hu p4)
   let p6:=fun hu=>k366 hu p5
   let p7:=nn (fun hu=>k55 p2 p6 hu)
   let p8:=fun hu=>k502 hu p5
   let p9:=fun hu=>k427 hu p1
   let p10:=nn (fun hu=>k480 hu p8 p0 p9 a2)
   k483 p7 p10
  have k636:c 40 ≠ 2 → c 0 = 1 → c 37 = 1 → c 33 ≠ 0 → c 58 ≠ 2 → c 64 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k634 a0 hu a1 a3 a4 a5 a2)
   let p1:=nn (fun hu=>k633 hu a0 a1 a3 a4 a5 a2)
   k75 p0 p1
  have k637:c 0 = 1 → c 33 ≠ 0 → c 58 ≠ 2 → c 64 ≠ 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k635 hu p0 a2
   k636 p1 a0 a4 a1 a2 a3
  have k638:c 41 = 0 → c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k414 a0 hu
   let p1:=fun hu=>k467 hu
   let p2:=nn (fun hu=>k632 hu a0 a1 a2)
   let p3:=fun hu=>k169 hu p2
   let p4:=nn (fun hu=>k7 hu a1 p3)
   let p5:=fun hu=>k164 p4 hu
   let p6:=fun hu=>k626 hu a2
   let p7:=nn (fun hu=>k614 p6 hu a2)
   let p8:=fun hu=>k369 hu p7
   let p9:=nn (fun hu=>k56 p5 p8 hu)
   let p10:=fun hu=>k327 hu p9
   let p11:=nn (fun hu=>k42 hu p1 p10)
   let p12:=fun hu=>k123 hu p11
   let p13:=fun hu=>k391 p2 hu
   let p14:=fun hu=>k629 hu a0 a1 a2
   let p15:=fun hu=>k637 hu p5 p13 p14 p7
   let p16:=nn (fun hu=>k2 p12 p15 hu)
   let p17:=fun hu=>k130 p16 hu
   let p18:=nn (fun hu=>k85 p0 hu p17)
   let p19:=fun hu=>k348 hu p18
   let p20:=fun hu=>k346 hu p2
   let p21:=nn (fun hu=>k50 hu p19 p20)
   let p22:=fun hu=>k350 p21 hu
   let p23:=fun hu=>k161 p4 hu
   let p24:=fun hu=>k339 hu p7
   let p25:=nn (fun hu=>k46 p23 p24 hu)
   let p26:=fun hu=>k376 hu a0
   let p27:=fun hu=>k224 a2 hu
   let p28:=nn (fun hu=>k527 p25 p26 hu p27)
   let p29:=fun hu=>k440 hu p28
   let p30:=fun hu=>k100 hu p28
   let p31:=fun hu=>k596 hu p29 p30 p27
   let p32:=fun hu=>k593 hu a2
   let p33:=nn (fun hu=>k114 p31 hu p32)
   let p34:=fun hu=>k295 hu p33
   let p35:=fun hu=>k122 p16 hu
   let p36:=nn (fun hu=>k31 hu p34 p35)
   let p37:=fun hu=>k297 p36 hu
   let p38:=fun hu=>k434 p18 hu
   let p39:=nn (fun hu=>k116 p37 p38 hu)
   let p40:=fun hu=>k447 hu p39
   k93 p22 p29 p40
  have k639:c 5 = 0 → c 41 = 1 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=fun hu=>k626 hu a2
   let p2:=nn (fun hu=>k614 p1 hu a2)
   let p3:=fun hu=>k339 hu p2
   let p4:=nn (fun hu=>k46 p0 p3 hu)
   let p5:=fun hu=>k377 hu a1
   let p6:=fun hu=>k224 a2 hu
   let p7:=nn (fun hu=>k563 p3 p5 p0 hu p6)
   let p8:=fun hu=>k100 p7 hu
   let p9:=nn (fun hu=>k527 p4 hu p8 p6)
   let p10:=fun hu=>k415 a1 hu
   let p11:=fun hu=>k395 hu p7
   let p12:=nn (fun hu=>k69 p11 hu p6)
   let p13:=fun hu=>k399 p12 hu
   let p14:=fun hu=>k593 hu a2
   let p15:=nn (fun hu=>k114 hu p13 p14)
   let p16:=fun hu=>k164 a0 hu
   let p17:=fun hu=>k618 p9 hu p10 p15 p16 a2
   let p18:=fun hu=>k379 p9 hu
   let p19:=fun hu=>k393 p2 hu
   let p20:=nn (fun hu=>k117 p18 p19 hu)
   let p21:=fun hu=>k438 hu p20
   k85 p17 p10 p21
  have k640:c 5 ≠ 1 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k638 hu a0 a1
   let p1:=fun hu=>k227 a1 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k415 p2 hu
   let p4:=fun hu=>k626 hu a1
   let p5:=nn (fun hu=>k614 p4 hu a1)
   let p6:=fun hu=>k339 hu p5
   let p7:=fun hu=>k639 hu p2 a1
   let p8:=nn (fun hu=>k7 p7 a0 hu)
   let p9:=fun hu=>k163 p8 hu
   let p10:=nn (fun hu=>k46 hu p6 p9)
   let p11:=fun hu=>k341 p10 hu
   let p12:=fun hu=>k369 hu p5
   let p13:=fun hu=>k166 p8 hu
   let p14:=nn (fun hu=>k56 hu p12 p13)
   let p15:=fun hu=>k169 p8 hu
   let p16:=nn (fun hu=>k600 p11 p14 p15 hu a1)
   let p17:=fun hu=>k349 p16 hu
   let p18:=nn (fun hu=>k85 hu p3 p17)
   let p19:=fun hu=>k393 p5 hu
   let p20:=fun hu=>k335 p10 hu
   let p21:=fun hu=>k377 hu p2
   let p22:=nn (fun hu=>k58 p20 p21 hu)
   let p23:=fun hu=>k381 p22 hu
   let p24:=nn (fun hu=>k117 hu p19 p23)
   k436 p18 p24
  have k641:c 41 = 1 → c 64 = 0 → c 33 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k640 hu a3)
   let p1:=fun hu=>k159 p0 hu
   let p2:=fun hu=>k371 a2 hu
   let p3:=fun hu=>k469 hu
   let p4:=nn (fun hu=>k78 p2 p3 hu)
   let p5:=fun hu=>k213 hu p4
   let p6:=nn (fun hu=>k16 hu p1 p5)
   let p7:=fun hu=>k216 p6 hu
   let p8:=fun hu=>k436 hu a1
   let p9:=fun hu=>k415 a0 hu
   let p10:=nn (fun hu=>k85 p8 p9 hu)
   let p11:=fun hu=>k349 hu p10
   let p12:=fun hu=>k379 hu a1
   let p13:=fun hu=>k377 hu a0
   let p14:=nn (fun hu=>k58 p12 p13 hu)
   let p15:=fun hu=>k337 hu p14
   let p16:=nn (fun hu=>k601 a2 hu p11 p15 a3)
   let p17:=fun hu=>k385 p16 hu
   let p18:=nn (fun hu=>k89 p7 hu p17)
   let p19:=nn (fun hu=>k569 p18 p5 hu)
   let p20:=fun hu=>k221 a3 hu
   let p21:=nn (fun hu=>k558 p19 hu p20)
   let p22:=fun hu=>k162 p0 hu
   let p23:=nn (fun hu=>k46 hu p22 p15)
   let p24:=fun hu=>k341 p23 hu
   let p25:=fun hu=>k388 p16 hu
   let p26:=nn (fun hu=>k99 p24 hu p25)
   let p27:=fun hu=>k440 hu p26
   let p28:=fun hu=>k224 a3 hu
   let p29:=fun hu=>k596 hu p27 p24 p28
   let p30:=fun hu=>k593 hu a3
   let p31:=nn (fun hu=>k114 p29 hu p30)
   let p32:=fun hu=>k457 hu p31
   let p33:=fun hu=>k230 a3 hu
   let p34:=nn (fun hu=>k102 hu p32 p33)
   k202 p21 p34
  have k642:c 36 = 2 → c 53 ≠ 0 → c 12 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k640 hu a3)
   let p1:=fun hu=>k159 p0 hu
   let p2:=nn (fun hu=>k16 hu p1 a2)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k385 a0 hu
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k388 a0 hu
   let p7:=nn (fun hu=>k99 a1 hu p6)
   let p8:=fun hu=>k440 hu p7
   let p9:=fun hu=>k224 a3 hu
   let p10:=fun hu=>k596 hu p8 a1 p9
   let p11:=fun hu=>k593 hu a3
   let p12:=nn (fun hu=>k114 p10 hu p11)
   let p13:=fun hu=>k457 hu p12
   let p14:=fun hu=>k230 a3 hu
   let p15:=nn (fun hu=>k102 hu p13 p14)
   let p16:=fun hu=>k202 hu p15
   let p17:=fun hu=>k221 a3 hu
   let p18:=fun hu=>k558 hu p16 p17
   k569 p5 a2 p18
  have k643:c 30 = 2 → c 64 = 0 → c 33 = 0 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k436 hu a1
   let p1:=fun hu=>k349 a0 hu
   let p2:=nn (fun hu=>k85 p0 hu p1)
   let p3:=fun hu=>k434 p2 hu
   let p4:=fun hu=>k641 hu a1 a2 a3
   let p5:=fun hu=>k227 a3 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k52 hu a0
   let p8:=nn (fun hu=>k510 p6 hu p7 p1)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k640 hu a3)
   let p11:=fun hu=>k159 p10 hu
   let p12:=fun hu=>k371 a2 hu
   let p13:=fun hu=>k469 hu
   let p14:=nn (fun hu=>k78 p12 p13 hu)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k16 hu p11 p15)
   let p17:=fun hu=>k216 p16 hu
   let p18:=fun hu=>k305 hu a0
   let p19:=nn (fun hu=>k540 p9 hu p17 p11 p18 a3)
   let p20:=fun hu=>k310 p8 hu
   let p21:=fun hu=>k326 hu a2
   let p22:=fun hu=>k467 hu
   let p23:=nn (fun hu=>k42 p21 p22 hu)
   let p24:=fun hu=>k124 hu p23
   let p25:=nn (fun hu=>k533 p19 p20 p24 a0 hu a3)
   let p26:=fun hu=>k299 p25 hu
   let p27:=nn (fun hu=>k116 hu p3 p26)
   let p28:=fun hu=>k445 hu p27
   let p29:=fun hu=>k266 p19 hu
   let p30:=fun hu=>k230 a3 hu
   let p31:=nn (fun hu=>k102 hu p29 p30)
   let p32:=fun hu=>k456 p31 hu
   let p33:=fun hu=>k593 hu a3
   let p34:=nn (fun hu=>k114 p32 hu p33)
   let p35:=fun hu=>k443 hu p34
   let p36:=fun hu=>k352 a0 hu
   k93 p28 p35 p36
  have k644:c 36 ≠ 2 → c 30 ≠ 2 → c 12 ≠ 2 → c 13 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k640 hu a3)
   let p1:=fun hu=>k168 p0 hu
   let p2:=nn (fun hu=>k62 hu p1 a0)
   let p3:=nn (fun hu=>k597 p0 hu a2 a0 a1 a3)
   k386 p2 p3
  have k645:c 64 = 0 → c 33 = 0 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k643 hu a0 a1 a2
   let p1:=fun hu=>k371 a1 hu
   let p2:=fun hu=>k469 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k213 hu p3
   let p5:=nn (fun hu=>k644 hu p0 p4 a2)
   let p6:=nn (fun hu=>k642 p5 hu p4 a2)
   let p7:=fun hu=>k341 hu p6
   let p8:=nn (fun hu=>k640 hu a2)
   let p9:=fun hu=>k162 p8 hu
   let p10:=fun hu=>k379 hu a0
   let p11:=fun hu=>k100 p6 hu
   let p12:=fun hu=>k224 a2 hu
   let p13:=fun hu=>k527 hu p10 p11 p12
   k46 p7 p9 p13
  have k646:c 39 ≠ 1 → c 19 ≠ 1 → c 52 ≠ 2 → c 39 ≠ 0 → c 15 ≠ 1 → c 58 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k462 hu
   let p1:=nn (fun hu=>k552 a3 hu a1 a6 a5 a0)
   let p2:=fun hu=>k424 p1 hu
   let p3:=nn (fun hu=>k97 p2 hu a2)
   let p4:=fun hu=>k146 hu p3
   let p5:=nn (fun hu=>k72 a3 a0 hu)
   let p6:=fun hu=>k240 hu p5
   let p7:=nn (fun hu=>k21 hu a4 p6)
   let p8:=fun hu=>k237 p7 hu
   let p9:=nn (fun hu=>k27 p8 a1 hu)
   let p10:=fun hu=>k143 hu p9
   k5 p0 p4 p10
  have k647:c 52 = 1 → c 61 ≠ 1 → c 19 ≠ 1 → c 32 ≠ 2 → c 56 ≠ 1 → c 58 ≠ 2 → c 45 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k464 hu
   let p2:=fun hu=>k235 hu a0
   let p3:=nn (fun hu=>k20 p1 p2 hu)
   let p4:=fun hu=>k232 p3 hu
   let p5:=fun hu=>k488 hu p4
   let p6:=nn (fun hu=>k113 p5 a1 hu)
   let p7:=fun hu=>k287 hu p6
   let p8:=fun hu=>k482 hu a6 a4 p7
   let p9:=fun hu=>k635 hu a4 a5
   let p10:=nn (fun hu=>k76 p8 hu p9)
   let p11:=fun hu=>k277 hu p10
   let p12:=nn (fun hu=>k29 hu p11 p7)
   let p13:=fun hu=>k279 p12 hu
   let p14:=nn (fun hu=>k584 p13 a6 a5 hu a2 a7 p9 a4)
   let p15:=fun hu=>k354 hu p14
   let p16:=nn (fun hu=>k54 p15 a7 hu)
   let p17:=fun hu=>k193 hu p16
   let p18:=nn (fun hu=>k13 hu p0 p17)
   let p19:=fun hu=>k188 p18 hu
   let p20:=nn (fun hu=>k39 p19 hu p4)
   let p21:=fun hu=>k313 p20 hu
   let p22:=nn (fun hu=>k82 a6 p21 hu)
   let p23:=fun hu=>k429 p22 hu
   let p24:=nn (fun hu=>k105 hu a4 p23)
   let p25:=fun hu=>k153 hu p24
   let p26:=fun hu=>k185 p18 hu
   let p27:=fun hu=>k290 hu p22
   let p28:=nn (fun hu=>k30 p26 hu p27)
   let p29:=fun hu=>k151 hu p28
   let p30:=fun hu=>k462 hu
   let p31:=fun hu=>k146 hu a0
   let p32:=nn (fun hu=>k5 p30 p31 hu)
   let p33:=fun hu=>k143 p32 hu
   let p34:=nn (fun hu=>k27 hu a2 p33)
   let p35:=fun hu=>k275 p34 hu
   let p36:=fun hu=>k559 hu p35 a3 a4
   k6 p25 p29 p36
  have k648:c 20 ≠ 2 → c 20 ≠ 0 → c 40 ≠ 2 → c 56 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k482 hu a4 a3 a0
   let p1:=nn (fun hu=>k29 a1 hu a0)
   let p2:=fun hu=>k277 p1 hu
   k76 p0 p2 a2
  have k649:c 36 = 2 → c 33 = 0 → c 13 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 hu a1
   let p1:=fun hu=>k371 a1 hu
   let p2:=fun hu=>k469 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k213 hu p3
   let p5:=nn (fun hu=>k642 a0 hu p4 a2)
   let p6:=fun hu=>k395 hu p5
   let p7:=fun hu=>k224 a2 hu
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k374 hu p8
   let p10:=fun hu=>k645 hu a1 a2
   let p11:=fun hu=>k227 a2 hu
   let p12:=fun hu=>k615 hu p9 p10 p11
   let p13:=fun hu=>k368 a1 hu
   let p14:=nn (fun hu=>k614 p13 hu a2)
   let p15:=fun hu=>k393 p14 hu
   let p16:=nn (fun hu=>k117 p10 p15 hu)
   let p17:=fun hu=>k438 hu p16
   let p18:=nn (fun hu=>k85 hu p12 p17)
   let p19:=fun hu=>k128 hu p18
   let p20:=fun hu=>k326 hu a1
   let p21:=fun hu=>k467 hu
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k124 hu p22
   let p24:=nn (fun hu=>k2 p19 hu p23)
   let p25:=fun hu=>k132 p24 hu
   let p26:=fun hu=>k452 hu p16
   let p27:=nn (fun hu=>k96 hu p25 p26)
   let p28:=fun hu=>k250 hu p27
   let p29:=fun hu=>k248 hu p14
   let p30:=nn (fun hu=>k23 p28 p29 hu)
   let p31:=fun hu=>k208 hu p30
   let p32:=nn (fun hu=>k15 p0 hu p31)
   let p33:=fun hu=>k209 p32 hu
   let p34:=fun hu=>k465 hu
   let p35:=fun hu=>k433 p18 hu
   let p36:=nn (fun hu=>k640 hu a2)
   let p37:=fun hu=>k57 a1 hu
   let p38:=fun hu=>k162 p36 hu
   let p39:=fun hu=>k100 p5 hu
   let p40:=fun hu=>k64 hu a0
   let p41:=nn (fun hu=>k531 p36 p37 p38 p39 p40 hu a2)
   let p42:=fun hu=>k447 p41 hu
   let p43:=nn (fun hu=>k116 p35 hu p42)
   let p44:=fun hu=>k459 hu p43
   let p45:=nn (fun hu=>k111 p34 p44 hu)
   let p46:=fun hu=>k454 hu p45
   let p47:=fun hu=>k399 p8 hu
   let p48:=fun hu=>k593 hu a2
   let p49:=nn (fun hu=>k114 hu p47 p48)
   let p50:=fun hu=>k456 hu p49
   let p51:=fun hu=>k230 a2 hu
   let p52:=nn (fun hu=>k102 p50 hu p51)
   let p53:=fun hu=>k266 hu p52
   let p54:=fun hu=>k258 hu p22
   let p55:=nn (fun hu=>k24 hu p53 p54)
   let p56:=fun hu=>k259 p55 hu
   let p57:=fun hu=>k159 p36 hu
   let p58:=nn (fun hu=>k16 hu p57 p4)
   let p59:=fun hu=>k216 p58 hu
   let p60:=fun hu=>k385 a0 hu
   let p61:=nn (fun hu=>k89 p59 hu p60)
   let p62:=fun hu=>k243 hu p61
   let p63:=fun hu=>k391 a0 hu
   let p64:=fun hu=>k353 hu p14
   let p65:=nn (fun hu=>k646 hu p33 p46 p56 p62 p63 p64)
   let p66:=fun hu=>k405 p65 hu
   let p67:=fun hu=>k214 p58 hu
   let p68:=fun hu=>k367 hu p45
   let p69:=fun hu=>k134 p24 hu
   let p70:=fun hu=>k647 hu p66 p33 p68 p69 p63 p67 p64
   let p71:=nn (fun hu=>k97 hu p70 p46)
   let p72:=fun hu=>k424 hu p71
   let p73:=fun hu=>k635 hu p69 p63
   let p74:=nn (fun hu=>k584 hu p67 p63 p72 p33 p64 p73 p69)
   let p75:=fun hu=>k279 hu p74
   let p76:=nn (fun hu=>k648 hu p75 p73 p69 p67)
   let p77:=fun hu=>k287 p76 hu
   let p78:=nn (fun hu=>k113 hu p66 p77)
   let p79:=fun hu=>k75 p65 hu
   let p80:=nn (fun hu=>k588 p78 hu p79)
   let p81:=fun hu=>k284 p76 hu
   let p82:=nn (fun hu=>k82 p67 hu p81)
   let p83:=fun hu=>k289 hu p82
   let p84:=fun hu=>k587 hu p33 p64 p72 p70 p83 p63 p73 p69
   let p85:=nn (fun hu=>k27 hu p33 p84)
   k237 p80 p85
  have k650:c 33 = 0 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k640 hu a1)
   let p1:=fun hu=>k162 p0 hu
   let p2:=fun hu=>k168 p0 hu
   let p3:=fun hu=>k649 hu a0 a1
   let p4:=nn (fun hu=>k62 hu p2 p3)
   let p5:=fun hu=>k386 p4 hu
   let p6:=fun hu=>k224 a1 hu
   let p7:=fun hu=>k511 hu p1 p5 p6
   let p8:=fun hu=>k645 hu a0 a1
   let p9:=fun hu=>k368 a0 hu
   let p10:=nn (fun hu=>k614 p9 hu a1)
   let p11:=fun hu=>k393 p10 hu
   let p12:=nn (fun hu=>k117 p8 p11 hu)
   let p13:=fun hu=>k381 hu p12
   let p14:=nn (fun hu=>k58 p7 hu p13)
   let p15:=fun hu=>k377 p14 hu
   let p16:=fun hu=>k227 a1 hu
   let p17:=nn (fun hu=>k77 hu p15 p16)
   let p18:=fun hu=>k371 a0 hu
   let p19:=fun hu=>k469 hu
   let p20:=nn (fun hu=>k78 p18 p19 hu)
   let p21:=fun hu=>k213 hu p20
   let p22:=nn (fun hu=>k644 p3 hu p21 a1)
   let p23:=fun hu=>k52 hu p22
   let p24:=fun hu=>k349 p22 hu
   let p25:=nn (fun hu=>k510 p17 hu p23 p24)
   let p26:=fun hu=>k301 p25 hu
   let p27:=fun hu=>k159 p0 hu
   let p28:=nn (fun hu=>k16 hu p27 p21)
   let p29:=fun hu=>k216 p28 hu
   let p30:=fun hu=>k305 hu p22
   let p31:=nn (fun hu=>k540 p26 hu p29 p27 p30 a1)
   let p32:=fun hu=>k310 p25 hu
   let p33:=fun hu=>k326 hu a0
   let p34:=fun hu=>k467 hu
   let p35:=nn (fun hu=>k42 p33 p34 hu)
   let p36:=fun hu=>k124 hu p35
   let p37:=nn (fun hu=>k533 p31 p32 p36 p22 hu a1)
   let p38:=fun hu=>k374 p14 hu
   let p39:=nn (fun hu=>k69 hu p38 p6)
   let p40:=fun hu=>k398 p39 hu
   let p41:=fun hu=>k593 hu a1
   let p42:=nn (fun hu=>k114 p40 hu p41)
   let p43:=fun hu=>k443 hu p42
   let p44:=fun hu=>k352 p22 hu
   let p45:=nn (fun hu=>k93 hu p43 p44)
   let p46:=fun hu=>k445 p45 hu
   let p47:=fun hu=>k414 p17 hu
   let p48:=nn (fun hu=>k85 p47 hu p24)
   let p49:=fun hu=>k434 p48 hu
   let p50:=nn (fun hu=>k116 p46 p49 hu)
   k299 p37 p50
  have k651:c 47 = 1 → c 23 ≠ 1 → c 30 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=fun hu=>k510 hu a1 a2 p0
   let p2:=fun hu=>k415 hu a0
   k77 p1 p2 a3
  have k652:c 32 ≠ 2 → c 4 = 2 → c 19 ≠ 1 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k462 hu
   let p1:=fun hu=>k155 a1 hu
   let p2:=nn (fun hu=>k105 hu a3 p1)
   let p3:=fun hu=>k363 hu p2
   let p4:=nn (fun hu=>k55 p3 hu a0)
   let p5:=fun hu=>k144 hu p4
   let p6:=nn (fun hu=>k559 a1 hu a0 a3)
   let p7:=fun hu=>k275 hu p6
   let p8:=nn (fun hu=>k27 p7 a2 hu)
   let p9:=fun hu=>k143 hu p8
   k5 p0 p5 p9
  have k653:c 36 = 0 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k626 hu a1
   let p1:=nn (fun hu=>k614 p0 hu a1)
   let p2:=fun hu=>k353 hu p1
   let p3:=fun hu=>k467 hu
   let p4:=fun hu=>k650 hu a1
   let p5:=nn (fun hu=>k640 hu a1)
   let p6:=fun hu=>k165 p5 hu
   let p7:=nn (fun hu=>k56 p4 p6 hu)
   let p8:=fun hu=>k327 hu p7
   let p9:=nn (fun hu=>k42 hu p3 p8)
   let p10:=fun hu=>k123 hu p9
   let p11:=fun hu=>k393 p1 hu
   let p12:=fun hu=>k383 a0 hu
   let p13:=fun hu=>k469 hu
   let p14:=fun hu=>k372 p7 hu
   let p15:=nn (fun hu=>k78 hu p13 p14)
   let p16:=fun hu=>k212 hu p15
   let p17:=fun hu=>k159 p5 hu
   let p18:=nn (fun hu=>k16 p16 p17 hu)
   let p19:=fun hu=>k218 p18 hu
   let p20:=nn (fun hu=>k89 p12 hu p19)
   let p21:=fun hu=>k386 a0 hu
   let p22:=fun hu=>k344 hu a0
   let p23:=fun hu=>k167 hu a0
   let p24:=fun hu=>k461 hu
   let p25:=fun hu=>k137 hu p18
   let p26:=nn (fun hu=>k4 hu p24 p25)
   let p27:=fun hu=>k138 p26 hu
   let p28:=fun hu=>k224 a1 hu
   let p29:=fun hu=>k512 p20 p21 p22 p23 p27 p16 p28 hu
   let p30:=nn (fun hu=>k117 hu p11 p29)
   let p31:=fun hu=>k436 hu p30
   let p32:=fun hu=>k310 hu p20
   let p33:=fun hu=>k227 a1 hu
   let p34:=fun hu=>k651 hu p32 p22 p33
   let p35:=nn (fun hu=>k85 p31 p34 hu)
   let p36:=fun hu=>k130 hu p35
   let p37:=nn (fun hu=>k2 p10 hu p36)
   let p38:=nn (fun hu=>k637 p37 p4 hu p29 p1)
   let p39:=fun hu=>k362 hu p38
   let p40:=nn (fun hu=>k54 hu p2 p39)
   let p41:=fun hu=>k357 p40 hu
   let p42:=fun hu=>k464 hu
   let p43:=fun hu=>k248 hu p1
   let p44:=fun hu=>k451 hu p30
   let p45:=fun hu=>k132 p37 hu
   let p46:=nn (fun hu=>k96 p44 p45 hu)
   let p47:=fun hu=>k252 hu p46
   let p48:=nn (fun hu=>k23 hu p43 p47)
   let p49:=fun hu=>k245 p48 hu
   let p50:=fun hu=>k468 hu
   let p51:=nn (fun hu=>k61 p49 p50 hu)
   let p52:=fun hu=>k233 hu p51
   let p53:=nn (fun hu=>k20 p42 hu p52)
   let p54:=fun hu=>k231 p53 hu
   let p55:=fun hu=>k191 hu p40
   let p56:=fun hu=>k215 p18 hu
   let p57:=fun hu=>k560 hu p54 p55 p56
   let p58:=fun hu=>k293 hu p38
   let p59:=nn (fun hu=>k30 hu p57 p58)
   let p60:=fun hu=>k288 p59 hu
   let p61:=nn (fun hu=>k82 p60 hu p56)
   let p62:=fun hu=>k283 hu p61
   let p63:=fun hu=>k134 p37 hu
   let p64:=fun hu=>k150 hu p59
   let p65:=fun hu=>k463 hu
   let p66:=fun hu=>k182 hu p38
   let p67:=nn (fun hu=>k12 p65 hu p66)
   let p68:=fun hu=>k148 hu p67
   let p69:=nn (fun hu=>k6 p64 p68 hu)
   let p70:=fun hu=>k155 p69 hu
   let p71:=nn (fun hu=>k105 hu p63 p70)
   let p72:=fun hu=>k410 hu p71
   let p73:=fun hu=>k465 hu
   let p74:=fun hu=>k179 p67 hu
   let p75:=nn (fun hu=>k652 hu p69 p74 p63)
   let p76:=fun hu=>k367 p75 hu
   let p77:=nn (fun hu=>k111 p73 hu p76)
   let p78:=fun hu=>k412 hu p77
   let p79:=nn (fun hu=>k76 p72 p78 hu)
   let p80:=fun hu=>k278 hu p79
   let p81:=nn (fun hu=>k29 hu p62 p80)
   let p82:=fun hu=>k279 p81 hu
   let p83:=fun hu=>k354 p40 hu
   let p84:=fun hu=>k409 p79 hu
   let p85:=nn (fun hu=>k80 p83 hu p84)
   let p86:=fun hu=>k419 hu p85
   let p87:=nn (fun hu=>k79 p82 p86 hu)
   let p88:=fun hu=>k423 p87 hu
   let p89:=nn (fun hu=>k88 p41 hu p88)
   let p90:=fun hu=>k256 hu p9
   let p91:=fun hu=>k459 p77 hu
   let p92:=nn (fun hu=>k529 p35 p10 p91 hu)
   let p93:=fun hu=>k255 hu p92
   let p94:=nn (fun hu=>k24 p90 hu p93)
   let p95:=fun hu=>k260 p94 hu
   let p96:=fun hu=>k403 hu p87
   let p97:=nn (fun hu=>k72 hu p95 p96)
   let p98:=fun hu=>k329 hu p97
   k476 p89 p98 p38
  have k654:c 0 = 1 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=fun hu=>k650 hu a1
   let p2:=fun hu=>k653 hu a1
   let p3:=nn (fun hu=>k640 hu a1)
   let p4:=fun hu=>k168 p3 hu
   let p5:=nn (fun hu=>k62 p2 p4 hu)
   let p6:=fun hu=>k391 p5 hu
   let p7:=fun hu=>k626 hu a1
   let p8:=nn (fun hu=>k614 p7 hu a1)
   let p9:=nn (fun hu=>k637 a0 p1 p6 hu p8)
   let p10:=fun hu=>k438 hu p9
   let p11:=nn (fun hu=>k85 hu p0 p10)
   let p12:=fun hu=>k414 hu p11
   let p13:=fun hu=>k227 a1 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k377 hu p14
   let p16:=fun hu=>k381 hu p9
   let p17:=nn (fun hu=>k58 hu p15 p16)
   let p18:=fun hu=>k373 p17 hu
   let p19:=fun hu=>k224 a1 hu
   let p20:=nn (fun hu=>k69 p18 hu p19)
   let p21:=fun hu=>k616 p3 p17 p0 hu p1 a1
   let p22:=fun hu=>k593 hu a1
   let p23:=nn (fun hu=>k114 p21 hu p22)
   k399 p20 p23
  have k655:c 47 ≠ 1 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k650 hu a1
   let p2:=nn (fun hu=>k640 hu a1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=nn (fun hu=>k56 p1 p3 hu)
   let p5:=fun hu=>k327 hu p4
   let p6:=nn (fun hu=>k42 hu p0 p5)
   let p7:=fun hu=>k123 hu p6
   let p8:=fun hu=>k654 hu a1
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k130 p9 hu
   let p11:=nn (fun hu=>k85 hu a0 p10)
   let p12:=fun hu=>k414 hu p11
   let p13:=fun hu=>k227 a1 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k377 hu p14
   let p16:=fun hu=>k436 p11 hu
   let p17:=fun hu=>k626 hu a1
   let p18:=nn (fun hu=>k614 p17 hu a1)
   let p19:=fun hu=>k393 p18 hu
   let p20:=nn (fun hu=>k117 p16 p19 hu)
   let p21:=fun hu=>k381 hu p20
   let p22:=nn (fun hu=>k58 hu p15 p21)
   let p23:=fun hu=>k373 p22 hu
   let p24:=fun hu=>k224 a1 hu
   let p25:=nn (fun hu=>k69 p23 hu p24)
   let p26:=fun hu=>k616 p2 p22 a0 hu p1 a1
   let p27:=fun hu=>k593 hu a1
   let p28:=nn (fun hu=>k114 p26 hu p27)
   k399 p25 p28
  have k656:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k650 hu a0
   let p2:=nn (fun hu=>k640 hu a0)
   let p3:=fun hu=>k165 p2 hu
   let p4:=nn (fun hu=>k56 p1 p3 hu)
   let p5:=fun hu=>k327 hu p4
   let p6:=nn (fun hu=>k42 hu p0 p5)
   let p7:=fun hu=>k162 p2 hu
   let p8:=nn (fun hu=>k655 hu a0)
   let p9:=fun hu=>k434 p8 hu
   let p10:=fun hu=>k86 hu p8
   let p11:=fun hu=>k653 hu a0
   let p12:=fun hu=>k123 hu p6
   let p13:=fun hu=>k654 hu a0
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k122 p14 hu
   let p16:=nn (fun hu=>k530 p6 p7 p9 hu p10 p11 p15 a0)
   let p17:=fun hu=>k440 hu p16
   let p18:=fun hu=>k100 hu p16
   let p19:=fun hu=>k224 a0 hu
   let p20:=fun hu=>k596 hu p17 p18 p19
   let p21:=fun hu=>k593 hu a0
   let p22:=nn (fun hu=>k114 p20 hu p21)
   let p23:=fun hu=>k295 hu p22
   let p24:=nn (fun hu=>k31 hu p23 p15)
   let p25:=fun hu=>k348 hu p8
   let p26:=fun hu=>k168 p2 hu
   let p27:=nn (fun hu=>k62 p11 p26 hu)
   let p28:=fun hu=>k346 hu p27
   let p29:=nn (fun hu=>k50 hu p25 p28)
   let p30:=fun hu=>k350 p29 hu
   let p31:=nn (fun hu=>k93 p30 p17 hu)
   let p32:=fun hu=>k447 p31 hu
   let p33:=nn (fun hu=>k116 hu p9 p32)
   k297 p24 p33
  have k657:c 5 = 1 → c 62 = 1 → c 64 = 2 → c 38 ≠ 2 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=fun hu=>k415 hu a6
   let p2:=nn (fun hu=>k77 hu p1 a5)
   let p3:=fun hu=>k295 hu a1
   let p4:=fun hu=>k467 hu
   let p5:=fun hu=>k165 a0 hu
   let p6:=nn (fun hu=>k56 a4 p5 hu)
   let p7:=fun hu=>k327 hu p6
   let p8:=nn (fun hu=>k42 hu p4 p7)
   let p9:=fun hu=>k123 hu p8
   let p10:=fun hu=>k129 hu a6
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k122 p11 hu
   let p13:=nn (fun hu=>k31 hu p3 p12)
   let p14:=fun hu=>k297 p13 hu
   let p15:=fun hu=>k434 a6 hu
   let p16:=nn (fun hu=>k116 p14 p15 hu)
   let p17:=fun hu=>k447 hu p16
   let p18:=fun hu=>k504 p2 hu a3 p17 a2
   let p19:=nn (fun hu=>k62 hu p0 p18)
   let p20:=fun hu=>k399 hu a1
   let p21:=nn (fun hu=>k69 hu p20 a3)
   let p22:=fun hu=>k395 p21 hu
   let p23:=fun hu=>k344 hu p19
   let p24:=fun hu=>k8 hu a0
   let p25:=fun hu=>k461 hu
   let p26:=fun hu=>k469 hu
   let p27:=fun hu=>k372 p6 hu
   let p28:=nn (fun hu=>k78 hu p26 p27)
   let p29:=fun hu=>k212 hu p28
   let p30:=fun hu=>k159 a0 hu
   let p31:=nn (fun hu=>k16 p29 p30 hu)
   let p32:=fun hu=>k137 hu p31
   let p33:=nn (fun hu=>k4 hu p25 p32)
   let p34:=fun hu=>k138 p33 hu
   let p35:=fun hu=>k512 hu p22 p23 p24 p34 p29 a3 a2
   let p36:=fun hu=>k306 hu p2
   k514 p19 p35 p36 a5 a4 p29 a2
  have k658:c 62 = 1 → c 64 = 2 → c 38 ≠ 2 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k434 a5 hu
   let p1:=fun hu=>k415 hu a5
   let p2:=nn (fun hu=>k77 hu p1 a4)
   let p3:=fun hu=>k657 hu a0 a1 a2 a3 a4 a5
   let p4:=fun hu=>k394 hu a1
   let p5:=fun hu=>k509 hu p3 a3 p4
   let p6:=fun hu=>k119 hu a1
   let p7:=nn (fun hu=>k615 a5 hu p6 a4)
   let p8:=fun hu=>k336 hu p7
   let p9:=nn (fun hu=>k46 p5 p8 hu)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k7 hu p3 p10)
   let p12:=fun hu=>k167 p11 hu
   let p13:=fun hu=>k59 hu p7
   let p14:=nn (fun hu=>k527 p9 p13 hu a2)
   let p15:=fun hu=>k387 hu p14
   let p16:=nn (fun hu=>k62 p12 p15 hu)
   let p17:=nn (fun hu=>k504 p2 p16 a2 hu a1)
   let p18:=fun hu=>k447 p17 hu
   let p19:=nn (fun hu=>k116 hu p0 p18)
   let p20:=fun hu=>k448 hu p19
   let p21:=fun hu=>k452 hu a1
   let p22:=nn (fun hu=>k96 p20 hu p21)
   let p23:=fun hu=>k251 hu p22
   let p24:=fun hu=>k129 hu a5
   let p25:=fun hu=>k297 hu p19
   let p26:=fun hu=>k295 hu a0
   let p27:=nn (fun hu=>k31 p25 p26 hu)
   let p28:=fun hu=>k122 hu p27
   let p29:=nn (fun hu=>k2 hu p24 p28)
   let p30:=fun hu=>k125 p29 hu
   let p31:=fun hu=>k468 hu
   let p32:=nn (fun hu=>k61 p30 p31 hu)
   let p33:=fun hu=>k246 hu p32
   let p34:=nn (fun hu=>k23 hu p23 p33)
   let p35:=fun hu=>k247 p34 hu
   let p36:=fun hu=>k123 p29 hu
   let p37:=fun hu=>k467 hu
   let p38:=nn (fun hu=>k42 p36 p37 hu)
   let p39:=fun hu=>k327 p38 hu
   let p40:=nn (fun hu=>k56 a3 hu p39)
   let p41:=fun hu=>k369 p40 hu
   k66 p35 p41 p4
  have k659:c 5 ≠ 1 → c 36 ≠ 2 → c 29 ≠ 1 → c 37 ≠ 2 → c 38 ≠ 2 → c 33 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k509 hu a0 a5 a3
   let p1:=nn (fun hu=>k46 p0 a2 hu)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k7 hu a0 p2)
   let p4:=fun hu=>k167 p3 hu
   let p5:=nn (fun hu=>k527 p1 a6 hu a4)
   let p6:=fun hu=>k387 hu p5
   k62 p4 p6 a1
  have k660:c 64 = 2 → c 38 ≠ 2 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k415 hu a4
   let p1:=nn (fun hu=>k77 hu p0 a3)
   let p2:=fun hu=>k119 hu a0
   let p3:=nn (fun hu=>k615 a4 hu p2 a3)
   let p4:=fun hu=>k374 p3 hu
   let p5:=nn (fun hu=>k69 hu p4 a1)
   let p6:=fun hu=>k398 p5 hu
   let p7:=fun hu=>k658 hu a0 a1 a2 a3 a4
   let p8:=nn (fun hu=>k114 p6 p7 hu)
   let p9:=fun hu=>k444 hu p8
   let p10:=fun hu=>k504 p1 hu a1 p9 a0
   let p11:=fun hu=>k336 hu p3
   let p12:=fun hu=>k394 hu a0
   let p13:=fun hu=>k59 hu p3
   let p14:=nn (fun hu=>k659 hu p10 p11 p12 a1 a2 p13)
   let p15:=fun hu=>k168 p14 hu
   let p16:=nn (fun hu=>k62 hu p15 p10)
   let p17:=fun hu=>k344 hu p16
   let p18:=fun hu=>k87 a4 hu
   let p19:=nn (fun hu=>k510 p1 hu p17 p18)
   let p20:=fun hu=>k310 p19 hu
   let p21:=fun hu=>k306 hu p1
   let p22:=fun hu=>k469 hu
   let p23:=fun hu=>k165 p14 hu
   let p24:=nn (fun hu=>k56 a2 p23 hu)
   let p25:=fun hu=>k372 p24 hu
   let p26:=nn (fun hu=>k78 hu p22 p25)
   let p27:=fun hu=>k212 hu p26
   k514 p16 p20 p21 a3 a2 p27 a0
  have k661:c 36 = 0 → c 49 ≠ 2 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a0
   let p1:=nn (fun hu=>k651 a3 hu p0 a2)
   let p2:=fun hu=>k383 a0 hu
   let p3:=nn (fun hu=>k89 p2 hu a1)
   k310 p1 p3
  have k662:c 5 = 1 → c 38 = 0 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 a4 hu
   let p1:=fun hu=>k348 hu a4
   let p2:=fun hu=>k469 hu
   let p3:=fun hu=>k165 a0 hu
   let p4:=nn (fun hu=>k56 a2 p3 hu)
   let p5:=fun hu=>k372 p4 hu
   let p6:=nn (fun hu=>k78 hu p2 p5)
   let p7:=fun hu=>k212 hu p6
   let p8:=fun hu=>k159 a0 hu
   let p9:=nn (fun hu=>k16 p7 p8 hu)
   let p10:=fun hu=>k218 p9 hu
   let p11:=fun hu=>k661 hu p10 a3 a4
   let p12:=fun hu=>k168 a0 hu
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k346 hu p13
   let p15:=nn (fun hu=>k50 hu p1 p14)
   let p16:=fun hu=>k350 p15 hu
   let p17:=fun hu=>k395 a1 hu
   let p18:=fun hu=>k388 p13 hu
   let p19:=nn (fun hu=>k99 p17 hu p18)
   let p20:=fun hu=>k440 hu p19
   let p21:=nn (fun hu=>k93 p16 p20 hu)
   let p22:=fun hu=>k447 p21 hu
   let p23:=nn (fun hu=>k116 hu p0 p22)
   let p24:=fun hu=>k297 hu p23
   let p25:=fun hu=>k398 a1 hu
   let p26:=fun hu=>k444 p21 hu
   let p27:=nn (fun hu=>k114 p25 hu p26)
   let p28:=fun hu=>k295 hu p27
   let p29:=fun hu=>k467 hu
   let p30:=fun hu=>k327 hu p4
   let p31:=nn (fun hu=>k42 hu p29 p30)
   let p32:=fun hu=>k123 hu p31
   let p33:=fun hu=>k129 hu a4
   let p34:=nn (fun hu=>k2 p32 p33 hu)
   let p35:=fun hu=>k122 p34 hu
   k31 p24 p28 p35
  have k663:c 53 = 1 → c 5 ≠ 2 → c 50 ≠ 0 → c 37 ≠ 0 → c 62 ≠ 0 → c 33 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k342 hu a0
   let p2:=fun hu=>k590 hu p1 a1 a5
   let p3:=nn (fun hu=>k66 a3 hu p2)
   let p4:=fun hu=>k369 hu p3
   let p5:=nn (fun hu=>k56 a5 p4 hu)
   let p6:=fun hu=>k327 hu p5
   let p7:=nn (fun hu=>k42 hu p0 p6)
   let p8:=fun hu=>k123 hu p7
   let p9:=fun hu=>k129 hu a6
   let p10:=fun hu=>k434 a6 hu
   let p11:=fun hu=>k440 hu a0
   let p12:=nn (fun hu=>k93 a2 p11 hu)
   let p13:=fun hu=>k447 p12 hu
   let p14:=nn (fun hu=>k116 hu p10 p13)
   let p15:=fun hu=>k297 hu p14
   let p16:=fun hu=>k444 p12 hu
   let p17:=nn (fun hu=>k114 a4 hu p16)
   let p18:=fun hu=>k295 hu p17
   let p19:=nn (fun hu=>k31 p15 p18 hu)
   let p20:=fun hu=>k122 hu p19
   k2 p8 p9 p20
  have k664:c 0 = 0 → c 17 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k31 p0 hu a2)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k123 a0 hu
   let p4:=fun hu=>k467 hu
   let p5:=nn (fun hu=>k42 p3 p4 hu)
   let p6:=fun hu=>k258 hu p5
   k24 a1 p2 p6
  have k665:c 50 = 1 → c 5 ≠ 1 → c 51 ≠ 0 → c 38 ≠ 2 → c 33 ≠ 0 → c 41 = 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k225 hu a5
   let p1:=fun hu=>k640 a1 hu
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k223 p2 hu
   let p5:=nn (fun hu=>k69 hu p4 a3)
   let p6:=fun hu=>k398 p5 hu
   let p7:=fun hu=>k443 a0 hu
   let p8:=nn (fun hu=>k114 p6 p7 hu)
   let p9:=fun hu=>k458 hu p8
   let p10:=nn (fun hu=>k102 hu p3 p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=fun hu=>k296 hu p8
   let p13:=fun hu=>k664 hu p11 p12
   let p14:=fun hu=>k129 hu a6
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=nn (fun hu=>k520 p15 hu a2)
   let p17:=fun hu=>k395 p5 hu
   let p18:=fun hu=>k440 a0 hu
   let p19:=nn (fun hu=>k99 p17 p18 hu)
   let p20:=fun hu=>k388 hu p19
   let p21:=fun hu=>k437 a6 hu
   let p22:=fun hu=>k376 hu a5
   let p23:=fun hu=>k545 hu p21 p22 p15
   let p24:=nn (fun hu=>k659 a1 p20 p23 hu a3 a4 p22)
   k249 p16 p24
  have k666:c 50 ≠ 0 → c 36 ≠ 0 → c 50 ≠ 1 → c 37 ≠ 0 → c 62 ≠ 0 → c 53 ≠ 0 → c 33 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k93 a0 a2 hu)
   let p1:=fun hu=>k441 p0 hu
   let p2:=nn (fun hu=>k99 a5 hu p1)
   let p3:=nn (fun hu=>k663 p2 hu a0 a3 a4 a6 a7)
   let p4:=fun hu=>k387 hu p2
   let p5:=nn (fun hu=>k62 a1 p4 hu)
   k169 p3 p5
  have k667:c 37 = 2 → c 63 ≠ 0 → c 51 ≠ 0 → c 62 ≠ 0 → c 55 ≠ 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k129 hu a5
   let p1:=fun hu=>k249 hu a0
   let p2:=fun hu=>k520 hu p1 a2
   let p3:=nn (fun hu=>k2 hu p0 p2)
   let p4:=nn (fun hu=>k610 a5 a1 hu a0)
   let p5:=fun hu=>k34 p4 hu
   let p6:=nn (fun hu=>k664 p3 hu p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=fun hu=>k295 p4 hu
   let p9:=nn (fun hu=>k114 a3 p8 hu)
   let p10:=fun hu=>k458 hu p9
   k102 p7 a4 p10
  have k668:c 50 = 0 → c 5 ≠ 1 → c 51 ≠ 0 → c 37 ≠ 0 → c 38 ≠ 2 → c 33 ≠ 0 → c 41 = 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k350 hu a0
   let p1:=fun hu=>k348 hu a7
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k346 p2 hu
   let p4:=fun hu=>k445 a0 hu
   let p5:=fun hu=>k442 a0 hu
   let p6:=fun hu=>k225 hu a6
   let p7:=fun hu=>k640 a1 hu
   let p8:=nn (fun hu=>k19 p6 hu p7)
   let p9:=fun hu=>k229 p8 hu
   let p10:=fun hu=>k667 hu p4 a2 p5 p9 a7
   let p11:=nn (fun hu=>k66 a3 hu p10)
   let p12:=fun hu=>k339 hu p11
   let p13:=fun hu=>k376 hu a6
   k659 a1 p3 p12 p10 a4 a5 p13
  have k669:c 38 ≠ 2 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k348 hu a3
   let p1:=fun hu=>k415 hu a3
   let p2:=nn (fun hu=>k77 hu p1 a2)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k656 hu
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k223 p5 hu
   let p7:=nn (fun hu=>k69 hu p6 a0)
   let p8:=fun hu=>k662 hu p7 a1 a2 a3
   let p9:=fun hu=>k437 a3 hu
   let p10:=fun hu=>k660 hu a0 a1 a2 a3
   let p11:=nn (fun hu=>k117 hu p9 p10)
   let p12:=fun hu=>k451 hu p11
   let p13:=fun hu=>k392 hu p11
   let p14:=fun hu=>k668 hu p8 p12 p13 a0 a1 p2 a3
   let p15:=fun hu=>k665 hu p8 p12 a0 a1 p2 a3
   let p16:=nn (fun hu=>k93 p14 p15 hu)
   let p17:=fun hu=>k352 hu p16
   let p18:=nn (fun hu=>k50 hu p0 p17)
   let p19:=fun hu=>k398 p7 hu
   let p20:=fun hu=>k395 p7 hu
   let p21:=nn (fun hu=>k666 p14 hu p15 p13 p19 p20 a1 a3)
   k344 p18 p21
  have k670:c 37 ≠ 0 → c 37 ≠ 1 → c 50 ≠ 0 → c 50 ≠ 1 → c 62 ≠ 0 → c 29 ≠ 1 → c 33 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k348 hu a7
   let p1:=nn (fun hu=>k93 a2 a3 hu)
   let p2:=fun hu=>k352 hu p1
   let p3:=nn (fun hu=>k50 hu p0 p2)
   let p4:=fun hu=>k344 p3 hu
   let p5:=nn (fun hu=>k66 a0 a1 hu)
   let p6:=fun hu=>k340 hu p5
   let p7:=nn (fun hu=>k46 hu a5 p6)
   let p8:=fun hu=>k341 p7 hu
   k666 a2 p4 a3 a0 a4 p8 a6 a7
  have k671:c 50 ≠ 0 → c 50 ≠ 1 → c 22 ≠ 1 → c 62 ≠ 0 → c 29 ≠ 1 → c 33 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k434 a6 hu
   let p1:=nn (fun hu=>k93 a0 a1 hu)
   let p2:=fun hu=>k447 p1 hu
   let p3:=nn (fun hu=>k116 hu p0 p2)
   let p4:=fun hu=>k448 hu p3
   let p5:=fun hu=>k129 hu a6
   let p6:=fun hu=>k297 hu p3
   let p7:=nn (fun hu=>k31 p6 a2 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k2 hu p5 p8)
   let p10:=fun hu=>k123 p9 hu
   let p11:=fun hu=>k467 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k327 p12 hu
   let p14:=nn (fun hu=>k56 a5 hu p13)
   let p15:=fun hu=>k369 p14 hu
   let p16:=nn (fun hu=>k670 hu p15 a0 a1 a3 a4 a5 a6)
   let p17:=fun hu=>k247 hu p16
   let p18:=fun hu=>k125 p9 hu
   let p19:=fun hu=>k468 hu
   let p20:=nn (fun hu=>k61 p18 p19 hu)
   let p21:=fun hu=>k246 hu p20
   let p22:=nn (fun hu=>k23 p17 hu p21)
   let p23:=fun hu=>k251 p22 hu
   let p24:=fun hu=>k392 p16 hu
   let p25:=fun hu=>k437 a6 hu
   let p26:=nn (fun hu=>k117 p24 p25 hu)
   let p27:=fun hu=>k452 hu p26
   k96 p4 p23 p27
  have k672:c 5 ≠ 1 → c 5 ≠ 0 → c 37 ≠ 2 → c 29 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k509 hu a0 a4 a2
   let p1:=nn (fun hu=>k7 a1 a0 hu)
   let p2:=fun hu=>k163 p1 hu
   k46 p0 a3 p2
  have k673:c 62 ≠ 0 → c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k669 hu a1 a2 a3)
   let p1:=fun hu=>k400 p0 hu
   let p2:=nn (fun hu=>k114 a0 hu p1)
   let p3:=fun hu=>k443 hu p2
   let p4:=fun hu=>k295 hu p2
   let p5:=fun hu=>k415 hu a3
   let p6:=nn (fun hu=>k77 hu p5 a2)
   let p7:=fun hu=>k376 hu p6
   let p8:=fun hu=>k375 hu p0
   let p9:=nn (fun hu=>k58 p7 hu p8)
   let p10:=fun hu=>k336 hu p9
   let p11:=nn (fun hu=>k671 hu p3 p4 a0 p10 a1 a3)
   let p12:=fun hu=>k439 p11 hu
   let p13:=fun hu=>k397 p0 hu
   let p14:=nn (fun hu=>k99 p12 hu p13)
   let p15:=fun hu=>k387 hu p14
   let p16:=fun hu=>k350 hu p11
   let p17:=fun hu=>k348 hu a3
   let p18:=nn (fun hu=>k50 p16 p17 hu)
   let p19:=fun hu=>k346 p18 hu
   let p20:=nn (fun hu=>k62 hu p15 p19)
   let p21:=fun hu=>k167 hu p20
   let p22:=fun hu=>k445 p11 hu
   let p23:=fun hu=>k610 a3 p22 p4 hu
   let p24:=nn (fun hu=>k672 hu p21 p23 p10 a1)
   let p25:=fun hu=>k159 p24 hu
   let p26:=nn (fun hu=>k661 p20 hu a2 a3)
   let p27:=fun hu=>k218 hu p26
   let p28:=nn (fun hu=>k16 hu p25 p27)
   let p29:=fun hu=>k212 p28 hu
   let p30:=fun hu=>k469 hu
   let p31:=fun hu=>k165 p24 hu
   let p32:=nn (fun hu=>k56 a1 p31 hu)
   let p33:=fun hu=>k372 p32 hu
   k78 p29 p30 p33
  have k674:c 26 = 0 → c 17 ≠ 2 → c 22 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k24 p0 hu a1)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k123 hu a0
   let p4:=nn (fun hu=>k2 p3 a3 hu)
   let p5:=fun hu=>k122 p4 hu
   k31 a2 p2 p5
  have k675:c 36 = 0 → c 50 ≠ 0 → c 53 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 a0 hu
   let p1:=nn (fun hu=>k99 p0 hu a2)
   let p2:=fun hu=>k440 hu p1
   let p3:=fun hu=>k344 hu a0
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k352 p4 hu
   k93 a1 p2 p5
  have k676:c 37 = 0 → c 0 = 0 → c 64 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k247 hu a0
   let p1:=fun hu=>k125 a1 hu
   let p2:=fun hu=>k468 hu
   let p3:=nn (fun hu=>k61 p1 p2 hu)
   let p4:=fun hu=>k246 hu p3
   let p5:=nn (fun hu=>k23 p0 hu p4)
   let p6:=fun hu=>k131 a1 hu
   let p7:=fun hu=>k392 a0 hu
   let p8:=nn (fun hu=>k117 p7 a2 hu)
   let p9:=fun hu=>k452 hu p8
   let p10:=nn (fun hu=>k96 p6 hu p9)
   k251 p5 p10
  have k677:c 33 ≠ 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k673 hu a0 a1 a2)
   let p1:=fun hu=>k442 hu p0
   let p2:=nn (fun hu=>k669 hu a0 a1 a2)
   let p3:=fun hu=>k397 p2 hu
   let p4:=fun hu=>k348 hu a2
   let p5:=fun hu=>k675 hu p1 p3 p4
   let p6:=fun hu=>k129 hu a2
   let p7:=fun hu=>k456 hu p0
   let p8:=fun hu=>k415 hu a2
   let p9:=nn (fun hu=>k77 hu p8 a1)
   let p10:=fun hu=>k225 hu p9
   let p11:=fun hu=>k656 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k102 p7 p13 hu)
   let p15:=fun hu=>k267 hu p14
   let p16:=fun hu=>k294 hu p0
   let p17:=fun hu=>k674 hu p15 p16 p6
   let p18:=fun hu=>k467 hu
   let p19:=nn (fun hu=>k42 p17 p18 hu)
   let p20:=fun hu=>k124 hu p19
   let p21:=nn (fun hu=>k2 hu p6 p20)
   let p22:=fun hu=>k437 a2 hu
   let p23:=fun hu=>k676 hu p21 p22
   let p24:=fun hu=>k327 p19 hu
   let p25:=nn (fun hu=>k56 a0 hu p24)
   let p26:=fun hu=>k369 p25 hu
   let p27:=nn (fun hu=>k66 p23 p26 hu)
   let p28:=fun hu=>k376 hu p9
   let p29:=fun hu=>k375 hu p2
   let p30:=nn (fun hu=>k58 p28 hu p29)
   let p31:=fun hu=>k336 hu p30
   let p32:=nn (fun hu=>k590 p27 p31 hu a0)
   let p33:=fun hu=>k169 p32 hu
   let p34:=nn (fun hu=>k62 p5 hu p33)
   let p35:=fun hu=>k340 hu p27
   let p36:=nn (fun hu=>k46 hu p31 p35)
   let p37:=fun hu=>k341 p36 hu
   let p38:=nn (fun hu=>k99 p37 hu p3)
   k387 p34 p38
  have k678:c 49 = 1 → c 12 ≠ 2 → c 27 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k569 a0 a1 hu)
   let p1:=fun hu=>k318 p0 hu
   let p2:=fun hu=>k310 hu a0
   let p3:=nn (fun hu=>k35 a3 p2 hu)
   let p4:=fun hu=>k302 p3 hu
   k43 p1 a2 p4
  have k679:c 38 = 2 → c 53 ≠ 1 → c 29 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k397 a0 hu
   let p1:=nn (fun hu=>k99 hu a1 p0)
   let p2:=fun hu=>k341 hu p1
   let p3:=fun hu=>k375 hu a0
   let p4:=nn (fun hu=>k58 a3 hu p3)
   let p5:=fun hu=>k336 hu p4
   k46 p2 p5 a2
  have k680:c 62 = 2 → c 0 = 0 → c 55 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k296 hu a0
   let p1:=nn (fun hu=>k664 a1 hu p0)
   let p2:=fun hu=>k458 hu a0
   let p3:=nn (fun hu=>k102 hu a2 p2)
   k265 p1 p3
  have k681:c 36 = 2 → c 49 ≠ 1 → c 12 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=nn (fun hu=>k89 hu a1 p0)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k169 hu a0
   let p4:=nn (fun hu=>k7 a3 hu p3)
   let p5:=fun hu=>k159 p4 hu
   k16 p2 p5 a2
  have k682:c 62 ≠ 0 → c 37 = 2 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k415 hu a3
   let p1:=nn (fun hu=>k77 hu p0 a2)
   let p2:=fun hu=>k225 hu p1
   let p3:=fun hu=>k67 hu a1
   let p4:=fun hu=>k68 hu a1
   let p5:=fun hu=>k614 p3 p4 hu
   let p6:=nn (fun hu=>k19 p2 hu p5)
   let p7:=fun hu=>k223 p6 hu
   let p8:=fun hu=>k437 a3 hu
   let p9:=fun hu=>k394 a1 hu
   let p10:=nn (fun hu=>k117 hu p8 p9)
   let p11:=fun hu=>k451 hu p10
   let p12:=fun hu=>k229 p6 hu
   let p13:=nn (fun hu=>k667 a1 hu p11 a0 p12 a3)
   let p14:=fun hu=>k445 hu p13
   let p15:=fun hu=>k129 hu a3
   let p16:=fun hu=>k249 hu a1
   let p17:=fun hu=>k520 hu p16 p11
   let p18:=nn (fun hu=>k2 hu p15 p17)
   let p19:=fun hu=>k680 hu p18 p12
   let p20:=nn (fun hu=>k114 a0 hu p19)
   let p21:=fun hu=>k443 hu p20
   let p22:=nn (fun hu=>k93 p14 p21 hu)
   let p23:=fun hu=>k441 p22 hu
   let p24:=fun hu=>k348 hu a3
   let p25:=fun hu=>k675 hu p14 p23 p24
   let p26:=nn (fun hu=>k677 hu a2 a3)
   let p27:=fun hu=>k371 p26 hu
   let p28:=fun hu=>k469 hu
   let p29:=nn (fun hu=>k78 p27 p28 hu)
   let p30:=fun hu=>k213 hu p29
   let p31:=fun hu=>k220 p6 hu
   let p32:=fun hu=>k306 hu p1
   let p33:=fun hu=>k678 hu p30 p31 p32
   let p34:=fun hu=>k164 hu p26
   let p35:=fun hu=>k681 hu p33 p30 p34
   let p36:=nn (fun hu=>k62 p25 hu p35)
   let p37:=fun hu=>k387 p36 hu
   let p38:=fun hu=>k340 hu a1
   let p39:=fun hu=>k376 hu p1
   let p40:=fun hu=>k679 hu p37 p38 p39
   let p41:=nn (fun hu=>k69 hu p7 p40)
   let p42:=nn (fun hu=>k99 hu p37 p23)
   k395 p41 p42
  have k683:c 37 = 2 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k682 hu a0 a1 a2)
   let p1:=fun hu=>k442 hu p0
   let p2:=fun hu=>k398 hu p0
   let p3:=fun hu=>k415 hu a2
   let p4:=nn (fun hu=>k77 hu p3 a1)
   let p5:=fun hu=>k225 hu p4
   let p6:=fun hu=>k67 hu a0
   let p7:=fun hu=>k68 hu a0
   let p8:=fun hu=>k614 p6 p7 hu
   let p9:=nn (fun hu=>k19 p5 hu p8)
   let p10:=fun hu=>k223 p9 hu
   let p11:=nn (fun hu=>k69 p2 p10 hu)
   let p12:=fun hu=>k397 p11 hu
   let p13:=fun hu=>k348 hu a2
   let p14:=fun hu=>k675 hu p1 p12 p13
   let p15:=nn (fun hu=>k677 hu a1 a2)
   let p16:=fun hu=>k371 p15 hu
   let p17:=fun hu=>k469 hu
   let p18:=nn (fun hu=>k78 p16 p17 hu)
   let p19:=fun hu=>k213 hu p18
   let p20:=fun hu=>k220 p9 hu
   let p21:=fun hu=>k306 hu p4
   let p22:=fun hu=>k678 hu p19 p20 p21
   let p23:=fun hu=>k164 hu p15
   let p24:=fun hu=>k681 hu p22 p19 p23
   let p25:=nn (fun hu=>k62 p14 hu p24)
   let p26:=fun hu=>k340 hu a0
   let p27:=fun hu=>k376 hu p4
   let p28:=nn (fun hu=>k679 p11 hu p26 p27)
   k387 p25 p28
  have k684:c 62 = 0 → c 36 = 0 → c 38 ≠ 1 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu a0
   let p1:=nn (fun hu=>k69 p0 a2 hu)
   let p2:=fun hu=>k442 hu a0
   let p3:=nn (fun hu=>k675 a1 p2 hu a3)
   k397 p1 p3
  have k685:c 36 = 0 → c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k415 hu a2
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k225 hu p1
   let p3:=fun hu=>k653 a0 hu
   let p4:=nn (fun hu=>k19 p2 hu p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k348 hu a2
   let p7:=fun hu=>k684 hu a0 p5 p6
   let p8:=fun hu=>k129 hu a2
   let p9:=nn (fun hu=>k677 hu a1 a2)
   let p10:=fun hu=>k326 hu p9
   let p11:=fun hu=>k467 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k124 hu p12
   let p14:=nn (fun hu=>k2 hu p8 p13)
   let p15:=fun hu=>k229 p4 hu
   let p16:=fun hu=>k680 hu p14 p15
   let p17:=nn (fun hu=>k114 p7 hu p16)
   let p18:=fun hu=>k443 hu p17
   let p19:=fun hu=>k344 hu a0
   let p20:=nn (fun hu=>k50 p19 p6 hu)
   let p21:=fun hu=>k352 p20 hu
   let p22:=nn (fun hu=>k93 hu p18 p21)
   let p23:=fun hu=>k445 p22 hu
   let p24:=fun hu=>k434 a2 hu
   let p25:=fun hu=>k120 p14 hu
   let p26:=fun hu=>k295 hu p17
   let p27:=nn (fun hu=>k31 p25 p26 hu)
   let p28:=fun hu=>k299 p27 hu
   k116 p23 p24 p28
  have k686:c 41 ≠ 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k415 hu a1
   let p1:=nn (fun hu=>k77 hu p0 a0)
   let p2:=fun hu=>k225 hu p1
   let p3:=fun hu=>k656 hu
   let p4:=nn (fun hu=>k19 p2 hu p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k685 hu a0 a1
   let p7:=nn (fun hu=>k677 hu a0 a1)
   let p8:=fun hu=>k371 p7 hu
   let p9:=fun hu=>k469 hu
   let p10:=nn (fun hu=>k78 p8 p9 hu)
   let p11:=fun hu=>k213 hu p10
   let p12:=fun hu=>k220 p4 hu
   let p13:=fun hu=>k306 hu p1
   let p14:=fun hu=>k678 hu p11 p12 p13
   let p15:=fun hu=>k164 hu p7
   let p16:=fun hu=>k681 hu p14 p11 p15
   let p17:=nn (fun hu=>k62 p6 hu p16)
   let p18:=fun hu=>k387 p17 hu
   let p19:=fun hu=>k168 hu p17
   let p20:=nn (fun hu=>k7 p15 p19 hu)
   let p21:=fun hu=>k163 p20 hu
   let p22:=fun hu=>k376 hu p1
   let p23:=fun hu=>k679 hu p18 p21 p22
   let p24:=nn (fun hu=>k69 hu p5 p23)
   let p25:=fun hu=>k398 p24 hu
   let p26:=fun hu=>k129 hu a1
   let p27:=fun hu=>k326 hu p7
   let p28:=fun hu=>k467 hu
   let p29:=nn (fun hu=>k42 p27 p28 hu)
   let p30:=fun hu=>k124 hu p29
   let p31:=nn (fun hu=>k2 hu p26 p30)
   let p32:=fun hu=>k229 p4 hu
   let p33:=fun hu=>k680 hu p31 p32
   let p34:=nn (fun hu=>k114 p25 hu p33)
   let p35:=fun hu=>k443 hu p34
   let p36:=fun hu=>k368 p7 hu
   let p37:=fun hu=>k683 hu a0 a1
   let p38:=nn (fun hu=>k66 p36 hu p37)
   let p39:=fun hu=>k339 hu p38
   let p40:=nn (fun hu=>k46 hu p39 p21)
   let p41:=fun hu=>k341 p40 hu
   let p42:=nn (fun hu=>k99 p41 p18 hu)
   let p43:=fun hu=>k441 hu p42
   let p44:=nn (fun hu=>k93 hu p35 p43)
   let p45:=fun hu=>k445 p44 hu
   let p46:=fun hu=>k434 a1 hu
   let p47:=fun hu=>k120 p31 hu
   let p48:=fun hu=>k295 hu p34
   let p49:=nn (fun hu=>k31 p47 p48 hu)
   let p50:=fun hu=>k299 p49 hu
   k116 p45 p46 p50
  have k687:c 22 ≠ 1 → c 34 ≠ 0 → c 50 = 0 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 hu a3
   let p1:=fun hu=>k65 a3 hu
   let p2:=nn (fun hu=>k686 hu a4)
   let p3:=fun hu=>k378 hu p2
   let p4:=nn (fun hu=>k58 a1 hu p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k445 a2 hu
   let p7:=fun hu=>k610 a4 p6 a0 hu
   let p8:=fun hu=>k439 a2 hu
   let p9:=fun hu=>k387 a3 hu
   let p10:=nn (fun hu=>k99 p8 p9 hu)
   let p11:=fun hu=>k397 hu p10
   let p12:=nn (fun hu=>k659 p0 p1 p5 p7 p11 hu a1)
   let p13:=fun hu=>k326 hu p12
   let p14:=fun hu=>k467 hu
   let p15:=fun hu=>k434 a4 hu
   let p16:=nn (fun hu=>k116 p6 p15 hu)
   let p17:=fun hu=>k299 hu p16
   let p18:=nn (fun hu=>k31 hu a0 p17)
   let p19:=fun hu=>k120 hu p18
   let p20:=fun hu=>k129 hu a4
   let p21:=nn (fun hu=>k2 p19 p20 hu)
   let p22:=fun hu=>k124 p21 hu
   k42 p13 p14 p22
  have k688:c 38 = 0 → c 50 = 0 → c 62 ≠ 0 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu a0
   let p1:=nn (fun hu=>k686 hu a4)
   let p2:=fun hu=>k378 hu p1
   let p3:=nn (fun hu=>k58 p0 hu p2)
   let p4:=fun hu=>k336 hu p3
   let p5:=fun hu=>k387 a3 hu
   let p6:=fun hu=>k70 a0 hu
   let p7:=fun hu=>k527 hu p0 p5 p6
   let p8:=nn (fun hu=>k46 hu p4 p7)
   let p9:=fun hu=>k168 hu a3
   let p10:=fun hu=>k467 hu
   let p11:=nn (fun hu=>k687 hu p0 a1 a3 a4)
   let p12:=fun hu=>k295 p11 hu
   let p13:=nn (fun hu=>k114 a2 p12 hu)
   let p14:=fun hu=>k222 hu a0
   let p15:=fun hu=>k640 p9 hu
   let p16:=nn (fun hu=>k19 p14 hu p15)
   let p17:=fun hu=>k229 p16 hu
   let p18:=fun hu=>k680 p13 hu p17
   let p19:=fun hu=>k129 hu a4
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k124 p20 hu
   let p22:=nn (fun hu=>k42 hu p10 p21)
   let p23:=fun hu=>k326 p22 hu
   let p24:=nn (fun hu=>k509 p8 p9 p23 hu)
   let p25:=fun hu=>k445 a1 hu
   let p26:=nn (fun hu=>k667 p24 p25 hu a2 p17 a4)
   let p27:=fun hu=>k451 p26 hu
   let p28:=fun hu=>k437 a4 hu
   let p29:=fun hu=>k394 p24 hu
   k117 p27 p28 p29
  have k689:c 50 = 0 → c 62 ≠ 0 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k688 hu a0 a1 a2 a3
   let p1:=fun hu=>k439 a0 hu
   let p2:=fun hu=>k387 a2 hu
   let p3:=nn (fun hu=>k99 p1 p2 hu)
   let p4:=fun hu=>k397 hu p3
   let p5:=nn (fun hu=>k69 p0 hu p4)
   let p6:=fun hu=>k223 hu p5
   let p7:=fun hu=>k168 hu a2
   let p8:=fun hu=>k640 p7 hu
   let p9:=nn (fun hu=>k19 hu p6 p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k399 p5 hu
   let p12:=nn (fun hu=>k114 a1 p11 hu)
   let p13:=fun hu=>k458 hu p12
   let p14:=nn (fun hu=>k102 p10 hu p13)
   let p15:=fun hu=>k63 hu a2
   let p16:=fun hu=>k374 hu p5
   let p17:=nn (fun hu=>k686 hu a3)
   let p18:=fun hu=>k378 hu p17
   let p19:=nn (fun hu=>k58 hu p16 p18)
   let p20:=nn (fun hu=>k511 p19 hu p1 p4)
   let p21:=fun hu=>k339 p20 hu
   let p22:=fun hu=>k379 p19 hu
   let p23:=fun hu=>k437 a3 hu
   let p24:=nn (fun hu=>k117 p22 p23 hu)
   let p25:=fun hu=>k394 hu p24
   let p26:=nn (fun hu=>k66 hu p21 p25)
   let p27:=fun hu=>k368 hu p26
   let p28:=fun hu=>k471 hu
   let p29:=fun hu=>k467 hu
   let p30:=fun hu=>k676 p26 hu p23
   let p31:=fun hu=>k129 hu a3
   let p32:=nn (fun hu=>k2 p30 p31 hu)
   let p33:=fun hu=>k124 p32 hu
   let p34:=nn (fun hu=>k42 hu p29 p33)
   let p35:=fun hu=>k256 hu p34
   let p36:=fun hu=>k266 hu p14
   let p37:=nn (fun hu=>k24 p35 p36 hu)
   let p38:=fun hu=>k269 p37 hu
   let p39:=nn (fun hu=>k112 hu p28 p38)
   let p40:=fun hu=>k324 hu p39
   let p41:=fun hu=>k205 hu p39
   let p42:=fun hu=>k469 hu
   let p43:=fun hu=>k264 p37 hu
   let p44:=nn (fun hu=>k78 hu p42 p43)
   let p45:=fun hu=>k212 hu p44
   let p46:=fun hu=>k94 a0 hu
   let p47:=nn (fun hu=>k506 p14 p15 p27 p40 p41 hu p45 p4 p46 p24)
   let p48:=fun hu=>k309 hu p47
   let p49:=nn (fun hu=>k513 p9 hu p41 p13)
   let p50:=fun hu=>k301 hu p49
   let p51:=fun hu=>k350 hu a0
   let p52:=fun hu=>k345 hu a2
   let p53:=nn (fun hu=>k50 p51 p52 hu)
   let p54:=fun hu=>k305 hu p53
   k35 p48 p50 p54
  have k690:c 17 = 2 → c 33 ≠ 0 → c 64 = 2 → c 13 = 0 → c 62 = 2 → c 36 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k228 a3 hu
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k471 hu
   let p4:=fun hu=>k269 a0 hu
   let p5:=nn (fun hu=>k112 hu p3 p4)
   let p6:=fun hu=>k324 hu p5
   let p7:=fun hu=>k205 hu p5
   let p8:=fun hu=>k469 hu
   let p9:=fun hu=>k264 a0 hu
   let p10:=nn (fun hu=>k78 hu p8 p9)
   let p11:=fun hu=>k212 hu p10
   let p12:=fun hu=>k400 hu a4
   let p13:=fun hu=>k444 hu a4
   let p14:=nn (fun hu=>k506 p2 a5 a1 p6 p7 hu p11 p12 p13 a2)
   let p15:=fun hu=>k309 hu p14
   let p16:=nn (fun hu=>k513 a3 hu p7 p1)
   let p17:=fun hu=>k301 hu p16
   k35 p15 p17 a6
  have k691:c 33 ≠ 0 → c 38 = 1 → c 62 = 2 → c 36 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 hu a4
   let p1:=fun hu=>k223 hu a1
   let p2:=fun hu=>k593 a2 hu
   let p3:=nn (fun hu=>k19 hu p1 p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k458 hu a2
   let p6:=nn (fun hu=>k102 p4 hu p5)
   let p7:=fun hu=>k266 hu p6
   let p8:=fun hu=>k374 hu a1
   let p9:=nn (fun hu=>k686 hu a4)
   let p10:=fun hu=>k378 hu p9
   let p11:=nn (fun hu=>k58 hu p8 p10)
   let p12:=fun hu=>k379 p11 hu
   let p13:=fun hu=>k437 a4 hu
   let p14:=nn (fun hu=>k117 p12 p13 hu)
   let p15:=fun hu=>k308 hu p9
   let p16:=fun hu=>k690 hu a0 p14 p3 a2 a3 p15
   let p17:=nn (fun hu=>k24 hu p7 p16)
   let p18:=fun hu=>k256 p17 hu
   let p19:=fun hu=>k467 hu
   let p20:=nn (fun hu=>k42 p18 p19 hu)
   let p21:=fun hu=>k124 hu p20
   let p22:=nn (fun hu=>k2 hu p0 p21)
   let p23:=fun hu=>k676 hu p22 p13
   let p24:=fun hu=>k327 p20 hu
   let p25:=nn (fun hu=>k56 a0 hu p24)
   let p26:=fun hu=>k369 p25 hu
   let p27:=fun hu=>k394 hu p14
   k66 p23 p26 p27
  have k692:c 38 = 1 → c 62 = 2 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k63 hu a2
   let p1:=nn (fun hu=>k691 hu a0 a1 p0 a3)
   let p2:=fun hu=>k368 p1 hu
   let p3:=fun hu=>k374 hu a0
   let p4:=nn (fun hu=>k686 hu a3)
   let p5:=fun hu=>k378 hu p4
   let p6:=nn (fun hu=>k58 hu p3 p5)
   let p7:=fun hu=>k335 hu p6
   let p8:=fun hu=>k164 hu p1
   let p9:=fun hu=>k168 hu a2
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k163 p10 hu
   let p12:=nn (fun hu=>k46 p7 hu p11)
   let p13:=fun hu=>k339 p12 hu
   let p14:=fun hu=>k379 p6 hu
   let p15:=fun hu=>k437 a3 hu
   let p16:=nn (fun hu=>k117 p14 p15 hu)
   let p17:=fun hu=>k394 hu p16
   k66 p2 p13 p17
  have k693:c 62 = 2 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k692 hu a0 a1 a2
   let p1:=fun hu=>k400 hu a0
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k222 hu p2
   let p4:=fun hu=>k593 a0 hu
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k229 p5 hu
   let p7:=fun hu=>k680 a0 hu p6
   let p8:=fun hu=>k129 hu a2
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k373 hu p2
   let p11:=nn (fun hu=>k686 hu a2)
   let p12:=fun hu=>k378 hu p11
   let p13:=nn (fun hu=>k58 p10 hu p12)
   let p14:=fun hu=>k336 hu p13
   let p15:=fun hu=>k387 a1 hu
   let p16:=fun hu=>k527 hu p10 p15 p1
   let p17:=nn (fun hu=>k46 hu p14 p16)
   let p18:=fun hu=>k168 hu a1
   let p19:=fun hu=>k467 hu
   let p20:=fun hu=>k124 p9 hu
   let p21:=nn (fun hu=>k42 hu p19 p20)
   let p22:=fun hu=>k326 p21 hu
   let p23:=nn (fun hu=>k509 p17 p18 p22 hu)
   let p24:=fun hu=>k249 hu p23
   let p25:=nn (fun hu=>k520 p9 p24 hu)
   let p26:=fun hu=>k437 a2 hu
   let p27:=fun hu=>k394 p23 hu
   let p28:=nn (fun hu=>k117 hu p26 p27)
   k451 p25 p28
  have k694:c 29 = 1 → c 37 ≠ 0 → c 38 = 2 → c 53 ≠ 1 → c 64 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k49 a0 hu
   let p1:=nn (fun hu=>k679 a2 a3 p0 hu)
   let p2:=fun hu=>k379 p1 hu
   let p3:=fun hu=>k339 a0 hu
   let p4:=nn (fun hu=>k66 a1 p3 hu)
   let p5:=fun hu=>k394 p4 hu
   k117 p2 a4 p5
  have k695:c 62 ≠ 0 → c 36 = 1 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k168 hu a1
   let p1:=fun hu=>k387 a1 hu
   let p2:=fun hu=>k689 hu a0 a1 a2
   let p3:=fun hu=>k693 hu a1 a2
   let p4:=nn (fun hu=>k114 a0 hu p3)
   let p5:=fun hu=>k443 hu p4
   let p6:=nn (fun hu=>k93 p2 p5 hu)
   let p7:=fun hu=>k441 p6 hu
   let p8:=nn (fun hu=>k99 hu p1 p7)
   let p9:=fun hu=>k341 hu p8
   let p10:=fun hu=>k129 hu a2
   let p11:=fun hu=>k434 a2 hu
   let p12:=fun hu=>k447 p6 hu
   let p13:=nn (fun hu=>k116 hu p11 p12)
   let p14:=fun hu=>k297 hu p13
   let p15:=fun hu=>k295 hu p4
   let p16:=nn (fun hu=>k31 p14 p15 hu)
   let p17:=fun hu=>k122 hu p16
   let p18:=nn (fun hu=>k2 hu p10 p17)
   let p19:=fun hu=>k437 a2 hu
   let p20:=fun hu=>k676 hu p18 p19
   let p21:=fun hu=>k395 hu p8
   let p22:=fun hu=>k399 hu p4
   let p23:=nn (fun hu=>k69 p21 p22 hu)
   let p24:=fun hu=>k694 hu p20 p23 p1 p19
   let p25:=nn (fun hu=>k46 p9 p24 hu)
   let p26:=fun hu=>k163 hu p25
   let p27:=nn (fun hu=>k7 hu p0 p26)
   let p28:=nn (fun hu=>k671 p2 p5 p15 a0 p24 hu a2)
   k164 p27 p28
  have k696:c 33 = 0 → c 38 = 2 → c 36 = 1 → c 64 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 a2 hu
   let p1:=fun hu=>k397 a1 hu
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=fun hu=>k368 a0 hu
   let p5:=fun hu=>k694 hu p4 a1 p0 a3
   let p6:=fun hu=>k164 hu a0
   let p7:=fun hu=>k168 hu a2
   let p8:=nn (fun hu=>k7 p6 p7 hu)
   let p9:=fun hu=>k163 p8 hu
   k46 p3 p5 p9
  have k697:c 17 = 2 → c 55 ≠ 0 → c 5 ≠ 1 → c 36 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k269 a0 hu
   let p2:=nn (fun hu=>k112 hu p0 p1)
   let p3:=fun hu=>k205 hu p2
   let p4:=fun hu=>k267 a0 hu
   let p5:=nn (fun hu=>k102 a1 hu p4)
   let p6:=fun hu=>k203 hu p5
   let p7:=nn (fun hu=>k14 p3 p6 hu)
   let p8:=fun hu=>k201 p7 hu
   let p9:=fun hu=>k576 hu a3 a2 a0 p8
   let p10:=nn (fun hu=>k35 p9 hu a4)
   let p11:=fun hu=>k229 hu p5
   let p12:=fun hu=>k640 a2 hu
   let p13:=nn (fun hu=>k19 hu p11 p12)
   let p14:=nn (fun hu=>k513 p13 hu p3 p4)
   k301 p10 p14
  have k698:c 38 = 2 → c 37 ≠ 0 → c 33 ≠ 2 → c 36 = 1 → c 64 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k387 a3 hu
   let p1:=fun hu=>k397 a0 hu
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=fun hu=>k694 hu a1 a0 p0 a4
   let p5:=nn (fun hu=>k46 p3 p4 hu)
   let p6:=fun hu=>k696 hu a0 a3 a4
   let p7:=nn (fun hu=>k56 p6 hu a2)
   let p8:=fun hu=>k369 p7 hu
   let p9:=nn (fun hu=>k66 a1 p8 hu)
   k340 p5 p9
  have k699:c 36 = 1 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k129 hu a1
   let p1:=nn (fun hu=>k695 hu a0 a1)
   let p2:=fun hu=>k456 hu p1
   let p3:=fun hu=>k168 hu a0
   let p4:=fun hu=>k65 a0 hu
   let p5:=nn (fun hu=>k686 hu a1)
   let p6:=fun hu=>k308 hu p5
   let p7:=fun hu=>k697 hu p2 p3 p4 p6
   let p8:=fun hu=>k294 hu p1
   let p9:=fun hu=>k674 hu p7 p8 p0
   let p10:=fun hu=>k467 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k124 hu p11
   let p13:=nn (fun hu=>k2 hu p0 p12)
   let p14:=fun hu=>k437 a1 hu
   let p15:=fun hu=>k676 hu p13 p14
   let p16:=fun hu=>k398 hu p1
   let p17:=fun hu=>k327 p11 hu
   let p18:=fun hu=>k698 hu p15 p17 a0 p14
   let p19:=nn (fun hu=>k69 p16 hu p18)
   let p20:=fun hu=>k374 hu p19
   let p21:=fun hu=>k378 hu p5
   let p22:=nn (fun hu=>k58 hu p20 p21)
   let p23:=fun hu=>k379 p22 hu
   let p24:=nn (fun hu=>k117 p23 p14 hu)
   let p25:=fun hu=>k394 hu p24
   let p26:=nn (fun hu=>k66 p15 hu p25)
   let p27:=fun hu=>k369 hu p26
   let p28:=nn (fun hu=>k56 hu p27 p17)
   let p29:=fun hu=>k164 hu p28
   let p30:=fun hu=>k335 hu p22
   let p31:=fun hu=>k339 hu p26
   let p32:=nn (fun hu=>k46 p30 p31 hu)
   let p33:=fun hu=>k163 hu p32
   k7 p29 p3 p33
  have k700:c 36 = 2 → c 33 = 0 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu a2
   let p1:=fun hu=>k346 hu a0
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k303 hu p2
   let p4:=nn (fun hu=>k686 hu a2)
   let p5:=fun hu=>k308 hu p4
   let p6:=nn (fun hu=>k35 p3 hu p5)
   let p7:=fun hu=>k371 a1 hu
   let p8:=fun hu=>k469 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k213 hu p9
   let p11:=fun hu=>k164 hu a1
   let p12:=nn (fun hu=>k681 a0 hu p10 p11)
   k310 p6 p12
  have k701:c 53 ≠ 2 → c 33 = 0 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k699 hu a3
   let p1:=fun hu=>k700 hu a1 a3
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k348 hu a3
   let p4:=nn (fun hu=>k675 p2 hu a0 p3)
   let p5:=fun hu=>k442 p4 hu
   let p6:=fun hu=>k129 hu a3
   let p7:=fun hu=>k326 hu a1
   let p8:=fun hu=>k467 hu
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k124 hu p9
   let p11:=nn (fun hu=>k2 hu p6 p10)
   let p12:=fun hu=>k120 p11 hu
   let p13:=fun hu=>k445 p4 hu
   let p14:=fun hu=>k434 a3 hu
   let p15:=nn (fun hu=>k116 p13 p14 hu)
   let p16:=fun hu=>k299 hu p15
   let p17:=nn (fun hu=>k31 p12 hu p16)
   let p18:=fun hu=>k295 p17 hu
   let p19:=fun hu=>k386 p2 hu
   let p20:=nn (fun hu=>k99 p19 hu a0)
   let p21:=fun hu=>k396 hu p20
   let p22:=nn (fun hu=>k69 hu p21 a2)
   let p23:=fun hu=>k222 hu p22
   let p24:=fun hu=>k650 a1 hu
   let p25:=nn (fun hu=>k19 p23 hu p24)
   let p26:=fun hu=>k229 p25 hu
   let p27:=fun hu=>k680 hu p11 p26
   k114 p5 p18 p27
  have k702:c 62 = 1 → c 50 ≠ 2 → c 22 ≠ 0 → c 63 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k443 hu a0
   let p1:=nn (fun hu=>k93 hu p0 a1)
   let p2:=fun hu=>k445 p1 hu
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k31 a2 p3 hu)
   let p5:=fun hu=>k299 p4 hu
   k116 p2 a3 p5
  have k703:c 34 = 0 → c 53 ≠ 0 → c 37 ≠ 0 → c 38 ≠ 2 → c 64 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k511 a0 hu a1 a3)
   let p1:=fun hu=>k339 p0 hu
   let p2:=fun hu=>k379 a0 hu
   let p3:=nn (fun hu=>k117 p2 a4 hu)
   let p4:=fun hu=>k394 hu p3
   k66 a2 p1 p4
  have k704:c 33 = 0 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k701 hu a0 a1 a2)
   let p1:=fun hu=>k101 hu p0
   let p2:=fun hu=>k368 a0 hu
   let p3:=fun hu=>k437 a2 hu
   let p4:=fun hu=>k703 hu p1 p2 a1 p3
   let p5:=nn (fun hu=>k686 hu a2)
   let p6:=fun hu=>k378 hu p5
   let p7:=nn (fun hu=>k58 p4 hu p6)
   let p8:=fun hu=>k374 p7 hu
   let p9:=nn (fun hu=>k69 hu p8 a1)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k650 a0 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k699 hu a2
   let p14:=fun hu=>k700 hu a0 a2
   let p15:=nn (fun hu=>k62 hu p13 p14)
   let p16:=fun hu=>k348 hu a2
   let p17:=fun hu=>k684 hu p15 p8 p16
   let p18:=fun hu=>k441 hu p0
   let p19:=fun hu=>k129 hu a2
   let p20:=fun hu=>k326 hu a0
   let p21:=fun hu=>k467 hu
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k124 hu p22
   let p24:=nn (fun hu=>k2 hu p19 p23)
   let p25:=fun hu=>k120 p24 hu
   let p26:=fun hu=>k434 a2 hu
   let p27:=fun hu=>k702 hu p18 p25 p26
   let p28:=nn (fun hu=>k114 p17 p27 hu)
   let p29:=nn (fun hu=>k680 p28 p24 hu)
   k229 p12 p29
  have k705:c 0 = 0 → c 55 ≠ 1 → c 62 ≠ 0 → c 50 ≠ 2 → c 63 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=fun hu=>k702 hu a3 p0 a4
   let p2:=fun hu=>k680 hu a0 a1
   k114 a2 p1 p2
  have k706:c 37 = 2 → c 0 = 2 → c 64 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu a0
   let p1:=nn (fun hu=>k520 a1 p0 hu)
   let p2:=fun hu=>k394 a0 hu
   let p3:=nn (fun hu=>k117 hu a2 p2)
   k451 p1 p3
  have k707:c 34 ≠ 0 → c 36 = 0 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 a1 hu
   let p1:=fun hu=>k469 hu
   let p2:=fun hu=>k704 hu a2 a3
   let p3:=fun hu=>k64 a1 hu
   let p4:=nn (fun hu=>k686 hu a3)
   let p5:=fun hu=>k378 hu p4
   let p6:=nn (fun hu=>k58 a0 hu p5)
   let p7:=fun hu=>k336 hu p6
   let p8:=fun hu=>k374 p6 hu
   let p9:=nn (fun hu=>k69 hu p8 a2)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k653 a1 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k229 p12 hu
   let p14:=fun hu=>k348 hu a3
   let p15:=fun hu=>k684 hu a1 p8 p14
   let p16:=fun hu=>k344 hu a1
   let p17:=nn (fun hu=>k50 p16 p14 hu)
   let p18:=fun hu=>k352 p17 hu
   let p19:=fun hu=>k434 a3 hu
   let p20:=fun hu=>k705 hu p13 p15 p18 p19
   let p21:=fun hu=>k129 hu a3
   let p22:=nn (fun hu=>k2 p20 p21 hu)
   let p23:=fun hu=>k437 a3 hu
   let p24:=fun hu=>k706 hu p22 p23
   let p25:=nn (fun hu=>k659 hu p3 p7 p24 a2 p2 a0)
   let p26:=fun hu=>k165 p25 hu
   let p27:=nn (fun hu=>k56 p2 p26 hu)
   let p28:=fun hu=>k372 p27 hu
   let p29:=nn (fun hu=>k78 hu p1 p28)
   let p30:=fun hu=>k212 hu p29
   let p31:=fun hu=>k159 p25 hu
   let p32:=nn (fun hu=>k16 p30 p31 hu)
   let p33:=fun hu=>k218 p32 hu
   let p34:=nn (fun hu=>k89 p0 hu p33)
   let p35:=fun hu=>k220 p12 hu
   let p36:=fun hu=>k305 hu p17
   let p37:=fun hu=>k461 hu
   let p38:=fun hu=>k137 hu p32
   let p39:=nn (fun hu=>k4 hu p37 p38)
   let p40:=fun hu=>k138 p39 hu
   k507 p34 p35 p36 p40
  have k708:c 36 = 0 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k707 hu a0 a1 a2)
   let p1:=fun hu=>k373 p0 hu
   let p2:=nn (fun hu=>k69 p1 hu a1)
   let p3:=fun hu=>k223 hu p2
   let p4:=fun hu=>k653 a0 hu
   let p5:=nn (fun hu=>k19 hu p3 p4)
   let p6:=fun hu=>k228 p5 hu
   let p7:=fun hu=>k467 hu
   let p8:=fun hu=>k386 a0 hu
   let p9:=fun hu=>k437 a2 hu
   let p10:=nn (fun hu=>k703 p0 p8 hu a1 p9)
   let p11:=fun hu=>k676 p10 hu p9
   let p12:=fun hu=>k129 hu a2
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k124 p13 hu
   let p15:=nn (fun hu=>k42 hu p7 p14)
   let p16:=fun hu=>k256 hu p15
   let p17:=nn (fun hu=>k511 p0 hu p8 a1)
   let p18:=fun hu=>k162 hu p17
   let p19:=fun hu=>k64 a0 hu
   let p20:=fun hu=>k344 hu a0
   let p21:=fun hu=>k348 hu a2
   let p22:=nn (fun hu=>k50 p20 p21 hu)
   let p23:=fun hu=>k305 hu p22
   let p24:=fun hu=>k697 hu p6 p18 p19 p23
   let p25:=nn (fun hu=>k24 p16 hu p24)
   let p26:=fun hu=>k266 p25 hu
   let p27:=nn (fun hu=>k102 p6 p26 hu)
   let p28:=nn (fun hu=>k674 p15 p24 hu p12)
   let p29:=fun hu=>k294 p28 hu
   let p30:=fun hu=>k399 p2 hu
   let p31:=nn (fun hu=>k114 p29 p30 hu)
   k458 p27 p31
  have k709:c 38 = 1 → c 26 = 0 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k656 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k348 hu a3
   let p4:=fun hu=>k708 hu a2 a3
   let p5:=fun hu=>k699 hu a3
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k346 hu p6
   let p8:=nn (fun hu=>k50 hu p3 p7)
   let p9:=fun hu=>k303 hu p8
   let p10:=nn (fun hu=>k686 hu a3)
   let p11:=fun hu=>k308 hu p10
   let p12:=nn (fun hu=>k35 p9 hu p11)
   let p13:=fun hu=>k301 p12 hu
   let p14:=fun hu=>k399 a0 hu
   let p15:=fun hu=>k326 a1 hu
   let p16:=fun hu=>k691 p15 a0 hu p4 a3
   let p17:=nn (fun hu=>k114 hu p14 p16)
   let p18:=fun hu=>k294 hu p17
   let p19:=fun hu=>k129 hu a3
   let p20:=nn (fun hu=>k674 a1 hu p18 p19)
   let p21:=fun hu=>k267 p20 hu
   let p22:=nn (fun hu=>k513 p2 p13 hu p21)
   let p23:=fun hu=>k471 hu
   let p24:=fun hu=>k269 p20 hu
   let p25:=nn (fun hu=>k112 hu p23 p24)
   k205 p22 p25
  have k710:c 0 = 2 → c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k124 a0 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k709 hu p2 a1 a2
   let p4:=nn (fun hu=>k69 hu p3 a1)
   let p5:=fun hu=>k398 p4 hu
   let p6:=fun hu=>k348 hu a2
   let p7:=fun hu=>k708 hu a1 a2
   let p8:=fun hu=>k699 hu a2
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k346 hu p9
   let p11:=nn (fun hu=>k50 hu p6 p10)
   let p12:=fun hu=>k350 p11 hu
   let p13:=fun hu=>k395 p4 hu
   let p14:=fun hu=>k388 p9 hu
   let p15:=nn (fun hu=>k99 p13 hu p14)
   let p16:=fun hu=>k440 hu p15
   let p17:=fun hu=>k437 a2 hu
   let p18:=fun hu=>k373 hu p4
   let p19:=fun hu=>k545 hu p17 p18 a0
   let p20:=fun hu=>k704 hu a1 a2
   let p21:=nn (fun hu=>k671 p12 p16 hu p5 p19 p20 a2)
   let p22:=fun hu=>k295 p21 hu
   let p23:=nn (fun hu=>k93 p12 p16 hu)
   let p24:=fun hu=>k444 p23 hu
   k114 p5 p22 p24
  have k711:c 38 ≠ 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 a1 hu
   let p1:=fun hu=>k129 hu a1
   let p2:=fun hu=>k710 hu a0 a1
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k676 hu p3 p0
   let p5:=fun hu=>k704 hu a0 a1
   let p6:=fun hu=>k123 p3 hu
   let p7:=fun hu=>k467 hu
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k327 p8 hu
   let p10:=nn (fun hu=>k56 p5 hu p9)
   let p11:=fun hu=>k369 p10 hu
   let p12:=nn (fun hu=>k66 p4 p11 hu)
   let p13:=fun hu=>k394 p12 hu
   let p14:=nn (fun hu=>k117 hu p0 p13)
   let p15:=fun hu=>k379 hu p14
   let p16:=fun hu=>k708 hu a0 a1
   let p17:=fun hu=>k699 hu a1
   let p18:=nn (fun hu=>k62 p16 p17 hu)
   let p19:=fun hu=>k169 hu p18
   let p20:=nn (fun hu=>k590 p12 hu p19 p5)
   let p21:=fun hu=>k336 p20 hu
   let p22:=nn (fun hu=>k686 hu a1)
   let p23:=fun hu=>k378 hu p22
   k58 p15 p21 p23
  have k712:c 36 = 0 → c 22 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k711 hu a2)
   let p1:=fun hu=>k71 hu p0
   let p2:=fun hu=>k348 hu a2
   let p3:=fun hu=>k684 hu a0 p1 p2
   let p4:=fun hu=>k344 hu a0
   let p5:=nn (fun hu=>k50 p4 p2 hu)
   let p6:=fun hu=>k352 p5 hu
   let p7:=fun hu=>k434 a2 hu
   let p8:=fun hu=>k702 hu p6 a1 p7
   let p9:=fun hu=>k400 p0 hu
   k114 p3 p8 p9
  have k713:c 26 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k129 hu a1
   let p1:=fun hu=>k124 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k437 a1 hu
   let p4:=fun hu=>k676 hu p2 p3
   let p5:=fun hu=>k120 p2 hu
   let p6:=fun hu=>k712 hu p5 a1
   let p7:=fun hu=>k699 hu a1
   let p8:=nn (fun hu=>k62 p6 p7 hu)
   let p9:=fun hu=>k700 p8 hu a1
   let p10:=fun hu=>k327 a0 hu
   let p11:=nn (fun hu=>k56 p9 hu p10)
   let p12:=fun hu=>k369 p11 hu
   let p13:=nn (fun hu=>k66 p4 p12 hu)
   let p14:=fun hu=>k169 hu p8
   let p15:=nn (fun hu=>k590 p13 hu p14 p9)
   let p16:=nn (fun hu=>k711 hu a1)
   let p17:=nn (fun hu=>k694 p15 p4 p16 hu p3)
   k342 p15 p17
  have k714:c 22 ≠ 0 → c 27 ≠ 1 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k713 hu a2
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k129 hu a2
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k122 p5 hu
   let p7:=nn (fun hu=>k31 a0 hu p6)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k711 hu a2)
   let p10:=fun hu=>k400 p9 hu
   let p11:=nn (fun hu=>k114 hu p8 p10)
   let p12:=fun hu=>k456 hu p11
   let p13:=fun hu=>k471 hu
   let p14:=nn (fun hu=>k674 p2 hu a0 p4)
   let p15:=fun hu=>k269 p14 hu
   let p16:=nn (fun hu=>k112 hu p13 p15)
   let p17:=fun hu=>k205 hu p16
   let p18:=fun hu=>k267 p14 hu
   let p19:=fun hu=>k513 hu a1 p17 p18
   let p20:=fun hu=>k656 hu
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k229 p21 hu
   k102 p12 p22 p18
  have k715:c 30 = 0 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=fun hu=>k303 hu a0
   let p2:=nn (fun hu=>k686 hu a1)
   let p3:=fun hu=>k308 hu p2
   let p4:=nn (fun hu=>k35 p1 hu p3)
   let p5:=fun hu=>k301 p4 hu
   let p6:=nn (fun hu=>k714 hu p5 a1)
   let p7:=fun hu=>k294 p6 hu
   let p8:=nn (fun hu=>k711 hu a1)
   let p9:=fun hu=>k400 p8 hu
   let p10:=nn (fun hu=>k114 p7 hu p9)
   let p11:=fun hu=>k443 hu p10
   let p12:=fun hu=>k297 p6 hu
   let p13:=fun hu=>k434 a1 hu
   let p14:=nn (fun hu=>k116 p12 p13 hu)
   let p15:=fun hu=>k447 hu p14
   k93 p0 p11 p15
  have k716:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k466 hu
   let p1:=fun hu=>k461 hu
   let p2:=fun hu=>k469 hu
   let p3:=fun hu=>k467 hu
   let p4:=fun hu=>k713 hu a0
   let p5:=nn (fun hu=>k42 hu p3 p4)
   let p6:=fun hu=>k326 p5 hu
   let p7:=fun hu=>k699 hu a0
   let p8:=fun hu=>k715 hu a0
   let p9:=fun hu=>k348 hu a0
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k346 p10 hu
   let p12:=nn (fun hu=>k62 hu p7 p11)
   let p13:=fun hu=>k167 hu p12
   let p14:=fun hu=>k123 hu p5
   let p15:=fun hu=>k129 hu a0
   let p16:=nn (fun hu=>k2 p14 p15 hu)
   let p17:=fun hu=>k437 a0 hu
   let p18:=fun hu=>k706 hu p16 p17
   let p19:=fun hu=>k386 p12 hu
   let p20:=nn (fun hu=>k711 hu a0)
   let p21:=fun hu=>k397 p20 hu
   let p22:=nn (fun hu=>k99 p19 hu p21)
   let p23:=fun hu=>k342 hu p22
   let p24:=nn (fun hu=>k672 hu p13 p18 p23 p6)
   let p25:=fun hu=>k165 p24 hu
   let p26:=nn (fun hu=>k56 p6 p25 hu)
   let p27:=fun hu=>k372 p26 hu
   let p28:=nn (fun hu=>k78 hu p2 p27)
   let p29:=fun hu=>k212 hu p28
   let p30:=fun hu=>k159 p24 hu
   let p31:=nn (fun hu=>k16 p29 p30 hu)
   let p32:=fun hu=>k137 hu p31
   let p33:=nn (fun hu=>k4 hu p1 p32)
   let p34:=fun hu=>k138 p33 hu
   let p35:=fun hu=>k383 p12 hu
   let p36:=fun hu=>k218 p31 hu
   let p37:=nn (fun hu=>k89 p35 hu p36)
   let p38:=fun hu=>k322 hu p37
   let p39:=nn (fun hu=>k41 p34 p38 hu)
   let p40:=fun hu=>k271 hu p39
   let p41:=nn (fun hu=>k26 hu p0 p40)
   let p42:=fun hu=>k197 hu p41
   let p43:=fun hu=>k305 hu p10
   let p44:=nn (fun hu=>k507 p37 hu p43 p34)
   let p45:=fun hu=>k200 hu p44
   let p46:=nn (fun hu=>k14 p42 p45 hu)
   let p47:=fun hu=>k220 hu p44
   let p48:=fun hu=>k656 hu
   let p49:=nn (fun hu=>k19 hu p47 p48)
   let p50:=fun hu=>k228 p49 hu
   let p51:=fun hu=>k71 hu p20
   let p52:=fun hu=>k684 hu p12 p51 p9
   let p53:=fun hu=>k400 p20 hu
   let p54:=nn (fun hu=>k114 p52 hu p53)
   let p55:=fun hu=>k457 hu p54
   let p56:=nn (fun hu=>k102 p50 p55 hu)
   k204 p46 p56
  have k717:c 5 = 1 → c 33 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k159 a0 hu
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k469 hu
   let p4:=fun hu=>k165 a0 hu
   let p5:=nn (fun hu=>k56 a1 p4 hu)
   let p6:=fun hu=>k372 p5 hu
   k78 p2 p3 p6
  have k718:c 0 = 2 → c 5 ≠ 0 → c 29 ≠ 1 → c 12 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k124 a0 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k326 p2 hu
   let p4:=fun hu=>k717 hu p3 a3
   let p5:=nn (fun hu=>k7 a1 p4 hu)
   let p6:=fun hu=>k163 p5 hu
   let p7:=nn (fun hu=>k46 hu a2 p6)
   let p8:=fun hu=>k335 p7 hu
   let p9:=nn (fun hu=>k672 p4 a1 hu a2 p3)
   let p10:=nn (fun hu=>k706 p9 a0 hu)
   let p11:=fun hu=>k380 hu p10
   k58 p8 p11 a4
  have k719:c 33 ≠ 0 → c 5 ≠ 0 → c 64 ≠ 0 → c 29 ≠ 1 → c 12 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k717 hu a0 a4
   let p1:=nn (fun hu=>k7 a1 p0 hu)
   let p2:=fun hu=>k163 p1 hu
   let p3:=nn (fun hu=>k46 hu a3 p2)
   let p4:=fun hu=>k335 p3 hu
   let p5:=nn (fun hu=>k58 p4 hu a5)
   let p6:=nn (fun hu=>k672 p0 a1 hu a3 a0)
   let p7:=fun hu=>k394 p6 hu
   let p8:=nn (fun hu=>k117 a2 hu p7)
   k380 p5 p8
  have k720:c 37 = 2 → c 64 ≠ 0 → c 29 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k46 hu a2 p0)
   let p2:=fun hu=>k335 p1 hu
   let p3:=fun hu=>k394 a0 hu
   let p4:=nn (fun hu=>k117 a1 hu p3)
   let p5:=fun hu=>k380 hu p4
   k58 p2 p5 a3
  have k721:c 58 ≠ 2 → c 45 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → c 56 ≠ 1 → c 40 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k635 hu a4 a0
   let p1:=nn (fun hu=>k76 hu a5 p0)
   let p2:=fun hu=>k407 p1 hu
   let p3:=nn (fun hu=>k552 hu p2 a2 a3 a0 a6)
   let p4:=nn (fun hu=>k584 hu a1 a0 p2 a2 a3 p0 a4)
   k401 p3 p4
  have k722:c 20 = 1 → c 45 ≠ 0 → c 61 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k113 hu p0 a2)
   let p2:=fun hu=>k283 a0 hu
   let p3:=nn (fun hu=>k82 a1 p2 hu)
   let p4:=fun hu=>k314 hu p3
   k488 p1 p4
  have k723:c 45 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 1 → c 56 ≠ 1 → c 59 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k412 hu a4
   let p1:=nn (fun hu=>k721 hu a0 a1 a2 a3 p0 a5)
   let p2:=fun hu=>k362 hu p1
   let p3:=nn (fun hu=>k54 hu a2 p2)
   let p4:=fun hu=>k357 p3 hu
   let p5:=fun hu=>k487 hu a4
   let p6:=fun hu=>k722 hu a0 p5
   let p7:=fun hu=>k502 hu a4
   let p8:=fun hu=>k293 hu p1
   let p9:=nn (fun hu=>k30 hu p7 p8)
   let p10:=fun hu=>k150 hu p9
   let p11:=fun hu=>k463 hu
   let p12:=fun hu=>k182 hu p1
   let p13:=nn (fun hu=>k12 p11 hu p12)
   let p14:=fun hu=>k148 hu p13
   let p15:=nn (fun hu=>k6 p10 p14 hu)
   let p16:=fun hu=>k155 p15 hu
   let p17:=nn (fun hu=>k105 hu a3 p16)
   let p18:=fun hu=>k410 hu p17
   let p19:=nn (fun hu=>k76 p18 p0 hu)
   let p20:=fun hu=>k278 hu p19
   let p21:=nn (fun hu=>k29 hu p6 p20)
   let p22:=fun hu=>k279 p21 hu
   let p23:=fun hu=>k354 p3 hu
   let p24:=fun hu=>k409 p19 hu
   let p25:=nn (fun hu=>k80 p23 hu p24)
   let p26:=fun hu=>k419 hu p25
   let p27:=nn (fun hu=>k79 p22 p26 hu)
   let p28:=fun hu=>k423 p27 hu
   let p29:=nn (fun hu=>k88 p4 hu p28)
   let p30:=fun hu=>k403 hu p27
   let p31:=nn (fun hu=>k72 hu a5 p30)
   let p32:=fun hu=>k329 hu p31
   k476 p29 p32 p1
  have k724:c 36 = 0 → c 59 = 1 → c 64 ≠ 0 → c 51 ≠ 2 → c 29 ≠ 1 → c 12 ≠ 2 → c 49 ≠ 0 → c 39 ≠ 1 → c 34 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k719 hu p0 a2 a4 a5 a8)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k718 hu p0 a4 a5 a8
   let p4:=nn (fun hu=>k2 a9 hu p3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=nn (fun hu=>k96 hu p5 a3)
   let p7:=fun hu=>k250 hu p6
   let p8:=fun hu=>k368 p1 hu
   let p9:=fun hu=>k720 hu a2 a4 a8
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k248 hu p10
   let p12:=nn (fun hu=>k23 p7 p11 hu)
   let p13:=fun hu=>k208 hu p12
   let p14:=nn (fun hu=>k15 p2 hu p13)
   let p15:=fun hu=>k209 p14 hu
   let p16:=fun hu=>k353 hu p10
   let p17:=fun hu=>k134 p4 hu
   let p18:=nn (fun hu=>k723 hu p15 p16 p17 a1 a7)
   let p19:=fun hu=>k389 a0 hu
   let p20:=fun hu=>k288 hu p18
   let p21:=fun hu=>k502 hu a1
   let p22:=nn (fun hu=>k30 p20 p21 hu)
   let p23:=fun hu=>k293 p22 hu
   let p24:=nn (fun hu=>k108 p19 hu p23)
   let p25:=fun hu=>k214 hu p18
   let p26:=nn (fun hu=>k16 p25 hu a5)
   let p27:=fun hu=>k217 p26 hu
   let p28:=nn (fun hu=>k89 a6 p27 hu)
   let p29:=fun hu=>k244 hu p28
   let p30:=fun hu=>k412 hu a1
   let p31:=fun hu=>k427 p18 hu
   let p32:=nn (fun hu=>k105 p31 p17 hu)
   let p33:=fun hu=>k411 hu p32
   let p34:=nn (fun hu=>k76 hu p30 p33)
   let p35:=fun hu=>k407 p34 hu
   let p36:=nn (fun hu=>k551 p24 p29 hu p35 p15 p16)
   let p37:=fun hu=>k404 p36 hu
   let p38:=fun hu=>k453 hu a1
   let p39:=fun hu=>k74 p36 hu
   let p40:=nn (fun hu=>k583 p18 hu p37 p21 p38 p39)
   let p41:=fun hu=>k401 p36 hu
   let p42:=fun hu=>k554 hu p41 p15 p16 p23
   let p43:=nn (fun hu=>k80 p35 hu p42)
   k419 p40 p43
  have k725:c 63 ≠ 1 → c 53 = 1 → c 12 ≠ 2 → c 49 ≠ 0 → c 39 ≠ 1 → c 34 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k465 hu
   let p1:=fun hu=>k297 a6 hu
   let p2:=nn (fun hu=>k116 p1 a0 hu)
   let p3:=fun hu=>k460 hu p2
   let p4:=nn (fun hu=>k111 p0 hu p3)
   let p5:=fun hu=>k716 hu
   let p6:=fun hu=>k120 hu a6
   let p7:=fun hu=>k33 a6 hu
   let p8:=fun hu=>k529 hu p6 a0 p7
   let p9:=nn (fun hu=>k85 hu p5 p8)
   let p10:=fun hu=>k436 p9 hu
   let p11:=fun hu=>k450 hu p2
   let p12:=fun hu=>k342 hu a1
   let p13:=fun hu=>k724 hu p4 p10 p11 p12 a2 a3 a4 a5 p6
   let p14:=fun hu=>k387 hu a1
   let p15:=nn (fun hu=>k62 p13 p14 hu)
   let p16:=fun hu=>k385 p15 hu
   let p17:=nn (fun hu=>k89 a3 hu p16)
   let p18:=fun hu=>k217 hu p17
   let p19:=nn (fun hu=>k16 hu p18 a2)
   let p20:=fun hu=>k158 hu p19
   let p21:=nn (fun hu=>k719 hu p20 p10 p12 a2 a5)
   let p22:=fun hu=>k210 hu p21
   let p23:=fun hu=>k391 p15 hu
   let p24:=fun hu=>k214 p19 hu
   let p25:=fun hu=>k368 p21 hu
   let p26:=fun hu=>k720 hu p10 p12 a5
   let p27:=nn (fun hu=>k66 p25 hu p26)
   let p28:=fun hu=>k353 hu p27
   let p29:=fun hu=>k718 hu p20 p12 a2 a5
   let p30:=nn (fun hu=>k2 p6 hu p29)
   let p31:=fun hu=>k134 p30 hu
   let p32:=fun hu=>k412 hu p4
   let p33:=nn (fun hu=>k721 p23 p24 hu p28 p31 p32 a4)
   let p34:=fun hu=>k209 hu p33
   let p35:=fun hu=>k132 p30 hu
   let p36:=nn (fun hu=>k96 hu p35 p11)
   let p37:=fun hu=>k250 hu p36
   let p38:=fun hu=>k248 hu p27
   let p39:=nn (fun hu=>k23 p37 p38 hu)
   let p40:=fun hu=>k208 hu p39
   k15 p22 p34 p40
  have k726:c 64 = 0 → c 34 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu a0
   let p1:=nn (fun hu=>k58 p0 hu a1)
   let p2:=fun hu=>k377 p1 hu
   let p3:=fun hu=>k436 hu a0
   let p4:=fun hu=>k716 hu
   let p5:=nn (fun hu=>k85 p3 p4 hu)
   let p6:=fun hu=>k416 hu p5
   k77 a2 p2 p6
  have k727:c 44 = 0 → c 58 ≠ 2 → c 19 ≠ 1 → c 31 ≠ 1 → c 56 ≠ 1 → c 45 ≠ 0 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k424 a0 hu
   let p1:=fun hu=>k454 hu a6
   let p2:=nn (fun hu=>k97 p0 hu p1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k354 hu a0
   let p5:=nn (fun hu=>k54 p4 a3 hu)
   let p6:=fun hu=>k193 hu p5
   let p7:=nn (fun hu=>k13 hu p3 p6)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k367 hu a6
   let p10:=nn (fun hu=>k647 p2 hu a2 p9 a4 a1 a5 a3)
   let p11:=fun hu=>k316 hu p10
   let p12:=fun hu=>k464 hu
   let p13:=fun hu=>k235 hu p2
   let p14:=nn (fun hu=>k20 p12 p13 hu)
   let p15:=fun hu=>k232 p14 hu
   k39 p8 p11 p15
  have k728:c 58 ≠ 2 → c 19 ≠ 1 → c 31 ≠ 1 → c 56 ≠ 1 → c 45 ≠ 0 → c 59 = 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k727 hu a0 a1 a2 a3 a4 a5
   let p1:=nn (fun hu=>k552 hu p0 a1 a2 a0 a6)
   let p2:=fun hu=>k413 hu a5
   let p3:=nn (fun hu=>k584 hu a4 a0 p0 a1 a2 p2 a3)
   k401 p1 p3
  have k729:c 37 = 1 → c 56 ≠ 1 → c 33 ≠ 2 → c 45 ≠ 0 → c 63 = 1 → c 64 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k369 hu a0
   let p2:=nn (fun hu=>k56 hu p1 a2)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k449 hu a4
   let p5:=fun hu=>k393 a0 hu
   let p6:=nn (fun hu=>k117 a5 p5 hu)
   let p7:=fun hu=>k452 hu p6
   let p8:=nn (fun hu=>k96 hu p4 p7)
   let p9:=fun hu=>k250 hu p8
   let p10:=fun hu=>k248 hu a0
   let p11:=nn (fun hu=>k23 p9 p10 hu)
   let p12:=fun hu=>k208 hu p11
   let p13:=nn (fun hu=>k15 p3 hu p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k353 hu a0
   let p16:=fun hu=>k465 hu
   let p17:=fun hu=>k459 hu a4
   let p18:=nn (fun hu=>k111 p16 p17 hu)
   let p19:=nn (fun hu=>k728 hu p14 p15 a1 a3 p18 a6)
   let p20:=fun hu=>k182 hu p19
   let p21:=nn (fun hu=>k12 p0 hu p20)
   let p22:=fun hu=>k148 hu p21
   let p23:=fun hu=>k367 hu p18
   let p24:=fun hu=>k652 p23 hu p14 a1
   let p25:=nn (fun hu=>k6 hu p22 p24)
   let p26:=fun hu=>k150 p25 hu
   let p27:=fun hu=>k293 hu p19
   let p28:=nn (fun hu=>k30 p26 hu p27)
   let p29:=fun hu=>k289 p28 hu
   let p30:=fun hu=>k153 p25 hu
   let p31:=nn (fun hu=>k105 p30 a1 hu)
   let p32:=fun hu=>k429 hu p31
   k82 a3 p29 p32
  have k730:c 12 = 0 → c 63 = 1 → c 29 ≠ 1 → c 64 ≠ 0 → c 12 ≠ 2 → c 39 ≠ 1 → c 34 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k719 hu p0 a3 a2 a4 a6)
   let p2:=fun hu=>k368 p1 hu
   let p3:=fun hu=>k718 hu p0 a2 a4 a6
   let p4:=nn (fun hu=>k2 a7 hu p3)
   let p5:=fun hu=>k134 p4 hu
   let p6:=fun hu=>k57 p1 hu
   let p7:=fun hu=>k214 a0 hu
   let p8:=fun hu=>k729 hu p5 p6 p7 a1 a3 a5
   let p9:=fun hu=>k720 hu a3 a2 a6
   k66 p2 p8 p9
  have k731:c 58 = 2 → c 21 ≠ 0 → c 20 ≠ 0 → c 45 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k30 a1 hu p0)
   let p2:=fun hu=>k362 hu a0
   let p3:=nn (fun hu=>k54 hu a4 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=nn (fun hu=>k560 p1 hu p4 a3)
   let p6:=fun hu=>k40 p5 hu
   let p7:=fun hu=>k488 hu p6
   let p8:=fun hu=>k316 p5 hu
   let p9:=nn (fun hu=>k113 p7 p8 hu)
   let p10:=fun hu=>k287 hu p9
   let p11:=nn (fun hu=>k29 a2 hu p10)
   let p12:=fun hu=>k354 p3 hu
   let p13:=nn (fun hu=>k477 p12 a0 p9 hu)
   k277 p11 p13
  have k732:c 44 ≠ 0 → c 21 ≠ 1 → c 19 ≠ 1 → c 45 = 0 → c 31 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k288 hu a3
   let p1:=fun hu=>k282 hu a3
   let p2:=fun hu=>k83 a3 hu
   let p3:=fun hu=>k731 hu p0 p1 p2 a4
   let p4:=nn (fun hu=>k552 hu a0 a2 a4 p3 a5)
   let p5:=fun hu=>k401 p4 hu
   let p6:=fun hu=>k554 hu p5 a2 a4 p3
   let p7:=nn (fun hu=>k80 a0 hu p6)
   let p8:=fun hu=>k419 hu p7
   let p9:=fun hu=>k404 p4 hu
   let p10:=fun hu=>k425 p7 hu
   let p11:=fun hu=>k74 p4 hu
   k583 a3 p8 p9 a1 p10 p11
  have k733:c 53 = 1 → c 64 ≠ 0 → c 12 ≠ 2 → c 49 ≠ 0 → c 39 ≠ 1 → c 34 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k725 hu a0 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k342 hu a0
   let p2:=fun hu=>k120 hu a6
   let p3:=fun hu=>k730 hu p0 p1 a1 a2 a4 a5 p2
   let p4:=nn (fun hu=>k16 p3 hu a2)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k387 hu a0
   let p7:=fun hu=>k217 p4 hu
   let p8:=nn (fun hu=>k89 a3 p7 hu)
   let p9:=fun hu=>k385 hu p8
   let p10:=nn (fun hu=>k62 hu p6 p9)
   let p11:=fun hu=>k167 hu p10
   let p12:=fun hu=>k720 hu a1 p1 a5
   let p13:=nn (fun hu=>k672 p5 p11 p12 p1 hu)
   let p14:=fun hu=>k368 p13 hu
   let p15:=nn (fun hu=>k66 p14 hu p12)
   let p16:=fun hu=>k718 hu p11 p1 a2 a5
   let p17:=nn (fun hu=>k2 p2 hu p16)
   let p18:=fun hu=>k134 p17 hu
   let p19:=fun hu=>k57 p13 hu
   let p20:=nn (fun hu=>k729 p15 p18 p19 hu p0 a1 a4)
   let p21:=fun hu=>k312 hu p20
   let p22:=fun hu=>k464 hu
   let p23:=fun hu=>k389 p10 hu
   let p24:=fun hu=>k288 hu p20
   let p25:=fun hu=>k282 hu p20
   let p26:=fun hu=>k83 p20 hu
   let p27:=fun hu=>k353 hu p15
   let p28:=fun hu=>k731 hu p24 p25 p26 p27
   let p29:=nn (fun hu=>k108 p23 hu p28)
   let p30:=fun hu=>k292 hu p29
   let p31:=fun hu=>k210 hu p13
   let p32:=fun hu=>k449 hu p0
   let p33:=fun hu=>k393 p15 hu
   let p34:=nn (fun hu=>k117 a1 p33 hu)
   let p35:=fun hu=>k452 hu p34
   let p36:=nn (fun hu=>k96 hu p32 p35)
   let p37:=fun hu=>k250 hu p36
   let p38:=fun hu=>k248 hu p15
   let p39:=nn (fun hu=>k23 p37 p38 hu)
   let p40:=fun hu=>k208 hu p39
   let p41:=nn (fun hu=>k15 p31 hu p40)
   let p42:=fun hu=>k209 p41 hu
   let p43:=nn (fun hu=>k732 hu p30 p42 p20 p27 a4)
   let p44:=fun hu=>k424 p43 hu
   let p45:=fun hu=>k465 hu
   let p46:=fun hu=>k459 hu p0
   let p47:=nn (fun hu=>k111 p45 p46 hu)
   let p48:=fun hu=>k454 hu p47
   let p49:=nn (fun hu=>k97 p44 hu p48)
   let p50:=fun hu=>k235 hu p49
   let p51:=nn (fun hu=>k20 p22 p50 hu)
   let p52:=fun hu=>k232 p51 hu
   let p53:=nn (fun hu=>k39 p21 hu p52)
   let p54:=fun hu=>k488 hu p52
   let p55:=fun hu=>k407 hu p43
   let p56:=fun hu=>k413 hu p47
   let p57:=nn (fun hu=>k76 p55 hu p56)
   let p58:=fun hu=>k277 hu p57
   let p59:=nn (fun hu=>k29 p25 p58 hu)
   let p60:=fun hu=>k287 p59 hu
   let p61:=nn (fun hu=>k113 p54 hu p60)
   k316 p53 p61
  have k734:c 49 = 2 → c 30 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k35 hu a3 p0)
   let p2:=fun hu=>k303 p1 hu
   let p3:=fun hu=>k385 hu a0
   let p4:=nn (fun hu=>k62 a2 hu p3)
   let p5:=fun hu=>k345 hu p4
   k50 p2 p5 a1
  have k735:c 27 = 1 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k200 hu a0
   let p2:=fun hu=>k220 hu a0
   let p3:=fun hu=>k656 hu
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k228 p4 hu
   let p6:=fun hu=>k457 hu a1
   let p7:=nn (fun hu=>k102 p5 p6 hu)
   let p8:=fun hu=>k204 hu p7
   let p9:=nn (fun hu=>k14 hu p1 p8)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k466 hu
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k271 p12 hu
   let p14:=nn (fun hu=>k41 hu p0 p13)
   let p15:=fun hu=>k321 p14 hu
   let p16:=fun hu=>k222 p4 hu
   let p17:=fun hu=>k399 hu a1
   let p18:=nn (fun hu=>k69 p16 p17 hu)
   let p19:=fun hu=>k375 hu p18
   let p20:=fun hu=>k225 p4 hu
   let p21:=fun hu=>k726 hu p19 p20
   let p22:=fun hu=>k138 hu p14
   let p23:=fun hu=>k461 hu
   let p24:=nn (fun hu=>k4 p22 p23 hu)
   let p25:=fun hu=>k137 p24 hu
   let p26:=fun hu=>k253 hu a2
   let p27:=fun hu=>k267 hu p7
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k260 p28 hu
   let p30:=fun hu=>k733 hu p21 p25 p15 p29 p19 a2
   let p31:=fun hu=>k397 p18 hu
   let p32:=nn (fun hu=>k99 hu p30 p31)
   let p33:=fun hu=>k439 hu p32
   let p34:=fun hu=>k443 hu a1
   let p35:=nn (fun hu=>k93 p33 p34 hu)
   let p36:=fun hu=>k352 hu p35
   let p37:=fun hu=>k386 hu p32
   let p38:=fun hu=>k301 hu a0
   let p39:=fun hu=>k734 hu p36 p37 p38
   let p40:=nn (fun hu=>k89 p15 hu p39)
   let p41:=fun hu=>k217 hu p40
   let p42:=nn (fun hu=>k16 hu p41 p25)
   let p43:=fun hu=>k158 hu p42
   let p44:=fun hu=>k384 hu p40
   let p45:=nn (fun hu=>k62 p37 p44 hu)
   let p46:=fun hu=>k169 hu p45
   let p47:=nn (fun hu=>k7 p43 hu p46)
   let p48:=fun hu=>k297 a2 hu
   let p49:=fun hu=>k447 p35 hu
   let p50:=nn (fun hu=>k116 p48 hu p49)
   let p51:=fun hu=>k120 hu a2
   let p52:=nn (fun hu=>k730 p42 p50 hu p21 p25 p29 p19 p51)
   k162 p47 p52
  have k736:c 12 = 0 → c 64 ≠ 0 → c 39 ≠ 1 → c 63 = 1 → c 34 ≠ 2 → c 5 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a5)
   let p2:=fun hu=>k18 a0 hu
   let p3:=nn (fun hu=>k730 a0 a3 hu a1 p2 a2 a4 a6)
   k162 p1 p3
  have k737:c 64 ≠ 0 → c 39 ≠ 1 → c 63 = 1 → c 34 ≠ 2 → c 49 = 1 → c 5 ≠ 2 → c 27 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k461 hu
   let p1:=fun hu=>k736 hu a0 a1 a2 a3 a5 a7
   let p2:=fun hu=>k217 hu a4
   let p3:=nn (fun hu=>k16 p1 p2 hu)
   let p4:=fun hu=>k137 hu p3
   let p5:=nn (fun hu=>k4 hu p0 p4)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k507 a4 a6 hu p6)
   let p8:=fun hu=>k302 p7 hu
   let p9:=nn (fun hu=>k43 hu a6 p8)
   let p10:=fun hu=>k219 hu p9
   let p11:=fun hu=>k434 hu a2
   let p12:=fun hu=>k655 p11 hu
   let p13:=nn (fun hu=>k19 p10 hu p12)
   let p14:=fun hu=>k226 p13 hu
   let p15:=fun hu=>k308 p7 hu
   let p16:=nn (fun hu=>k77 hu p14 p15)
   let p17:=fun hu=>k376 hu p16
   let p18:=nn (fun hu=>k58 p17 hu a3)
   let p19:=fun hu=>k380 p18 hu
   let p20:=fun hu=>k414 p16 hu
   let p21:=nn (fun hu=>k85 p20 p11 hu)
   let p22:=fun hu=>k438 p21 hu
   k117 a0 p19 p22
  have k738:c 64 = 0 → c 38 = 2 → c 53 ≠ 1 → c 49 = 1 → c 58 ≠ 2 → c 27 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k436 hu a0
   let p1:=fun hu=>k716 hu
   let p2:=nn (fun hu=>k85 p0 p1 hu)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k2 a6 hu p3)
   let p5:=fun hu=>k119 a0 hu
   let p6:=fun hu=>k392 hu a0
   let p7:=fun hu=>k379 hu a0
   let p8:=nn (fun hu=>k679 a1 a2 hu p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=nn (fun hu=>k66 p6 hu p9)
   let p11:=nn (fun hu=>k637 p4 hu a4 p5 p10)
   let p12:=fun hu=>k469 hu
   let p13:=fun hu=>k375 hu a1
   let p14:=nn (fun hu=>k726 a0 p13 hu)
   let p15:=fun hu=>k306 hu p14
   let p16:=nn (fun hu=>k678 a3 hu a5 p15)
   let p17:=fun hu=>k213 p16 hu
   let p18:=nn (fun hu=>k78 hu p12 p17)
   k371 p11 p18
  have k739:c 53 = 0 → c 49 = 1 → c 58 ≠ 2 → c 5 ≠ 2 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu a0
   let p1:=fun hu=>k399 hu a4
   let p2:=nn (fun hu=>k69 p0 p1 hu)
   let p3:=fun hu=>k100 a0 hu
   let p4:=fun hu=>k735 hu a4 a5
   let p5:=fun hu=>k120 hu a5
   let p6:=fun hu=>k738 hu p2 p3 a1 a2 p4 p5
   let p7:=fun hu=>k457 hu a4
   let p8:=fun hu=>k253 hu a5
   let p9:=fun hu=>k297 a5 hu
   let p10:=fun hu=>k439 hu a0
   let p11:=fun hu=>k443 hu a4
   let p12:=nn (fun hu=>k93 p10 p11 hu)
   let p13:=fun hu=>k447 p12 hu
   let p14:=nn (fun hu=>k116 p9 hu p13)
   let p15:=fun hu=>k375 hu p2
   let p16:=nn (fun hu=>k737 p6 hu p14 p15 a1 a3 p4 p5)
   let p17:=fun hu=>k260 hu p16
   let p18:=nn (fun hu=>k24 p8 p17 hu)
   let p19:=fun hu=>k267 p18 hu
   let p20:=nn (fun hu=>k102 hu p7 p19)
   let p21:=fun hu=>k228 hu p20
   let p22:=fun hu=>k656 hu
   let p23:=nn (fun hu=>k19 p21 hu p22)
   let p24:=fun hu=>k226 p23 hu
   let p25:=fun hu=>k471 hu
   let p26:=fun hu=>k269 p18 hu
   let p27:=nn (fun hu=>k112 hu p25 p26)
   let p28:=fun hu=>k324 hu p27
   let p29:=nn (fun hu=>k507 a1 p4 hu p28)
   let p30:=fun hu=>k308 p29 hu
   let p31:=nn (fun hu=>k77 hu p24 p30)
   let p32:=fun hu=>k376 hu p31
   let p33:=nn (fun hu=>k58 p32 hu p15)
   let p34:=fun hu=>k380 p33 hu
   let p35:=fun hu=>k414 p31 hu
   let p36:=fun hu=>k716 hu
   let p37:=nn (fun hu=>k85 p35 p36 hu)
   let p38:=fun hu=>k438 p37 hu
   k117 p6 p34 p38
  have k740:c 17 = 2 → c 29 ≠ 1 → c 53 ≠ 0 → c 49 = 1 → c 58 ≠ 2 → c 5 ≠ 2 → c 27 ≠ 1 → c 55 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k102 hu a7 p0)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k656 hu
   let p4:=nn (fun hu=>k19 p2 hu p3)
   let p5:=fun hu=>k226 p4 hu
   let p6:=fun hu=>k471 hu
   let p7:=fun hu=>k269 a0 hu
   let p8:=nn (fun hu=>k112 hu p6 p7)
   let p9:=fun hu=>k324 hu p8
   let p10:=nn (fun hu=>k507 a3 a6 hu p9)
   let p11:=fun hu=>k308 p10 hu
   let p12:=nn (fun hu=>k77 hu p5 p11)
   let p13:=fun hu=>k376 hu p12
   let p14:=fun hu=>k414 p12 hu
   let p15:=fun hu=>k716 hu
   let p16:=nn (fun hu=>k85 p14 p15 hu)
   let p17:=fun hu=>k130 hu p16
   let p18:=nn (fun hu=>k2 a8 hu p17)
   let p19:=fun hu=>k467 hu
   let p20:=fun hu=>k258 a0 hu
   let p21:=nn (fun hu=>k42 hu p19 p20)
   let p22:=fun hu=>k326 p21 hu
   let p23:=fun hu=>k438 p16 hu
   let p24:=fun hu=>k637 p18 p22 a4 p23 hu
   let p25:=fun hu=>k590 hu a1 a5 p22
   let p26:=nn (fun hu=>k66 hu p24 p25)
   let p27:=fun hu=>k392 p26 hu
   let p28:=nn (fun hu=>k117 p27 hu p23)
   let p29:=fun hu=>k380 hu p28
   let p30:=fun hu=>k338 hu p26
   let p31:=nn (fun hu=>k46 p30 a1 hu)
   let p32:=fun hu=>k337 p31 hu
   k58 p13 p29 p32
  have k741:c 34 ≠ 2 → c 64 ≠ 0 → c 39 ≠ 1 → c 53 = 1 → c 49 = 1 → c 5 ≠ 2 → c 49 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k461 hu
   let p1:=nn (fun hu=>k733 a3 a1 hu a6 a2 a0 a8)
   let p2:=fun hu=>k137 hu p1
   let p3:=nn (fun hu=>k4 hu p0 p2)
   let p4:=fun hu=>k138 p3 hu
   let p5:=nn (fun hu=>k507 a4 a7 hu p4)
   let p6:=fun hu=>k302 p5 hu
   let p7:=nn (fun hu=>k43 hu a7 p6)
   let p8:=fun hu=>k219 hu p7
   let p9:=fun hu=>k716 hu
   let p10:=fun hu=>k297 a8 hu
   let p11:=fun hu=>k120 hu a8
   let p12:=fun hu=>k737 a1 a2 hu a0 a4 a5 a7 p11
   let p13:=nn (fun hu=>k116 p10 p12 hu)
   let p14:=fun hu=>k435 hu p13
   let p15:=nn (fun hu=>k85 hu p9 p14)
   let p16:=fun hu=>k414 hu p15
   let p17:=fun hu=>k308 p5 hu
   let p18:=nn (fun hu=>k77 p16 hu p17)
   let p19:=fun hu=>k226 hu p18
   let p20:=fun hu=>k656 hu
   k19 p8 p19 p20
  have k742:c 64 ≠ 0 → c 36 = 2 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k385 a1 hu
   let p1:=nn (fun hu=>k89 a2 hu p0)
   let p2:=fun hu=>k735 hu a3 a4
   let p3:=fun hu=>k399 hu a3
   let p4:=fun hu=>k253 hu a4
   let p5:=fun hu=>k391 a1 hu
   let p6:=fun hu=>k169 hu a1
   let p7:=fun hu=>k739 hu p1 p5 p6 a3 a4
   let p8:=fun hu=>k388 a1 hu
   let p9:=nn (fun hu=>k99 p7 hu p8)
   let p10:=fun hu=>k342 hu p9
   let p11:=fun hu=>k457 hu a3
   let p12:=fun hu=>k120 hu a4
   let p13:=fun hu=>k740 hu p10 p7 p1 p5 p6 p2 p11 p12
   let p14:=nn (fun hu=>k24 p4 hu p13)
   let p15:=fun hu=>k260 p14 hu
   let p16:=nn (fun hu=>k741 hu a0 p15 p9 p1 p6 a2 p2 a4)
   let p17:=fun hu=>k375 p16 hu
   let p18:=nn (fun hu=>k69 hu p3 p17)
   let p19:=fun hu=>k222 hu p18
   let p20:=fun hu=>k656 hu
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k226 p21 hu
   let p23:=fun hu=>k378 p16 hu
   let p24:=nn (fun hu=>k77 hu p22 p23)
   let p25:=fun hu=>k306 hu p24
   let p26:=nn (fun hu=>k678 p1 hu p2 p25)
   let p27:=fun hu=>k381 p16 hu
   let p28:=fun hu=>k591 hu p10 p27 p7 p17
   let p29:=nn (fun hu=>k117 a0 hu p27)
   let p30:=fun hu=>k393 hu p29
   let p31:=nn (fun hu=>k66 p28 p30 hu)
   let p32:=nn (fun hu=>k590 p31 p10 p6 hu)
   let p33:=fun hu=>k371 p32 hu
   let p34:=fun hu=>k469 hu
   let p35:=nn (fun hu=>k78 p33 p34 hu)
   k213 p26 p35
  have k743:c 33 ≠ 0 → c 0 = 1 → c 37 ≠ 0 → c 64 ≠ 2 → c 29 ≠ 1 → c 58 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k637 a1 a0 a5 a3 hu
   let p1:=fun hu=>k590 hu a4 a6 a0
   k66 a2 p0 p1
  have k744:c 36 = 2 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=nn (fun hu=>k89 a1 hu p0)
   let p2:=fun hu=>k120 hu a3
   let p3:=nn (fun hu=>k742 hu a0 a1 a2 a3)
   let p4:=fun hu=>k436 hu p3
   let p5:=fun hu=>k716 hu
   let p6:=nn (fun hu=>k85 p4 p5 hu)
   let p7:=fun hu=>k130 hu p6
   let p8:=nn (fun hu=>k2 p2 hu p7)
   let p9:=fun hu=>k392 hu p3
   let p10:=fun hu=>k119 p3 hu
   let p11:=fun hu=>k391 a0 hu
   let p12:=fun hu=>k169 hu a0
   let p13:=fun hu=>k739 hu p1 p11 p12 a2 a3
   let p14:=fun hu=>k388 a0 hu
   let p15:=nn (fun hu=>k99 p13 hu p14)
   let p16:=fun hu=>k342 hu p15
   let p17:=nn (fun hu=>k743 hu p8 p9 p10 p16 p11 p12)
   let p18:=fun hu=>k371 p17 hu
   let p19:=fun hu=>k469 hu
   let p20:=nn (fun hu=>k78 p18 p19 hu)
   let p21:=fun hu=>k213 hu p20
   let p22:=fun hu=>k735 hu a2 a3
   let p23:=nn (fun hu=>k678 p1 p21 p22 hu)
   let p24:=fun hu=>k306 p23 hu
   let p25:=fun hu=>k416 hu p6
   let p26:=nn (fun hu=>k77 p24 hu p25)
   let p27:=fun hu=>k226 hu p26
   let p28:=fun hu=>k656 hu
   let p29:=nn (fun hu=>k19 hu p27 p28)
   let p30:=fun hu=>k399 hu a2
   let p31:=nn (fun hu=>k726 p3 hu p24)
   let p32:=fun hu=>k375 p31 hu
   let p33:=nn (fun hu=>k69 hu p30 p32)
   k222 p29 p33
  have k745:c 64 = 0 → c 36 = 1 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k463 hu
   let p1:=fun hu=>k387 a1 hu
   let p2:=fun hu=>k345 hu a1
   let p3:=fun hu=>k436 hu a0
   let p4:=fun hu=>k699 a1 hu
   let p5:=nn (fun hu=>k85 p3 p4 hu)
   let p6:=fun hu=>k349 hu p5
   let p7:=nn (fun hu=>k50 hu p2 p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=fun hu=>k443 hu a2
   let p10:=nn (fun hu=>k93 p8 p9 hu)
   let p11:=fun hu=>k441 p10 hu
   let p12:=nn (fun hu=>k99 hu p1 p11)
   let p13:=fun hu=>k395 hu p12
   let p14:=fun hu=>k399 hu a2
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k118 a0 hu
   let p17:=fun hu=>k696 hu p15 a1 p16
   let p18:=fun hu=>k120 hu a3
   let p19:=fun hu=>k130 hu p5
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k392 hu a0
   let p22:=fun hu=>k119 a0 hu
   let p23:=fun hu=>k694 hu p21 p15 p1 p16
   let p24:=fun hu=>k379 hu a0
   let p25:=nn (fun hu=>k679 p15 p1 hu p24)
   let p26:=fun hu=>k163 hu p25
   let p27:=nn (fun hu=>k743 p17 p20 p21 p22 p23 hu p26)
   let p28:=fun hu=>k182 hu p27
   let p29:=nn (fun hu=>k12 p0 hu p28)
   let p30:=fun hu=>k148 hu p29
   let p31:=fun hu=>k465 hu
   let p32:=fun hu=>k33 a3 hu
   let p33:=nn (fun hu=>k529 p5 p18 hu p32)
   let p34:=fun hu=>k459 hu p33
   let p35:=nn (fun hu=>k111 p31 p34 hu)
   let p36:=fun hu=>k367 hu p35
   let p37:=fun hu=>k179 p29 hu
   let p38:=fun hu=>k134 p20 hu
   let p39:=fun hu=>k652 p36 hu p37 p38
   let p40:=nn (fun hu=>k6 hu p30 p39)
   let p41:=fun hu=>k150 p40 hu
   let p42:=fun hu=>k293 hu p27
   let p43:=nn (fun hu=>k30 p41 hu p42)
   let p44:=fun hu=>k464 hu
   let p45:=fun hu=>k340 p25 hu
   let p46:=nn (fun hu=>k66 p21 hu p45)
   let p47:=fun hu=>k248 hu p46
   let p48:=fun hu=>k451 hu a0
   let p49:=fun hu=>k132 p20 hu
   let p50:=nn (fun hu=>k96 p48 p49 hu)
   let p51:=fun hu=>k252 hu p50
   let p52:=nn (fun hu=>k23 hu p47 p51)
   let p53:=fun hu=>k245 p52 hu
   let p54:=fun hu=>k468 hu
   let p55:=nn (fun hu=>k61 p53 p54 hu)
   let p56:=fun hu=>k233 hu p55
   let p57:=nn (fun hu=>k20 p44 hu p56)
   let p58:=fun hu=>k231 p57 hu
   let p59:=fun hu=>k353 hu p46
   let p60:=fun hu=>k362 hu p27
   let p61:=nn (fun hu=>k54 hu p59 p60)
   let p62:=fun hu=>k191 hu p61
   let p63:=fun hu=>k153 p40 hu
   let p64:=nn (fun hu=>k105 p63 p38 hu)
   let p65:=fun hu=>k429 hu p64
   k560 p43 p58 p62 p65
  have k746:c 53 = 0 → c 29 ≠ 2 → c 49 = 2 → c 53 ≠ 1 → c 30 ≠ 1 → c 36 ≠ 0 → c 62 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k395 hu a0
   let p1:=fun hu=>k399 hu a6
   let p2:=nn (fun hu=>k69 p0 p1 hu)
   let p3:=nn (fun hu=>k679 p2 a3 a1 hu)
   let p4:=fun hu=>k376 p3 hu
   let p5:=fun hu=>k439 hu a0
   let p6:=fun hu=>k443 hu a6
   let p7:=nn (fun hu=>k93 p5 p6 hu)
   let p8:=fun hu=>k352 hu p7
   let p9:=nn (fun hu=>k734 a2 p8 a5 hu)
   let p10:=fun hu=>k307 p9 hu
   let p11:=nn (fun hu=>k77 p4 p10 hu)
   let p12:=nn (fun hu=>k50 hu a4 p8)
   let p13:=fun hu=>k347 p12 hu
   let p14:=fun hu=>k716 hu
   let p15:=nn (fun hu=>k85 p13 p14 hu)
   k416 p11 p15
  have k747:c 1 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k4 a0 hu a1)
   k461 p0
  have k748:c 2 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k5 hu a0 a1)
   k462 p0
  have k749:c 7 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k12 hu a0 a1)
   k463 p0
  have k750:c 13 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k19 a1 a0 hu)
   k656 p0
  have k751:c 14 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k20 hu a0 a1)
   k464 p0
  have k752:c 18 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k26 a0 hu a1)
   k466 p0
  have k753:c 26 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k42 a1 hu a0)
   k467 p0
  have k754:c 42 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k78 a0 hu a1)
   k469 p0
  have k755:c 47 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k85 a0 hu a1)
   k716 p0
  have k756:c 59 ≠ 1 → c 59 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k111 hu a0 a1)
   k465 p0
  have k757:c 60 ≠ 0 → c 60 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k112 a0 hu a1)
   k471 p0
  have k758:c 10 ≠ 0 → c 55 ≠ 2 → c 62 = 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k515 a2 a3 hu a0 a1)
   k716 p0
  have k759:c 53 = 2 → c 34 ≠ 1 → c 29 ≠ 0 → c 30 ≠ 1 → c 62 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k101 hu a0
   let p1:=fun hu=>k397 hu a0
   let p2:=nn (fun hu=>k563 hu a1 a2 p0 p1)
   let p3:=fun hu=>k443 hu a4
   let p4:=fun hu=>k441 hu a0
   let p5:=nn (fun hu=>k93 hu p3 p4)
   let p6:=fun hu=>k350 hu p5
   let p7:=nn (fun hu=>k50 p6 a3 hu)
   let p8:=fun hu=>k349 p7 hu
   let p9:=fun hu=>k575 hu p2 p8 a5
   let p10:=fun hu=>k399 hu a4
   let p11:=nn (fun hu=>k69 hu p10 p1)
   let p12:=fun hu=>k222 hu p11
   let p13:=nn (fun hu=>k750 hu p12)
   let p14:=fun hu=>k226 p13 hu
   let p15:=fun hu=>k373 hu p11
   let p16:=nn (fun hu=>k58 p15 a1 hu)
   let p17:=fun hu=>k378 p16 hu
   k77 p9 p14 p17
  have k760:c 34 ≠ 1 → c 29 ≠ 0 → c 49 = 2 → c 53 ≠ 1 → c 30 ≠ 1 → c 36 ≠ 0 → c 62 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k759 hu a0 a1 a4 a6 a7
   let p1:=nn (fun hu=>k99 hu a3 p0)
   let p2:=nn (fun hu=>k746 p1 hu a2 a3 a4 a5 a6)
   let p3:=fun hu=>k337 p2 hu
   let p4:=nn (fun hu=>k58 hu a0 p3)
   let p5:=fun hu=>k376 p4 hu
   let p6:=fun hu=>k439 hu p1
   let p7:=fun hu=>k443 hu a6
   let p8:=nn (fun hu=>k93 p6 p7 hu)
   let p9:=fun hu=>k352 hu p8
   let p10:=nn (fun hu=>k734 a2 p9 a5 hu)
   let p11:=fun hu=>k307 p10 hu
   let p12:=nn (fun hu=>k77 p5 p11 hu)
   let p13:=nn (fun hu=>k50 hu a4 p9)
   let p14:=fun hu=>k347 p13 hu
   let p15:=nn (fun hu=>k755 p14 hu)
   k416 p12 p15
  have k761:c 29 ≠ 0 → c 64 ≠ 0 → c 49 = 2 → c 53 ≠ 1 → c 30 ≠ 1 → c 36 ≠ 0 → c 62 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k760 hu a0 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k380 p0 hu
   let p2:=nn (fun hu=>k117 a1 p1 hu)
   let p3:=fun hu=>k438 hu p2
   let p4:=nn (fun hu=>k755 hu p3)
   let p5:=fun hu=>k347 hu p4
   let p6:=nn (fun hu=>k50 p5 a4 hu)
   let p7:=fun hu=>k336 hu p0
   let p8:=nn (fun hu=>k46 a0 p7 hu)
   let p9:=fun hu=>k343 p8 hu
   let p10:=nn (fun hu=>k99 hu a3 p9)
   let p11:=fun hu=>k439 hu p10
   let p12:=fun hu=>k443 hu a6
   let p13:=nn (fun hu=>k93 p11 p12 hu)
   k352 p6 p13
  have k762:c 45 = 0 → c 58 = 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k282 hu a0
   let p2:=fun hu=>k83 a0 hu
   k731 a1 p0 p1 p2 a2
  have k763:c 45 ≠ 0 → c 19 ≠ 1 → c 39 ≠ 1 → c 56 ≠ 1 → c 37 = 1 → c 33 ≠ 2 → c 64 ≠ 0 → c 63 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k353 hu a4
   let p1:=fun hu=>k723 a0 a1 p0 a3 hu a2
   let p2:=nn (fun hu=>k756 p1 hu)
   let p3:=fun hu=>k729 a4 a3 a5 a0 hu a6 a2
   let p4:=nn (fun hu=>k116 a7 p3 hu)
   k460 p2 p4
  have k764:c 59 = 1 → c 40 ≠ 2 → c 45 = 0 → c 19 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k412 hu a0
   let p1:=nn (fun hu=>k76 hu p0 a1)
   let p2:=fun hu=>k502 hu a0
   let p3:=nn (fun hu=>k732 hu p2 a3 a2 a5 a4)
   k407 p1 p3
  have k765:c 44 = 0 → c 52 ≠ 2 → c 40 ≠ 2 → c 24 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k424 a0 hu
   let p1:=nn (fun hu=>k97 p0 hu a1)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k751 p2 hu)
   let p4:=fun hu=>k232 p3 hu
   let p5:=nn (fun hu=>k39 a3 hu p4)
   let p6:=fun hu=>k488 hu p4
   let p7:=fun hu=>k407 hu a0
   let p8:=nn (fun hu=>k76 p7 hu a2)
   let p9:=fun hu=>k277 hu p8
   let p10:=nn (fun hu=>k29 a4 p9 hu)
   let p11:=fun hu=>k287 p10 hu
   let p12:=nn (fun hu=>k113 p6 hu p11)
   k316 p5 p12
  have k766:c 36 ≠ 0 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k744 hu a1 a2 a3
   let p1:=nn (fun hu=>k62 a0 hu p0)
   let p2:=fun hu=>k745 hu p1 a2 a3
   let p3:=fun hu=>k384 p1 hu
   let p4:=nn (fun hu=>k89 a1 p3 hu)
   let p5:=fun hu=>k387 p1 hu
   let p6:=fun hu=>k345 hu p1
   let p7:=fun hu=>k120 hu a3
   let p8:=nn (fun hu=>k761 hu p2 p4 p5 p6 a0 a2 p7)
   let p9:=fun hu=>k161 hu p8
   let p10:=fun hu=>k47 p8 hu
   let p11:=fun hu=>k218 hu p4
   let p12:=fun hu=>k443 hu a2
   let p13:=fun hu=>k341 p8 hu
   let p14:=nn (fun hu=>k99 p13 p5 hu)
   let p15:=fun hu=>k441 hu p14
   let p16:=nn (fun hu=>k93 hu p12 p15)
   let p17:=fun hu=>k350 hu p16
   let p18:=nn (fun hu=>k50 p17 p6 hu)
   let p19:=fun hu=>k349 p18 hu
   let p20:=nn (fun hu=>k755 hu p19)
   let p21:=fun hu=>k414 hu p20
   let p22:=fun hu=>k399 hu a2
   let p23:=fun hu=>k48 p8 hu
   let p24:=fun hu=>k335 p8 hu
   let p25:=fun hu=>k679 hu p5 p23 p24
   let p26:=nn (fun hu=>k69 hu p22 p25)
   let p27:=fun hu=>k222 hu p26
   let p28:=nn (fun hu=>k750 hu p27)
   let p29:=fun hu=>k226 p28 hu
   let p30:=nn (fun hu=>k77 p21 p29 hu)
   let p31:=fun hu=>k378 hu p30
   let p32:=nn (fun hu=>k719 hu p9 p2 p10 p11 p31)
   let p33:=fun hu=>k210 hu p32
   let p34:=fun hu=>k718 hu p9 p10 p11 p31
   let p35:=nn (fun hu=>k2 p7 hu p34)
   let p36:=fun hu=>k132 p35 hu
   let p37:=nn (fun hu=>k58 p24 hu p31)
   let p38:=fun hu=>k380 p37 hu
   let p39:=nn (fun hu=>k117 p2 p38 hu)
   let p40:=fun hu=>k452 hu p39
   let p41:=nn (fun hu=>k96 hu p36 p40)
   let p42:=fun hu=>k250 hu p41
   let p43:=fun hu=>k338 p8 hu
   let p44:=fun hu=>k720 hu p2 p10 p31
   let p45:=nn (fun hu=>k66 p43 hu p44)
   let p46:=fun hu=>k248 hu p45
   let p47:=nn (fun hu=>k23 p42 p46 hu)
   let p48:=fun hu=>k208 hu p47
   let p49:=nn (fun hu=>k15 p33 hu p48)
   let p50:=fun hu=>k209 p49 hu
   let p51:=fun hu=>k253 hu a3
   let p52:=fun hu=>k326 hu p32
   let p53:=nn (fun hu=>k753 hu p52)
   let p54:=fun hu=>k258 hu p53
   let p55:=nn (fun hu=>k24 p51 hu p54)
   let p56:=fun hu=>k260 p55 hu
   let p57:=fun hu=>k134 p35 hu
   let p58:=fun hu=>k168 hu p1
   let p59:=nn (fun hu=>k7 p9 p58 hu)
   let p60:=fun hu=>k166 p59 hu
   let p61:=fun hu=>k297 a3 hu
   let p62:=nn (fun hu=>k763 hu p50 p56 p57 p45 p60 p2 p61)
   let p63:=fun hu=>k427 p62 hu
   let p64:=nn (fun hu=>k105 p63 p57 hu)
   let p65:=fun hu=>k411 hu p64
   let p66:=fun hu=>k353 hu p45
   let p67:=fun hu=>k764 hu p65 p62 p50 p56 p66
   let p68:=nn (fun hu=>k756 p67 hu)
   let p69:=fun hu=>k454 hu p68
   let p70:=fun hu=>k312 hu p62
   let p71:=fun hu=>k282 hu p62
   let p72:=fun hu=>k765 hu p69 p65 p70 p71
   let p73:=fun hu=>k390 p1 hu
   let p74:=fun hu=>k288 hu p62
   let p75:=fun hu=>k83 p62 hu
   let p76:=fun hu=>k731 hu p74 p71 p75 p66
   let p77:=nn (fun hu=>k108 hu p73 p76)
   let p78:=fun hu=>k360 hu p77
   let p79:=nn (fun hu=>k54 p78 p66 hu)
   let p80:=fun hu=>k356 p79 hu
   let p81:=nn (fun hu=>k80 p72 hu p80)
   let p82:=fun hu=>k425 p81 hu
   let p83:=nn (fun hu=>k97 hu p82 p69)
   let p84:=fun hu=>k194 hu p83
   let p85:=nn (fun hu=>k732 p72 hu p50 p62 p66 p56)
   let p86:=fun hu=>k186 hu p85
   let p87:=fun hu=>k193 hu p79
   k13 p84 p86 p87
  have k767:c 19 ≠ 1 → c 45 = 0 → c 39 ≠ 1 → c 40 ≠ 2 → c 58 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu a4
   let p1:=fun hu=>k764 hu a3 a1 a0 a2 p0
   let p2:=fun hu=>k292 hu a4
   let p3:=nn (fun hu=>k732 hu p2 a0 a1 p0 a2)
   let p4:=fun hu=>k312 hu a1
   let p5:=fun hu=>k282 hu a1
   let p6:=nn (fun hu=>k765 p3 hu a3 p4 p5)
   let p7:=fun hu=>k454 p6 hu
   k756 p1 p7
  have k768:c 37 = 1 → c 64 ≠ 0 → c 63 = 1 → c 11 ≠ 1 → c 51 ≠ 1 → c 39 ≠ 1 → c 5 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=nn (fun hu=>k117 a1 p0 hu)
   let p2:=fun hu=>k381 hu p1
   let p3:=fun hu=>k68 a0 hu
   let p4:=fun hu=>k339 hu a0
   let p5:=fun hu=>k452 hu p1
   let p6:=nn (fun hu=>k96 hu a4 p5)
   let p7:=fun hu=>k250 hu p6
   let p8:=fun hu=>k248 hu a0
   let p9:=nn (fun hu=>k23 p7 p8 hu)
   let p10:=fun hu=>k208 hu p9
   let p11:=nn (fun hu=>k15 hu a3 p10)
   let p12:=fun hu=>k210 p11 hu
   let p13:=nn (fun hu=>k672 hu a6 p3 p4 p12)
   let p14:=fun hu=>k10 p13 hu
   let p15:=fun hu=>k737 a1 a5 a2 p2 hu p14 a8 a9
   let p16:=nn (fun hu=>k717 p13 p12 hu)
   let p17:=fun hu=>k218 p16 hu
   k89 a7 p15 p17
  have k769:c 5 ≠ 2 → c 37 ≠ 1 → c 64 ≠ 0 → c 63 = 1 → c 12 ≠ 0 → c 39 ≠ 1 → c 53 ≠ 0 → c 5 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k7 a7 hu a0)
   let p1:=fun hu=>k162 p0 hu
   let p2:=fun hu=>k159 p0 hu
   let p3:=nn (fun hu=>k16 a4 p2 hu)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k89 a8 hu p4)
   let p6:=nn (fun hu=>k737 a2 a5 a3 hu p5 a0 a9 a10)
   let p7:=fun hu=>k60 hu p6
   let p8:=fun hu=>k213 p3 hu
   let p9:=nn (fun hu=>k754 hu p8)
   let p10:=fun hu=>k371 hu p9
   let p11:=fun hu=>k590 hu p1 a0 p10
   let p12:=nn (fun hu=>k66 hu a1 p11)
   let p13:=fun hu=>k338 hu p12
   let p14:=fun hu=>k375 p6 hu
   k563 p1 p7 p13 a6 p14
  have k770:c 41 = 0 → c 23 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a1)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k414 a0 hu
   let p4:=nn (fun hu=>k755 p3 hu)
   let p5:=fun hu=>k349 hu p4
   k50 a2 p2 p5
  have k771:c 38 = 2 → c 12 ≠ 2 → c 64 ≠ 0 → c 39 ≠ 1 → c 53 ≠ 0 → c 49 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu a0
   let p1:=fun hu=>k733 hu a2 a1 a5 a3 p0 a6
   let p2:=fun hu=>k397 a0 hu
   k99 a4 p1 p2
  have k772:c 64 ≠ 0 → c 63 = 1 → c 11 ≠ 1 → c 51 ≠ 1 → c 12 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k399 hu a7
   let p1:=nn (fun hu=>k766 hu a6 a7 a8)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k735 hu a7 a8
   let p4:=fun hu=>k120 hu a8
   let p5:=fun hu=>k768 hu a0 a1 a2 a3 a5 p2 a6 p3 p4
   let p6:=fun hu=>k386 p1 hu
   let p7:=nn (fun hu=>k769 hu p5 a0 a1 a4 a5 p6 p2 a6 p3 p4)
   let p8:=fun hu=>k160 p7 hu
   let p9:=fun hu=>k771 hu p8 a0 a5 p6 a6 a8
   let p10:=nn (fun hu=>k69 hu p0 p9)
   let p11:=fun hu=>k373 hu p10
   let p12:=nn (fun hu=>k16 a4 hu p8)
   let p13:=fun hu=>k217 p12 hu
   let p14:=nn (fun hu=>k89 a6 p13 hu)
   let p15:=fun hu=>k311 hu p14
   let p16:=fun hu=>k344 hu p1
   let p17:=fun hu=>k770 hu p15 p16
   let p18:=fun hu=>k222 hu p10
   let p19:=nn (fun hu=>k750 hu p18)
   let p20:=fun hu=>k226 p19 hu
   let p21:=nn (fun hu=>k77 p17 p20 hu)
   let p22:=fun hu=>k378 hu p21
   let p23:=nn (fun hu=>k58 p11 hu p22)
   let p24:=fun hu=>k336 hu p23
   let p25:=fun hu=>k163 p7 hu
   let p26:=nn (fun hu=>k46 hu p24 p25)
   let p27:=fun hu=>k720 hu a0 p24 p22
   let p28:=nn (fun hu=>k66 hu p5 p27)
   k338 p26 p28
  have k773:c 41 ≠ 0 → c 64 = 0 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k726 a1 hu a0)
   let p1:=fun hu=>k378 p0 hu
   let p2:=nn (fun hu=>k77 a0 hu p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=fun hu=>k375 p0 hu
   let p5:=nn (fun hu=>k69 hu a2 p4)
   let p6:=fun hu=>k222 hu p5
   k750 p3 p6
  have k774:c 64 = 0 → c 0 = 1 → c 58 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k773 hu a0 a7)
   let p1:=nn (fun hu=>k770 p0 hu a3)
   let p2:=fun hu=>k311 p1 hu
   let p3:=nn (fun hu=>k89 a5 hu p2)
   let p4:=fun hu=>k302 p1 hu
   let p5:=nn (fun hu=>k43 hu a6 p4)
   let p6:=fun hu=>k318 hu p5
   let p7:=nn (fun hu=>k569 p3 hu p6)
   let p8:=fun hu=>k213 p7 hu
   let p9:=nn (fun hu=>k754 hu p8)
   let p10:=fun hu=>k371 hu p9
   let p11:=fun hu=>k392 hu a0
   let p12:=fun hu=>k119 a0 hu
   let p13:=fun hu=>k160 hu p7
   let p14:=nn (fun hu=>k7 a4 hu p13)
   let p15:=fun hu=>k162 p14 hu
   k743 p10 a1 p11 p12 p15 a2 p13
  have k775:c 23 = 2 → c 41 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=nn (fun hu=>k77 a1 hu p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k43 hu a2 p3)
   let p5:=fun hu=>k219 hu p4
   k750 p2 p5
  have k776:c 38 = 2 → c 64 ≠ 0 → c 39 ≠ 1 → c 53 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu a0
   let p1:=fun hu=>k397 a0 hu
   let p2:=nn (fun hu=>k99 a3 hu p1)
   let p3:=nn (fun hu=>k771 a0 hu a1 a2 a3 a4 a6)
   let p4:=fun hu=>k160 hu p3
   let p5:=fun hu=>k741 p0 a1 a2 p2 hu p4 a4 a5 a6
   let p6:=fun hu=>k218 p3 hu
   k89 a4 p5 p6
  have k777:c 45 = 0 → c 39 ≠ 1 → c 56 ≠ 1 → c 58 ≠ 2 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k766 hu a4 a5 a6)
   let p1:=fun hu=>k297 a6 hu
   let p2:=fun hu=>k120 hu a6
   let p3:=fun hu=>k427 a0 hu
   let p4:=nn (fun hu=>k105 p3 a2 hu)
   let p5:=fun hu=>k135 hu p4
   let p6:=nn (fun hu=>k2 p2 hu p5)
   let p7:=fun hu=>k344 hu p0
   let p8:=fun hu=>k167 hu p0
   let p9:=fun hu=>k735 hu a5 a6
   let p10:=fun hu=>k399 hu a5
   let p11:=fun hu=>k774 hu p6 a3 p7 p8 a4 p9 p10
   let p12:=fun hu=>k635 hu a2 a3
   let p13:=fun hu=>k389 p0 hu
   let p14:=nn (fun hu=>k108 p13 hu a3)
   let p15:=nn (fun hu=>k767 hu a0 a1 p12 p14)
   let p16:=fun hu=>k209 hu p15
   let p17:=fun hu=>k132 p6 hu
   let p18:=fun hu=>k214 hu a0
   let p19:=fun hu=>k772 p11 hu p16 p17 p18 a1 a4 a5 a6
   let p20:=nn (fun hu=>k116 p1 p19 hu)
   let p21:=fun hu=>k460 hu p20
   let p22:=nn (fun hu=>k756 hu p21)
   let p23:=fun hu=>k450 hu p20
   let p24:=fun hu=>k386 p0 hu
   let p25:=fun hu=>k776 hu p11 a1 p24 a4 p9 a6
   let p26:=nn (fun hu=>k69 hu p10 p25)
   let p27:=fun hu=>k373 hu p26
   let p28:=fun hu=>k435 hu p20
   let p29:=nn (fun hu=>k755 hu p28)
   let p30:=fun hu=>k414 hu p29
   let p31:=fun hu=>k222 hu p26
   let p32:=nn (fun hu=>k750 hu p31)
   let p33:=fun hu=>k226 p32 hu
   let p34:=nn (fun hu=>k77 p30 p33 hu)
   let p35:=fun hu=>k378 hu p34
   let p36:=nn (fun hu=>k58 p27 hu p35)
   let p37:=fun hu=>k336 hu p36
   let p38:=nn (fun hu=>k724 p0 p22 p11 p23 p37 hu a4 a1 p35 p2)
   let p39:=fun hu=>k218 p38 hu
   let p40:=nn (fun hu=>k89 a4 hu p39)
   let p41:=fun hu=>k775 hu p30 p9
   let p42:=fun hu=>k137 hu p38
   let p43:=nn (fun hu=>k747 hu p42)
   let p44:=fun hu=>k138 p43 hu
   k507 p40 p9 p41 p44
  have k778:c 49 = 1 → c 12 ≠ 2 → c 41 ≠ 1 → c 34 ≠ 0 → c 64 ≠ 0 → c 39 ≠ 1 → c 36 = 0 → c 49 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k297 a9 hu
   let p1:=fun hu=>k217 hu a0
   let p2:=nn (fun hu=>k16 hu p1 a1)
   let p3:=nn (fun hu=>k678 a0 a1 a8 hu)
   let p4:=fun hu=>k306 p3 hu
   let p5:=nn (fun hu=>k77 p4 a2 hu)
   let p6:=fun hu=>k378 hu p5
   let p7:=nn (fun hu=>k58 a3 hu p6)
   let p8:=fun hu=>k336 hu p7
   let p9:=fun hu=>k120 hu a9
   let p10:=fun hu=>k730 p2 hu p8 a4 a1 a5 p6 p9
   let p11:=nn (fun hu=>k116 p0 p10 hu)
   let p12:=fun hu=>k450 hu p11
   let p13:=fun hu=>k724 a6 hu a4 p12 p8 a1 a7 a5 p6 p9
   let p14:=fun hu=>k460 hu p11
   k756 p13 p14
  have k779:c 12 ≠ 2 → c 64 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k399 hu a4
   let p1:=nn (fun hu=>k766 hu a3 a4 a5)
   let p2:=fun hu=>k386 p1 hu
   let p3:=fun hu=>k771 hu a0 a1 a2 p2 a3 a5
   let p4:=nn (fun hu=>k69 hu p0 p3)
   let p5:=fun hu=>k373 hu p4
   let p6:=fun hu=>k222 hu p4
   let p7:=nn (fun hu=>k750 hu p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=fun hu=>k735 hu a4 a5
   let p10:=fun hu=>k778 hu a0 p8 p5 a1 a2 p1 a3 p9 a5
   let p11:=nn (fun hu=>k89 a3 p10 hu)
   let p12:=fun hu=>k311 hu p11
   let p13:=fun hu=>k344 hu p1
   let p14:=fun hu=>k770 hu p12 p13
   let p15:=nn (fun hu=>k77 p14 p8 hu)
   let p16:=fun hu=>k378 hu p15
   let p17:=nn (fun hu=>k58 p5 hu p16)
   let p18:=fun hu=>k336 hu p17
   let p19:=fun hu=>k733 hu a1 a0 a3 a2 p16 a5
   let p20:=nn (fun hu=>k99 p2 p19 hu)
   let p21:=fun hu=>k343 hu p20
   let p22:=nn (fun hu=>k46 hu p18 p21)
   let p23:=fun hu=>k338 p22 hu
   let p24:=fun hu=>k720 hu a1 p18 p16
   let p25:=nn (fun hu=>k66 p23 hu p24)
   let p26:=fun hu=>k120 hu a5
   let p27:=fun hu=>k167 hu p1
   let p28:=fun hu=>k718 hu p27 p18 a0 p16
   let p29:=nn (fun hu=>k2 p26 hu p28)
   let p30:=fun hu=>k134 p29 hu
   let p31:=nn (fun hu=>k719 hu p27 a1 p18 a0 p16)
   let p32:=fun hu=>k57 p31 hu
   let p33:=fun hu=>k297 a5 hu
   let p34:=fun hu=>k380 p17 hu
   let p35:=nn (fun hu=>k117 a1 p34 hu)
   let p36:=fun hu=>k452 hu p35
   let p37:=fun hu=>k724 p1 hu a1 p36 p18 a0 a3 a2 p16 p26
   let p38:=nn (fun hu=>k756 p37 hu)
   let p39:=fun hu=>k460 p38 hu
   let p40:=nn (fun hu=>k116 p33 hu p39)
   let p41:=nn (fun hu=>k729 p25 p30 p32 hu p40 a1 a2)
   let p42:=fun hu=>k353 hu p25
   let p43:=fun hu=>k762 p41 hu p42
   k777 p41 a2 p30 p43 a3 a4 a5
  have k780:c 64 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k766 hu a2 a3 a4)
   let p1:=fun hu=>k167 hu p0
   let p2:=nn (fun hu=>k779 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k7 p1 hu p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k218 p2 hu
   let p7:=nn (fun hu=>k89 a2 hu p6)
   let p8:=fun hu=>k386 p0 hu
   let p9:=fun hu=>k344 hu p0
   let p10:=fun hu=>k137 hu p2
   let p11:=nn (fun hu=>k747 hu p10)
   let p12:=fun hu=>k138 p11 hu
   let p13:=fun hu=>k18 hu p2
   let p14:=fun hu=>k735 hu a3 a4
   let p15:=fun hu=>k776 hu a0 a1 p8 a2 p14 a4
   let p16:=fun hu=>k512 p7 p8 p9 p1 p12 p13 p15 hu
   let p17:=fun hu=>k591 hu p5 p16 p8 p15
   let p18:=fun hu=>k213 p2 hu
   let p19:=nn (fun hu=>k754 hu p18)
   let p20:=fun hu=>k371 hu p19
   let p21:=fun hu=>k590 hu p5 p3 p20
   let p22:=nn (fun hu=>k66 p17 hu p21)
   let p23:=nn (fun hu=>k117 a0 hu p16)
   k393 p22 p23
  have k781:c 64 = 0 → c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a3
   let p1:=fun hu=>k436 hu a0
   let p2:=nn (fun hu=>k755 p1 hu)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k2 p0 hu p3)
   let p5:=nn (fun hu=>k766 hu a1 a2 a3)
   let p6:=fun hu=>k344 hu p5
   let p7:=fun hu=>k167 hu p5
   let p8:=fun hu=>k735 hu a2 a3
   let p9:=fun hu=>k399 hu a2
   let p10:=nn (fun hu=>k774 a0 p4 hu p6 p7 a1 p8 p9)
   let p11:=fun hu=>k392 hu a0
   let p12:=nn (fun hu=>k773 hu a0 p9)
   let p13:=nn (fun hu=>k770 p12 hu p6)
   let p14:=fun hu=>k311 p13 hu
   let p15:=nn (fun hu=>k89 a1 hu p14)
   let p16:=fun hu=>k302 p13 hu
   let p17:=nn (fun hu=>k43 hu p8 p16)
   let p18:=fun hu=>k318 hu p17
   let p19:=nn (fun hu=>k569 p15 hu p18)
   let p20:=fun hu=>k160 hu p19
   let p21:=nn (fun hu=>k7 p7 hu p20)
   let p22:=fun hu=>k162 p21 hu
   let p23:=fun hu=>k213 p19 hu
   let p24:=nn (fun hu=>k754 hu p23)
   let p25:=fun hu=>k371 hu p24
   let p26:=fun hu=>k590 hu p22 p20 p25
   let p27:=nn (fun hu=>k66 p11 hu p26)
   let p28:=fun hu=>k353 hu p27
   let p29:=fun hu=>k762 hu p10 p28
   let p30:=fun hu=>k182 hu p10
   let p31:=nn (fun hu=>k749 hu p30)
   let p32:=fun hu=>k148 hu p31
   let p33:=fun hu=>k33 a3 hu
   let p34:=nn (fun hu=>k529 p2 p0 hu p33)
   let p35:=fun hu=>k459 hu p34
   let p36:=nn (fun hu=>k756 p35 hu)
   let p37:=fun hu=>k367 hu p36
   let p38:=fun hu=>k179 p31 hu
   let p39:=fun hu=>k134 p4 hu
   let p40:=fun hu=>k652 p37 hu p38 p39
   let p41:=nn (fun hu=>k6 hu p32 p40)
   let p42:=fun hu=>k150 p41 hu
   let p43:=fun hu=>k293 hu p10
   let p44:=nn (fun hu=>k30 p42 hu p43)
   let p45:=fun hu=>k289 p44 hu
   let p46:=fun hu=>k215 p19 hu
   k82 p29 p45 p46
  have k782:c 12 = 2 → c 25 ≠ 0 → c 33 ≠ 0 → c 64 ≠ 0 → c 53 ≠ 0 → c 30 ≠ 0 → c 5 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k7 a6 hu p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k218 a0 hu
   let p4:=nn (fun hu=>k89 a7 hu p3)
   let p5:=nn (fun hu=>k507 p4 a8 hu a1)
   let p6:=nn (fun hu=>k775 p5 hu a8)
   let p7:=fun hu=>k310 hu p4
   let p8:=nn (fun hu=>k510 p6 p7 a5 hu)
   let p9:=fun hu=>k438 p8 hu
   let p10:=nn (fun hu=>k117 a3 hu p9)
   let p11:=fun hu=>k380 hu p10
   let p12:=fun hu=>k393 hu p10
   let p13:=fun hu=>k590 hu p2 p0 a2
   let p14:=nn (fun hu=>k66 hu p12 p13)
   let p15:=fun hu=>k338 hu p14
   let p16:=fun hu=>k376 hu p6
   let p17:=nn (fun hu=>k58 p16 p11 hu)
   let p18:=fun hu=>k375 p17 hu
   k563 p2 p11 p15 a4 p18
  have k783:c 49 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k253 hu a2
   let p1:=fun hu=>k781 hu a0 a1 a2
   let p2:=nn (fun hu=>k780 p1 hu a0 a1 a2)
   let p3:=fun hu=>k260 hu p2
   let p4:=nn (fun hu=>k24 p0 p3 hu)
   let p5:=fun hu=>k258 p4 hu
   let p6:=nn (fun hu=>k753 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k766 hu a0 a1 a2)
   let p9:=fun hu=>k167 hu p8
   let p10:=fun hu=>k269 p4 hu
   let p11:=nn (fun hu=>k757 hu p10)
   let p12:=fun hu=>k324 hu p11
   let p13:=fun hu=>k386 p8 hu
   let p14:=fun hu=>k344 hu p8
   let p15:=fun hu=>k735 hu a1 a2
   let p16:=fun hu=>k782 hu p12 p7 p1 p13 p14 p9 a0 p15
   let p17:=fun hu=>k264 p4 hu
   let p18:=nn (fun hu=>k754 hu p17)
   let p19:=fun hu=>k212 hu p18
   let p20:=nn (fun hu=>k16 p19 hu p16)
   let p21:=fun hu=>k217 p20 hu
   let p22:=nn (fun hu=>k89 a0 p21 hu)
   let p23:=fun hu=>k311 hu p22
   let p24:=fun hu=>k770 hu p23 p14
   let p25:=fun hu=>k457 hu a1
   let p26:=fun hu=>k267 p4 hu
   let p27:=nn (fun hu=>k102 hu p25 p26)
   let p28:=fun hu=>k228 hu p27
   let p29:=nn (fun hu=>k750 hu p28)
   let p30:=fun hu=>k226 p29 hu
   let p31:=nn (fun hu=>k77 p24 p30 hu)
   let p32:=fun hu=>k378 hu p31
   let p33:=nn (fun hu=>k719 p7 p9 p1 hu p16 p32)
   let p34:=fun hu=>k336 p33 hu
   let p35:=nn (fun hu=>k58 hu p34 p32)
   let p36:=fun hu=>k373 p35 hu
   let p37:=fun hu=>k399 hu a1
   let p38:=fun hu=>k342 p33 hu
   let p39:=nn (fun hu=>k99 p13 p38 hu)
   let p40:=fun hu=>k397 hu p39
   k69 p36 p37 p40
  have k784:c 30 ≠ 1 → c 30 ≠ 0 → c 29 = 1 → c 62 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k443 hu a3
   let p1:=nn (fun hu=>k50 a1 a0 hu)
   let p2:=fun hu=>k352 p1 hu
   let p3:=nn (fun hu=>k93 hu p0 p2)
   let p4:=fun hu=>k342 a2 hu
   let p5:=fun hu=>k336 a2 hu
   let p6:=fun hu=>k47 hu a2
   let p7:=fun hu=>k759 hu p5 p6 a0 a3 a4
   let p8:=nn (fun hu=>k99 hu p4 p7)
   k439 p3 p8
  have k785:c 30 = 1 → c 29 = 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 27 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a1 hu
   let p1:=fun hu=>k345 a0 hu
   let p2:=nn (fun hu=>k62 a2 p1 hu)
   let p3:=fun hu=>k388 p2 hu
   let p4:=nn (fun hu=>k99 hu p0 p3)
   let p5:=fun hu=>k395 hu p4
   let p6:=fun hu=>k49 a1 hu
   let p7:=fun hu=>k304 hu a0
   let p8:=nn (fun hu=>k35 a3 p7 hu)
   let p9:=nn (fun hu=>k775 p8 hu a4)
   let p10:=fun hu=>k376 hu p9
   let p11:=fun hu=>k679 hu p0 p6 p10
   k69 p5 a5 p11
  have k786:c 29 = 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 27 ≠ 1 → c 62 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=fun hu=>k47 hu a0
   let p3:=fun hu=>k399 hu a4
   let p4:=fun hu=>k785 hu a0 a1 a2 a3 p3
   let p5:=fun hu=>k759 hu p1 p2 p4 a4 a5
   let p6:=nn (fun hu=>k99 hu p0 p5)
   let p7:=fun hu=>k395 hu p6
   let p8:=nn (fun hu=>k69 p7 p3 hu)
   let p9:=fun hu=>k49 a0 hu
   let p10:=nn (fun hu=>k679 p8 p0 p9 hu)
   let p11:=fun hu=>k376 p10 hu
   let p12:=fun hu=>k775 hu p11 a3
   let p13:=nn (fun hu=>k35 a2 hu p12)
   let p14:=nn (fun hu=>k784 p4 hu a0 a4 a5)
   let p15:=fun hu=>k347 p14 hu
   let p16:=nn (fun hu=>k755 p15 hu)
   let p17:=fun hu=>k416 hu p16
   let p18:=nn (fun hu=>k77 p11 hu p17)
   k307 p13 p18
  have k787:c 41 ≠ 0 → c 41 ≠ 2 → c 23 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k77 a0 hu a1)
   let p1:=fun hu=>k307 hu p0
   let p2:=fun hu=>k775 hu a0 a3
   k35 a2 p1 p2
  have k788:c 30 = 0 → c 12 ≠ 2 → c 64 ≠ 0 → c 29 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 49 ≠ 1 → c 27 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k347 a0 hu
   let p1:=nn (fun hu=>k755 p0 hu)
   let p2:=fun hu=>k416 hu p1
   let p3:=nn (fun hu=>k787 hu p2 a5 a7)
   let p4:=fun hu=>k376 hu p3
   let p5:=fun hu=>k438 p1 hu
   let p6:=nn (fun hu=>k117 a2 hu p5)
   let p7:=fun hu=>k380 hu p6
   let p8:=nn (fun hu=>k58 p4 p7 hu)
   let p9:=fun hu=>k337 hu p8
   let p10:=nn (fun hu=>k46 hu a3 p9)
   let p11:=fun hu=>k161 hu p10
   let p12:=fun hu=>k681 hu a6 a1 p11
   let p13:=nn (fun hu=>k62 a4 hu p12)
   let p14:=fun hu=>k341 p10 hu
   let p15:=fun hu=>k350 a0 hu
   let p16:=nn (fun hu=>k93 p15 a8 hu)
   let p17:=fun hu=>k441 p16 hu
   let p18:=nn (fun hu=>k99 p14 hu p17)
   k387 p13 p18
  have k789:c 41 = 0 → c 30 ≠ 0 → c 12 ≠ 2 → c 64 ≠ 0 → c 29 ≠ 1 → c 49 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k770 a0 hu a1)
   let p1:=fun hu=>k305 p0 hu
   let p2:=nn (fun hu=>k50 a1 hu p1)
   let p3:=fun hu=>k302 p0 hu
   let p4:=nn (fun hu=>k43 hu a6 p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k598 p2 a5 p5 hu p3)
   let p7:=nn (fun hu=>k681 p6 a5 a2 hu)
   let p8:=fun hu=>k161 p7 hu
   let p9:=fun hu=>k376 hu a0
   let p10:=fun hu=>k414 a0 hu
   let p11:=nn (fun hu=>k755 p10 hu)
   let p12:=fun hu=>k438 p11 hu
   let p13:=nn (fun hu=>k117 a3 hu p12)
   let p14:=fun hu=>k380 hu p13
   let p15:=nn (fun hu=>k58 p9 p14 hu)
   let p16:=fun hu=>k337 hu p15
   k46 p8 a4 p16
  have k790:c 12 ≠ 2 → c 64 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k783 hu a2 a3)
   let p1:=fun hu=>k216 hu p0
   let p2:=nn (fun hu=>k16 p1 hu a0)
   let p3:=fun hu=>k159 hu p2
   let p4:=fun hu=>k383 hu p0
   let p5:=fun hu=>k309 hu p0
   let p6:=fun hu=>k735 hu a2 a3
   let p7:=fun hu=>k120 hu a3
   let p8:=fun hu=>k786 hu p4 p5 p6 a2 p7
   let p9:=fun hu=>k90 p0 hu
   let p10:=fun hu=>k443 hu a2
   let p11:=fun hu=>k788 hu a0 a1 p8 p4 p5 p9 p6 p10
   let p12:=fun hu=>k789 hu p11 a0 a1 p8 p9 p6
   let p13:=fun hu=>k775 hu p12 p6
   let p14:=nn (fun hu=>k35 p5 hu p13)
   let p15:=fun hu=>k304 p14 hu
   let p16:=nn (fun hu=>k50 p11 p15 hu)
   let p17:=fun hu=>k346 p16 hu
   let p18:=nn (fun hu=>k787 p12 hu p5 p6)
   let p19:=fun hu=>k378 hu p18
   let p20:=fun hu=>k720 hu a1 p8 p19
   let p21:=fun hu=>k352 p16 hu
   let p22:=nn (fun hu=>k93 hu p10 p21)
   let p23:=fun hu=>k439 p22 hu
   let p24:=nn (fun hu=>k62 p4 hu p17)
   let p25:=fun hu=>k387 p24 hu
   let p26:=nn (fun hu=>k99 p23 p25 hu)
   let p27:=fun hu=>k397 hu p26
   let p28:=fun hu=>k511 hu p8 p23 p27
   let p29:=nn (fun hu=>k659 p3 p17 p8 p20 p27 hu p28)
   let p30:=fun hu=>k210 hu p29
   let p31:=fun hu=>k343 hu p26
   let p32:=nn (fun hu=>k46 hu p8 p31)
   let p33:=fun hu=>k161 hu p32
   let p34:=fun hu=>k718 hu p33 p8 a0 p19
   let p35:=nn (fun hu=>k2 p7 hu p34)
   let p36:=fun hu=>k132 p35 hu
   let p37:=nn (fun hu=>k58 p28 hu p19)
   let p38:=fun hu=>k380 p37 hu
   let p39:=nn (fun hu=>k117 a1 p38 hu)
   let p40:=fun hu=>k452 hu p39
   let p41:=nn (fun hu=>k96 hu p36 p40)
   let p42:=fun hu=>k250 hu p41
   let p43:=fun hu=>k338 p32 hu
   let p44:=nn (fun hu=>k66 p43 hu p20)
   let p45:=fun hu=>k248 hu p44
   let p46:=nn (fun hu=>k23 p42 p45 hu)
   let p47:=fun hu=>k208 hu p46
   let p48:=nn (fun hu=>k15 p30 hu p47)
   let p49:=fun hu=>k209 p48 hu
   let p50:=fun hu=>k253 hu a3
   let p51:=fun hu=>k326 hu p29
   let p52:=nn (fun hu=>k753 hu p51)
   let p53:=fun hu=>k258 hu p52
   let p54:=nn (fun hu=>k24 p50 hu p53)
   let p55:=fun hu=>k260 p54 hu
   let p56:=fun hu=>k134 p35 hu
   let p57:=fun hu=>k57 p29 hu
   let p58:=fun hu=>k297 a3 hu
   let p59:=nn (fun hu=>k763 hu p49 p55 p56 p44 p57 a1 p58)
   let p60:=fun hu=>k427 p59 hu
   let p61:=nn (fun hu=>k105 p60 p56 hu)
   let p62:=fun hu=>k411 hu p61
   let p63:=fun hu=>k353 hu p44
   let p64:=fun hu=>k764 hu p62 p59 p49 p55 p63
   let p65:=nn (fun hu=>k756 p64 hu)
   let p66:=fun hu=>k454 hu p65
   let p67:=fun hu=>k312 hu p59
   let p68:=fun hu=>k282 hu p59
   let p69:=fun hu=>k765 hu p66 p62 p67 p68
   let p70:=fun hu=>k390 p24 hu
   let p71:=fun hu=>k288 hu p59
   let p72:=fun hu=>k83 p59 hu
   let p73:=fun hu=>k731 hu p71 p68 p72 p63
   let p74:=nn (fun hu=>k108 hu p70 p73)
   let p75:=fun hu=>k360 hu p74
   let p76:=nn (fun hu=>k54 p75 p63 hu)
   let p77:=fun hu=>k356 p76 hu
   let p78:=nn (fun hu=>k80 p69 hu p77)
   let p79:=fun hu=>k425 p78 hu
   let p80:=nn (fun hu=>k97 hu p79 p66)
   let p81:=fun hu=>k194 hu p80
   let p82:=nn (fun hu=>k732 p69 hu p49 p59 p63 p55)
   let p83:=fun hu=>k186 hu p82
   let p84:=fun hu=>k193 hu p76
   k13 p81 p83 p84
  have k791:c 30 = 2 → c 12 = 2 → c 29 ≠ 1 → c 36 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 a0 hu
   let p1:=nn (fun hu=>k62 a3 hu p0)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k160 hu a1
   let p4:=fun hu=>k213 a1 hu
   let p5:=nn (fun hu=>k754 hu p4)
   let p6:=fun hu=>k371 hu p5
   let p7:=fun hu=>k590 hu a2 p3 p6
   let p8:=fun hu=>k352 a0 hu
   let p9:=nn (fun hu=>k93 hu a4 p8)
   let p10:=fun hu=>k439 p9 hu
   let p11:=fun hu=>k387 p1 hu
   let p12:=nn (fun hu=>k99 p10 p11 hu)
   let p13:=fun hu=>k397 hu p12
   let p14:=fun hu=>k511 hu a2 p10 p13
   k659 p2 p0 a2 p7 p13 p6 p14
  have k792:c 30 ≠ 0 → c 30 ≠ 2 → c 33 ≠ 0 → c 5 ≠ 2 → c 64 ≠ 0 → c 29 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 27 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k50 a0 hu a1)
   let p1:=fun hu=>k304 hu p0
   let p2:=nn (fun hu=>k35 a7 p1 hu)
   let p3:=nn (fun hu=>k775 p2 hu a8)
   let p4:=nn (fun hu=>k510 p3 p1 a0 hu)
   let p5:=fun hu=>k130 hu p4
   let p6:=nn (fun hu=>k2 a9 hu p5)
   let p7:=fun hu=>k438 p4 hu
   let p8:=fun hu=>k345 p0 hu
   let p9:=nn (fun hu=>k62 a6 p8 hu)
   let p10:=fun hu=>k391 p9 hu
   let p11:=nn (fun hu=>k743 a2 p6 hu p7 a5 p10 a3)
   let p12:=fun hu=>k338 hu p11
   let p13:=fun hu=>k376 hu p3
   let p14:=nn (fun hu=>k117 a4 hu p7)
   let p15:=fun hu=>k380 hu p14
   let p16:=nn (fun hu=>k58 p13 p15 hu)
   let p17:=fun hu=>k337 hu p16
   k46 p12 a5 p17
  have k793:c 64 ≠ 0 → c 62 = 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k790 hu a0 a1 a2)
   let p1:=nn (fun hu=>k783 hu a1 a2)
   let p2:=fun hu=>k383 hu p1
   let p3:=fun hu=>k309 hu p1
   let p4:=fun hu=>k735 hu a1 a2
   let p5:=fun hu=>k120 hu a2
   let p6:=fun hu=>k786 hu p2 p3 p4 a1 p5
   let p7:=fun hu=>k443 hu a1
   let p8:=fun hu=>k791 hu p0 p6 p2 p7
   let p9:=fun hu=>k213 p0 hu
   let p10:=nn (fun hu=>k754 hu p9)
   let p11:=fun hu=>k371 hu p10
   let p12:=fun hu=>k160 hu p0
   let p13:=nn (fun hu=>k792 hu p8 p11 p12 a0 p6 p2 p3 p4 p5)
   let p14:=fun hu=>k347 p13 hu
   let p15:=nn (fun hu=>k755 p14 hu)
   let p16:=fun hu=>k438 p15 hu
   let p17:=nn (fun hu=>k117 a0 hu p16)
   let p18:=fun hu=>k393 hu p17
   let p19:=fun hu=>k590 hu p6 p12 p11
   let p20:=nn (fun hu=>k66 hu p18 p19)
   let p21:=fun hu=>k338 hu p20
   let p22:=fun hu=>k416 hu p15
   let p23:=nn (fun hu=>k787 hu p22 p3 p4)
   let p24:=fun hu=>k376 hu p23
   let p25:=fun hu=>k380 hu p17
   let p26:=nn (fun hu=>k58 p24 p25 hu)
   let p27:=fun hu=>k337 hu p26
   k46 p21 p6 p27
  have k794:c 62 = 1 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k783 hu a0 a1)
   let p1:=fun hu=>k383 hu p0
   let p2:=nn (fun hu=>k793 hu a0 a1)
   let p3:=fun hu=>k745 p2 hu a0 a1
   let p4:=nn (fun hu=>k62 p1 p3 hu)
   let p5:=fun hu=>k90 p0 hu
   let p6:=fun hu=>k120 hu a1
   let p7:=fun hu=>k436 hu p2
   let p8:=nn (fun hu=>k755 p7 hu)
   let p9:=fun hu=>k130 hu p8
   let p10:=nn (fun hu=>k2 p6 hu p9)
   let p11:=fun hu=>k392 hu p2
   let p12:=fun hu=>k119 p2 hu
   let p13:=fun hu=>k309 hu p0
   let p14:=fun hu=>k735 hu a0 a1
   let p15:=fun hu=>k786 hu p1 p13 p14 a0 p6
   let p16:=fun hu=>k391 p4 hu
   let p17:=fun hu=>k169 hu p4
   let p18:=nn (fun hu=>k743 hu p10 p11 p12 p15 p16 p17)
   let p19:=fun hu=>k164 hu p18
   let p20:=nn (fun hu=>k681 p4 p5 hu p19)
   let p21:=fun hu=>k371 p18 hu
   let p22:=nn (fun hu=>k754 p21 hu)
   k213 p20 p22
  have k795:c 64 = 0 → c 36 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k436 hu a0
   let p1:=nn (fun hu=>k755 p0 hu)
   let p2:=fun hu=>k120 hu a5
   let p3:=fun hu=>k33 a5 hu
   let p4:=nn (fun hu=>k529 p1 p2 hu p3)
   let p5:=fun hu=>k446 hu p4
   let p6:=fun hu=>k294 a5 hu
   let p7:=fun hu=>k794 hu a5
   let p8:=nn (fun hu=>k114 p6 p7 hu)
   let p9:=fun hu=>k444 hu p8
   let p10:=nn (fun hu=>k93 hu p5 p9)
   let p11:=fun hu=>k350 hu p10
   let p12:=fun hu=>k349 hu p1
   let p13:=nn (fun hu=>k50 p11 hu p12)
   let p14:=fun hu=>k345 p13 hu
   let p15:=nn (fun hu=>k62 a1 p14 hu)
   let p16:=fun hu=>k130 hu p1
   let p17:=nn (fun hu=>k2 p2 hu p16)
   let p18:=fun hu=>k391 p15 hu
   let p19:=fun hu=>k392 hu a0
   let p20:=fun hu=>k119 a0 hu
   let p21:=fun hu=>k169 hu p15
   let p22:=nn (fun hu=>k743 hu p17 p19 p20 a2 p18 p21)
   let p23:=fun hu=>k164 hu p22
   let p24:=fun hu=>k416 hu p1
   let p25:=nn (fun hu=>k787 hu p24 a3 a4)
   let p26:=fun hu=>k225 hu p25
   let p27:=nn (fun hu=>k750 hu p26)
   let p28:=fun hu=>k223 p27 hu
   let p29:=nn (fun hu=>k774 a0 p17 p18 p11 p23 hu a4 p28)
   let p30:=fun hu=>k90 p29 hu
   let p31:=fun hu=>k371 p22 hu
   let p32:=nn (fun hu=>k754 p31 hu)
   let p33:=fun hu=>k213 hu p32
   k681 p15 p30 p33 p23
  have k796:c 41 = 0 → c 12 ≠ 2 → c 36 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k795 hu a2 a3 a4 a5 a6
   let p1:=fun hu=>k678 hu a1 a5 a4
   let p2:=nn (fun hu=>k789 a0 hu a1 p0 a3 p1 a5)
   let p3:=fun hu=>k414 a0 hu
   let p4:=nn (fun hu=>k755 p3 hu)
   let p5:=fun hu=>k120 hu a6
   let p6:=fun hu=>k33 a6 hu
   let p7:=nn (fun hu=>k529 p4 p5 hu p6)
   let p8:=fun hu=>k446 hu p7
   k788 p2 a1 p0 a3 a2 a4 p1 a5 p8
  have k797:c 33 = 0 → c 34 ≠ 2 → c 49 ≠ 1 → c 12 ≠ 2 → c 64 ≠ 0 → c 36 ≠ 0 → c 29 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k120 hu a7
   let p2:=fun hu=>k164 hu a0
   let p3:=fun hu=>k718 hu p2 a6 a3 a1
   let p4:=nn (fun hu=>k2 p1 hu p3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=fun hu=>k368 a0 hu
   let p7:=fun hu=>k720 hu a4 a6 a1
   let p8:=nn (fun hu=>k66 p6 hu p7)
   let p9:=fun hu=>k393 p8 hu
   let p10:=nn (fun hu=>k117 a4 p9 hu)
   let p11:=fun hu=>k452 hu p10
   let p12:=nn (fun hu=>k96 hu p5 p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=fun hu=>k248 hu p8
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k208 hu p15
   let p17:=nn (fun hu=>k15 p0 hu p16)
   let p18:=fun hu=>k209 p17 hu
   let p19:=fun hu=>k253 hu a7
   let p20:=fun hu=>k326 hu a0
   let p21:=nn (fun hu=>k753 hu p20)
   let p22:=fun hu=>k258 hu p21
   let p23:=nn (fun hu=>k24 p19 hu p22)
   let p24:=fun hu=>k260 p23 hu
   let p25:=fun hu=>k134 p4 hu
   let p26:=fun hu=>k57 a0 hu
   let p27:=fun hu=>k297 a7 hu
   let p28:=nn (fun hu=>k763 hu p18 p24 p25 p8 p26 a4 p27)
   let p29:=fun hu=>k427 p28 hu
   let p30:=nn (fun hu=>k105 p29 p25 hu)
   let p31:=fun hu=>k411 hu p30
   let p32:=fun hu=>k353 hu p8
   let p33:=fun hu=>k764 hu p31 p28 p18 p24 p32
   let p34:=nn (fun hu=>k756 p33 hu)
   let p35:=fun hu=>k454 hu p34
   let p36:=fun hu=>k312 hu p28
   let p37:=fun hu=>k282 hu p28
   let p38:=fun hu=>k765 hu p35 p31 p36 p37
   let p39:=fun hu=>k681 hu a2 a3 p2
   let p40:=nn (fun hu=>k62 a5 hu p39)
   let p41:=fun hu=>k390 p40 hu
   let p42:=fun hu=>k288 hu p28
   let p43:=fun hu=>k83 p28 hu
   let p44:=fun hu=>k731 hu p42 p37 p43 p32
   let p45:=nn (fun hu=>k108 hu p41 p44)
   let p46:=fun hu=>k360 hu p45
   let p47:=nn (fun hu=>k54 p46 p32 hu)
   let p48:=fun hu=>k356 p47 hu
   let p49:=nn (fun hu=>k80 p38 hu p48)
   let p50:=fun hu=>k425 p49 hu
   let p51:=nn (fun hu=>k97 hu p50 p35)
   let p52:=fun hu=>k194 hu p51
   let p53:=nn (fun hu=>k732 p38 hu p18 p28 p32 p24)
   let p54:=fun hu=>k186 hu p53
   let p55:=fun hu=>k193 hu p47
   k13 p52 p54 p55
  have k798:c 12 ≠ 2 → c 36 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k253 hu a5
   let p1:=fun hu=>k796 hu a0 a1 a2 a3 a4 a5
   let p2:=nn (fun hu=>k787 p1 hu a3 a4)
   let p3:=fun hu=>k378 hu p2
   let p4:=fun hu=>k678 hu a0 a4 a3
   let p5:=fun hu=>k795 hu a1 a2 a3 a4 a5
   let p6:=fun hu=>k797 hu p3 p4 a0 p5 a1 a2 a5
   let p7:=fun hu=>k717 hu p6 a0
   let p8:=fun hu=>k416 p2 hu
   let p9:=nn (fun hu=>k755 hu p8)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k775 hu p1 a4
   let p12:=nn (fun hu=>k35 a3 hu p11)
   let p13:=fun hu=>k304 p12 hu
   let p14:=nn (fun hu=>k50 p10 p13 hu)
   let p15:=fun hu=>k346 p14 hu
   let p16:=fun hu=>k720 hu p5 a2 p3
   let p17:=fun hu=>k294 a5 hu
   let p18:=fun hu=>k794 hu a5
   let p19:=nn (fun hu=>k114 p17 p18 hu)
   let p20:=fun hu=>k400 hu p19
   let p21:=nn (fun hu=>k659 p7 p15 a2 p16 p20 p6 hu)
   let p22:=fun hu=>k373 p21 hu
   let p23:=nn (fun hu=>k69 p22 hu p20)
   let p24:=fun hu=>k223 hu p23
   let p25:=nn (fun hu=>k750 p24 hu)
   let p26:=fun hu=>k228 p25 hu
   let p27:=fun hu=>k697 hu p26 p7 p15 p11
   let p28:=nn (fun hu=>k24 p0 hu p27)
   let p29:=fun hu=>k458 hu p19
   let p30:=nn (fun hu=>k102 p26 hu p29)
   k266 p28 p30
  have k799:c 41 = 2 → c 37 ≠ 2 → c 33 ≠ 0 → c 36 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k253 hu a6
   let p1:=fun hu=>k416 a0 hu
   let p2:=nn (fun hu=>k755 hu p1)
   let p3:=fun hu=>k347 hu p2
   let p4:=fun hu=>k308 hu a0
   let p5:=nn (fun hu=>k35 a5 hu p4)
   let p6:=fun hu=>k304 p5 hu
   let p7:=nn (fun hu=>k50 p3 p6 hu)
   let p8:=fun hu=>k346 p7 hu
   let p9:=nn (fun hu=>k62 a3 hu p8)
   let p10:=fun hu=>k168 hu p9
   let p11:=fun hu=>k294 a6 hu
   let p12:=fun hu=>k794 hu a6
   let p13:=nn (fun hu=>k114 p11 p12 hu)
   let p14:=fun hu=>k400 hu p13
   let p15:=nn (fun hu=>k659 p10 p8 a4 a1 p14 a2 hu)
   let p16:=fun hu=>k373 p15 hu
   let p17:=nn (fun hu=>k69 p16 hu p14)
   let p18:=fun hu=>k223 hu p17
   let p19:=nn (fun hu=>k750 p18 hu)
   let p20:=fun hu=>k228 p19 hu
   let p21:=fun hu=>k697 hu p20 p10 p8 p4
   let p22:=nn (fun hu=>k24 p0 hu p21)
   let p23:=fun hu=>k458 hu p13
   let p24:=nn (fun hu=>k102 p20 hu p23)
   k266 p22 p24
  have k800:c 36 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 0 → c 27 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k798 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k160 hu p0
   let p2:=fun hu=>k213 p0 hu
   let p3:=nn (fun hu=>k754 hu p2)
   let p4:=fun hu=>k371 hu p3
   let p5:=fun hu=>k590 hu a1 p1 p4
   let p6:=fun hu=>k799 hu p5 p4 a0 a1 a2 a4
   let p7:=nn (fun hu=>k787 hu p6 a2 a3)
   let p8:=fun hu=>k414 p7 hu
   let p9:=nn (fun hu=>k755 p8 hu)
   let p10:=fun hu=>k438 p9 hu
   let p11:=fun hu=>k225 hu p7
   let p12:=nn (fun hu=>k750 hu p11)
   let p13:=fun hu=>k223 p12 hu
   let p14:=fun hu=>k294 a4 hu
   let p15:=fun hu=>k794 hu a4
   let p16:=nn (fun hu=>k114 p14 p15 hu)
   let p17:=fun hu=>k400 hu p16
   let p18:=nn (fun hu=>k69 hu p13 p17)
   let p19:=fun hu=>k395 p18 hu
   let p20:=fun hu=>k591 hu a1 p10 p19 p17
   let p21:=fun hu=>k795 hu a0 a1 a2 a3 a4
   let p22:=nn (fun hu=>k117 p21 hu p10)
   let p23:=fun hu=>k393 hu p22
   k66 p20 p23 p5
  have k801:c 37 ≠ 2 → c 33 ≠ 0 → c 36 = 0 → c 29 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k120 hu a4
   let p1:=fun hu=>k383 a2 hu
   let p2:=fun hu=>k167 hu a2
   let p3:=nn (fun hu=>k672 hu p2 a0 a3 a1)
   let p4:=nn (fun hu=>k717 p3 a1 hu)
   let p5:=fun hu=>k218 p4 hu
   let p6:=nn (fun hu=>k89 p1 hu p5)
   let p7:=fun hu=>k386 a2 hu
   let p8:=fun hu=>k344 hu a2
   let p9:=fun hu=>k137 hu p4
   let p10:=nn (fun hu=>k747 hu p9)
   let p11:=fun hu=>k138 p10 hu
   let p12:=fun hu=>k18 hu p4
   let p13:=fun hu=>k294 a4 hu
   let p14:=fun hu=>k794 hu a4
   let p15:=nn (fun hu=>k114 p13 p14 hu)
   let p16:=fun hu=>k400 hu p15
   let p17:=fun hu=>k512 p6 p7 p8 p2 p11 p12 p16 hu
   let p18:=fun hu=>k591 hu a3 p17 p7 p16
   let p19:=nn (fun hu=>k66 p18 hu a0)
   let p20:=fun hu=>k393 p19 hu
   let p21:=nn (fun hu=>k117 hu p20 p17)
   let p22:=fun hu=>k436 hu p21
   let p23:=nn (fun hu=>k755 p22 hu)
   let p24:=fun hu=>k130 hu p23
   let p25:=nn (fun hu=>k2 p0 hu p24)
   let p26:=nn (fun hu=>k637 p25 a1 hu p17 p19)
   let p27:=fun hu=>k353 hu p19
   let p28:=fun hu=>k762 hu p26 p27
   let p29:=fun hu=>k215 p4 hu
   let p30:=nn (fun hu=>k82 p28 hu p29)
   let p31:=fun hu=>k289 hu p30
   let p32:=fun hu=>k293 hu p26
   let p33:=nn (fun hu=>k30 hu p31 p32)
   let p34:=fun hu=>k150 hu p33
   let p35:=fun hu=>k182 hu p26
   let p36:=nn (fun hu=>k749 hu p35)
   let p37:=fun hu=>k148 hu p36
   let p38:=fun hu=>k33 a4 hu
   let p39:=nn (fun hu=>k529 p23 p0 hu p38)
   let p40:=fun hu=>k459 hu p39
   let p41:=nn (fun hu=>k756 p40 hu)
   let p42:=fun hu=>k367 hu p41
   let p43:=fun hu=>k179 p36 hu
   let p44:=fun hu=>k134 p25 hu
   let p45:=fun hu=>k652 p42 hu p43 p44
   k6 p34 p37 p45
  have k802:c 23 = 2 → c 5 = 2 → c 36 = 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 a2 hu
   let p1:=fun hu=>k311 a0 hu
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k160 a1 hu
   let p4:=nn (fun hu=>k569 p2 p3 hu)
   let p5:=fun hu=>k302 a0 hu
   let p6:=nn (fun hu=>k558 p4 hu p5)
   let p7:=fun hu=>k253 hu a3
   let p8:=fun hu=>k322 hu p2
   let p9:=fun hu=>k10 hu a1
   let p10:=fun hu=>k64 a2 hu
   let p11:=fun hu=>k536 hu p8 p0 p9 p10
   let p12:=nn (fun hu=>k24 p7 hu p11)
   let p13:=fun hu=>k266 p12 hu
   let p14:=fun hu=>k294 a3 hu
   let p15:=fun hu=>k794 hu a3
   let p16:=nn (fun hu=>k114 p14 p15 hu)
   let p17:=fun hu=>k458 hu p16
   let p18:=nn (fun hu=>k102 hu p13 p17)
   k202 p6 p18
  have k803:c 33 ≠ 0 → c 5 ≠ 2 → c 36 = 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 hu a2
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k590 hu p2 a1 a0
   k801 p3 a0 a2 p2 a3
  have k804:c 5 ≠ 2 → c 36 = 0 → c 23 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 a1 hu
   let p1:=nn (fun hu=>k803 hu a0 a1 a3)
   let p2:=fun hu=>k371 p1 hu
   let p3:=nn (fun hu=>k754 p2 hu)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k253 hu a3
   let p6:=fun hu=>k326 hu p1
   let p7:=nn (fun hu=>k753 hu p6)
   let p8:=fun hu=>k258 hu p7
   let p9:=nn (fun hu=>k24 p5 hu p8)
   let p10:=fun hu=>k266 p9 hu
   let p11:=fun hu=>k294 a3 hu
   let p12:=fun hu=>k794 hu a3
   let p13:=nn (fun hu=>k114 p11 p12 hu)
   let p14:=fun hu=>k458 hu p13
   let p15:=nn (fun hu=>k102 hu p10 p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=nn (fun hu=>k750 hu p16)
   let p18:=fun hu=>k220 p17 hu
   let p19:=fun hu=>k678 hu p4 p18 a2
   let p20:=nn (fun hu=>k89 p0 p19 hu)
   let p21:=fun hu=>k311 hu p20
   let p22:=fun hu=>k344 hu a1
   let p23:=fun hu=>k770 hu p21 p22
   let p24:=fun hu=>k223 p17 hu
   let p25:=fun hu=>k773 p23 hu p24
   let p26:=fun hu=>k297 a3 hu
   let p27:=fun hu=>k167 hu a1
   let p28:=nn (fun hu=>k7 p27 hu a0)
   let p29:=fun hu=>k159 p28 hu
   let p30:=nn (fun hu=>k16 hu p29 p4)
   let p31:=fun hu=>k162 p28 hu
   let p32:=fun hu=>k260 p9 hu
   let p33:=nn (fun hu=>k787 p23 hu a2 p18)
   let p34:=fun hu=>k378 hu p33
   let p35:=fun hu=>k120 hu a3
   let p36:=fun hu=>k730 p30 hu p31 p25 p4 p32 p34 p35
   let p37:=nn (fun hu=>k116 p26 p36 hu)
   let p38:=fun hu=>k450 hu p37
   let p39:=fun hu=>k724 a1 hu p25 p38 p31 p4 p0 p32 p34 p35
   let p40:=fun hu=>k460 hu p37
   k756 p39 p40
  have k805:c 26 = 2 → c 29 ≠ 1 → c 5 = 2 → c 36 = 0 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 a3 hu
   let p1:=fun hu=>k163 a2 hu
   let p2:=nn (fun hu=>k46 hu a1 p1)
   let p3:=fun hu=>k338 p2 hu
   let p4:=fun hu=>k802 hu a2 a3 a4
   let p5:=fun hu=>k344 hu a3
   let p6:=fun hu=>k770 hu p4 p5
   let p7:=fun hu=>k253 hu a4
   let p8:=fun hu=>k258 hu a0
   let p9:=nn (fun hu=>k24 p7 hu p8)
   let p10:=fun hu=>k266 p9 hu
   let p11:=fun hu=>k294 a4 hu
   let p12:=fun hu=>k794 hu a4
   let p13:=nn (fun hu=>k114 p11 p12 hu)
   let p14:=fun hu=>k458 hu p13
   let p15:=nn (fun hu=>k102 hu p10 p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=nn (fun hu=>k750 hu p16)
   let p18:=fun hu=>k223 p17 hu
   let p19:=fun hu=>k773 p6 hu p18
   let p20:=fun hu=>k226 p17 hu
   let p21:=nn (fun hu=>k77 p6 p20 hu)
   let p22:=fun hu=>k378 hu p21
   let p23:=fun hu=>k720 hu p19 a1 p22
   let p24:=nn (fun hu=>k66 p3 hu p23)
   let p25:=fun hu=>k120 hu a4
   let p26:=fun hu=>k124 hu a0
   let p27:=nn (fun hu=>k2 p25 hu p26)
   let p28:=fun hu=>k134 p27 hu
   let p29:=fun hu=>k166 a2 hu
   let p30:=fun hu=>k297 a4 hu
   let p31:=fun hu=>k335 p2 hu
   let p32:=nn (fun hu=>k58 p31 hu p22)
   let p33:=fun hu=>k380 p32 hu
   let p34:=nn (fun hu=>k117 p19 p33 hu)
   let p35:=fun hu=>k452 hu p34
   let p36:=fun hu=>k160 a2 hu
   let p37:=fun hu=>k383 a3 hu
   let p38:=fun hu=>k260 p9 hu
   let p39:=fun hu=>k724 a3 hu p19 p35 a1 p36 p37 p38 p22 p25
   let p40:=nn (fun hu=>k756 p39 hu)
   let p41:=fun hu=>k460 p40 hu
   let p42:=nn (fun hu=>k116 p30 hu p41)
   let p43:=nn (fun hu=>k729 p24 p28 p29 hu p42 p19 p38)
   let p44:=fun hu=>k353 hu p24
   let p45:=fun hu=>k762 p43 hu p44
   let p46:=nn (fun hu=>k108 p0 hu p45)
   let p47:=fun hu=>k292 hu p46
   let p48:=fun hu=>k132 p27 hu
   let p49:=fun hu=>k9 hu a2
   let p50:=fun hu=>k220 p17 hu
   let p51:=nn (fun hu=>k768 p24 p19 p42 hu p48 p38 p49 p37 p50 p25)
   let p52:=fun hu=>k209 p51 hu
   let p53:=nn (fun hu=>k732 hu p47 p52 p43 p44 p38)
   let p54:=fun hu=>k454 hu p40
   let p55:=fun hu=>k413 hu p40
   let p56:=fun hu=>k312 hu p43
   let p57:=fun hu=>k282 hu p43
   k765 p53 p54 p55 p56 p57
  have k806:c 34 ≠ 2 → c 37 = 2 → c 29 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k720 a1 hu a2 a0)
   k726 p0 a0 a3
  have k807:c 55 ≠ 0 → c 23 ≠ 2 → c 5 ≠ 1 → c 36 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k253 hu a4
   let p1:=fun hu=>k697 hu a0 a2 a3 a1
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k294 a4 hu
   let p5:=fun hu=>k794 hu a4
   let p6:=nn (fun hu=>k114 p4 p5 hu)
   let p7:=fun hu=>k458 hu p6
   k102 a0 p3 p7
  have k808:c 5 = 2 → c 36 = 0 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k802 hu a0 a1 a2
   let p1:=fun hu=>k10 hu a0
   let p2:=fun hu=>k64 a1 hu
   let p3:=nn (fun hu=>k807 hu p0 p1 p2 a2)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k750 hu p4)
   let p6:=fun hu=>k223 p5 hu
   let p7:=fun hu=>k294 a2 hu
   let p8:=fun hu=>k794 hu a2
   let p9:=nn (fun hu=>k114 p7 p8 hu)
   let p10:=fun hu=>k400 hu p9
   let p11:=nn (fun hu=>k69 hu p6 p10)
   let p12:=fun hu=>k373 hu p11
   let p13:=fun hu=>k344 hu a1
   let p14:=fun hu=>k770 hu p0 p13
   let p15:=fun hu=>k226 p5 hu
   let p16:=nn (fun hu=>k77 p14 p15 hu)
   let p17:=fun hu=>k378 hu p16
   let p18:=nn (fun hu=>k58 p12 hu p17)
   let p19:=fun hu=>k336 hu p18
   let p20:=fun hu=>k805 hu p19 a0 a1 a2
   let p21:=fun hu=>k9 hu a0
   let p22:=fun hu=>k773 p14 hu p6
   let p23:=fun hu=>k160 a0 hu
   let p24:=nn (fun hu=>k719 hu p21 p22 p19 p23 p17)
   let p25:=fun hu=>k326 hu p24
   k753 p20 p25
  have k809:c 36 = 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k808 hu a0 a1
   let p1:=nn (fun hu=>k804 p0 a0 hu a1)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k253 hu a1
   let p4:=nn (fun hu=>k803 hu p0 a0 a1)
   let p5:=fun hu=>k326 hu p4
   let p6:=nn (fun hu=>k753 hu p5)
   let p7:=fun hu=>k258 hu p6
   let p8:=nn (fun hu=>k24 p3 hu p7)
   let p9:=fun hu=>k266 p8 hu
   let p10:=fun hu=>k294 a1 hu
   let p11:=fun hu=>k794 hu a1
   let p12:=nn (fun hu=>k114 p10 p11 hu)
   let p13:=fun hu=>k458 hu p12
   let p14:=nn (fun hu=>k102 hu p9 p13)
   let p15:=fun hu=>k228 hu p14
   let p16:=nn (fun hu=>k750 hu p15)
   let p17:=fun hu=>k223 p16 hu
   let p18:=fun hu=>k773 p2 hu p17
   let p19:=fun hu=>k297 a1 hu
   let p20:=fun hu=>k167 hu a0
   let p21:=nn (fun hu=>k7 p20 hu p0)
   let p22:=fun hu=>k159 p21 hu
   let p23:=fun hu=>k371 p4 hu
   let p24:=nn (fun hu=>k754 p23 hu)
   let p25:=fun hu=>k213 hu p24
   let p26:=nn (fun hu=>k16 hu p22 p25)
   let p27:=fun hu=>k162 p21 hu
   let p28:=fun hu=>k260 p8 hu
   let p29:=fun hu=>k226 p16 hu
   let p30:=nn (fun hu=>k77 p2 p29 hu)
   let p31:=fun hu=>k378 hu p30
   let p32:=fun hu=>k120 hu a1
   let p33:=fun hu=>k730 p26 hu p27 p18 p25 p28 p31 p32
   let p34:=nn (fun hu=>k116 p19 p33 hu)
   let p35:=fun hu=>k450 hu p34
   let p36:=fun hu=>k383 a0 hu
   let p37:=fun hu=>k724 a0 hu p18 p35 p27 p25 p36 p28 p31 p32
   let p38:=fun hu=>k460 hu p34
   k756 p37 p38
  have k810:c 5 = 1 → c 55 = 0 → c 5 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a3
   let p1:=fun hu=>k162 a0 hu
   let p2:=fun hu=>k228 hu a1
   let p3:=nn (fun hu=>k750 hu p2)
   let p4:=fun hu=>k223 p3 hu
   let p5:=fun hu=>k294 a3 hu
   let p6:=fun hu=>k794 hu a3
   let p7:=nn (fun hu=>k114 p5 p6 hu)
   let p8:=fun hu=>k400 hu p7
   let p9:=nn (fun hu=>k69 hu p4 p8)
   let p10:=fun hu=>k395 p9 hu
   let p11:=fun hu=>k809 hu a3
   let p12:=fun hu=>k220 p3 hu
   let p13:=nn (fun hu=>k800 p11 p1 hu p12 a3)
   let p14:=fun hu=>k309 p13 hu
   let p15:=fun hu=>k168 a0 hu
   let p16:=nn (fun hu=>k62 p11 p15 hu)
   let p17:=fun hu=>k385 p16 hu
   let p18:=nn (fun hu=>k89 p14 hu p17)
   let p19:=fun hu=>k391 p16 hu
   let p20:=fun hu=>k103 a1 hu
   let p21:=fun hu=>k120 hu a3
   let p22:=fun hu=>k740 hu p1 p10 p18 p19 a2 p12 p20 p21
   let p23:=nn (fun hu=>k24 p0 hu p22)
   let p24:=fun hu=>k306 p13 hu
   let p25:=fun hu=>k226 p3 hu
   let p26:=nn (fun hu=>k77 p24 p25 hu)
   let p27:=fun hu=>k378 hu p26
   let p28:=fun hu=>k773 p24 hu p4
   let p29:=fun hu=>k388 p16 hu
   let p30:=nn (fun hu=>k99 p10 hu p29)
   let p31:=nn (fun hu=>k741 p27 p28 hu p30 p18 a2 p14 p12 a3)
   k260 p23 p31
  have k811:c 29 ≠ 1 → c 55 = 0 → c 5 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a3
   let p1:=fun hu=>k228 hu a1
   let p2:=nn (fun hu=>k750 hu p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k294 a3 hu
   let p5:=fun hu=>k794 hu a3
   let p6:=nn (fun hu=>k114 p4 p5 hu)
   let p7:=fun hu=>k400 hu p6
   let p8:=nn (fun hu=>k69 hu p3 p7)
   let p9:=fun hu=>k395 p8 hu
   let p10:=fun hu=>k809 hu a3
   let p11:=fun hu=>k220 p2 hu
   let p12:=nn (fun hu=>k800 p10 a0 hu p11 a3)
   let p13:=fun hu=>k309 p12 hu
   let p14:=fun hu=>k810 hu a1 a2 a3
   let p15:=nn (fun hu=>k7 hu p14 a2)
   let p16:=fun hu=>k164 p15 hu
   let p17:=fun hu=>k590 hu a0 a2 p16
   let p18:=fun hu=>k373 hu p8
   let p19:=nn (fun hu=>k659 p14 hu a0 p17 p7 p16 p18)
   let p20:=fun hu=>k385 p19 hu
   let p21:=nn (fun hu=>k89 p13 hu p20)
   let p22:=fun hu=>k391 p19 hu
   let p23:=fun hu=>k103 a1 hu
   let p24:=fun hu=>k120 hu a3
   let p25:=fun hu=>k740 hu a0 p9 p21 p22 a2 p11 p23 p24
   let p26:=nn (fun hu=>k24 p0 hu p25)
   let p27:=fun hu=>k161 p15 hu
   let p28:=nn (fun hu=>k46 p27 a0 hu)
   let p29:=fun hu=>k337 p28 hu
   let p30:=fun hu=>k306 p12 hu
   let p31:=fun hu=>k726 hu p29 p30
   let p32:=nn (fun hu=>k527 p28 p18 hu p7)
   let p33:=nn (fun hu=>k741 p29 p31 hu p32 p21 a2 p13 p11 a3)
   k260 p26 p33
  have k812:c 55 = 0 → c 5 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 a2 hu
   let p1:=fun hu=>k794 hu a2
   let p2:=nn (fun hu=>k114 p0 p1 hu)
   let p3:=fun hu=>k32 a2 hu
   let p4:=nn (fun hu=>k811 hu a0 a1 a2)
   let p5:=fun hu=>k809 hu a2
   let p6:=fun hu=>k228 hu a0
   let p7:=nn (fun hu=>k750 hu p6)
   let p8:=fun hu=>k223 p7 hu
   let p9:=fun hu=>k400 hu p2
   let p10:=nn (fun hu=>k69 hu p8 p9)
   let p11:=fun hu=>k373 hu p10
   let p12:=fun hu=>k336 p4 hu
   let p13:=nn (fun hu=>k58 p11 p12 hu)
   let p14:=fun hu=>k378 p13 hu
   let p15:=nn (fun hu=>k519 p2 p3 p4 p5 hu p14)
   let p16:=fun hu=>k226 p7 hu
   let p17:=nn (fun hu=>k77 hu p16 p14)
   k306 p15 p17
  have k813:c 30 = 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=fun hu=>k294 a1 hu
   let p2:=fun hu=>k794 hu a1
   let p3:=nn (fun hu=>k114 p1 p2 hu)
   let p4:=fun hu=>k444 hu p3
   let p5:=nn (fun hu=>k93 p0 hu p4)
   let p6:=fun hu=>k347 a0 hu
   let p7:=nn (fun hu=>k755 p6 hu)
   let p8:=fun hu=>k120 hu a1
   let p9:=fun hu=>k33 a1 hu
   let p10:=nn (fun hu=>k529 p7 p8 hu p9)
   k446 p5 p10
  have k814:c 30 = 1 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k809 hu a1
   let p1:=fun hu=>k345 a0 hu
   let p2:=nn (fun hu=>k62 p0 p1 hu)
   let p3:=fun hu=>k169 hu p2
   let p4:=fun hu=>k812 hu p3 a1
   let p5:=fun hu=>k294 a1 hu
   let p6:=fun hu=>k794 hu a1
   let p7:=nn (fun hu=>k114 p5 p6 hu)
   let p8:=fun hu=>k458 hu p7
   let p9:=nn (fun hu=>k102 p4 hu p8)
   let p10:=fun hu=>k229 hu p9
   let p11:=nn (fun hu=>k750 p10 hu)
   let p12:=fun hu=>k444 hu p7
   let p13:=nn (fun hu=>k516 a0 p12 hu p0)
   let p14:=fun hu=>k396 hu p13
   let p15:=fun hu=>k400 hu p7
   let p16:=nn (fun hu=>k69 hu p14 p15)
   k222 p11 p16
  have k815:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k813 hu a0
   let p1:=fun hu=>k814 hu a0
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k809 hu a0
   let p5:=fun hu=>k346 p2 hu
   let p6:=nn (fun hu=>k62 p4 hu p5)
   let p7:=fun hu=>k168 hu p6
   let p8:=nn (fun hu=>k807 hu p3 p7 p5 a0)
   let p9:=nn (fun hu=>k812 p8 hu a0)
   let p10:=fun hu=>k9 hu p9
   let p11:=fun hu=>k349 p2 hu
   let p12:=nn (fun hu=>k755 hu p11)
   let p13:=fun hu=>k436 p12 hu
   let p14:=fun hu=>k228 hu p8
   let p15:=nn (fun hu=>k750 hu p14)
   let p16:=fun hu=>k223 p15 hu
   let p17:=fun hu=>k294 a0 hu
   let p18:=fun hu=>k794 hu a0
   let p19:=nn (fun hu=>k114 p17 p18 hu)
   let p20:=fun hu=>k400 hu p19
   let p21:=nn (fun hu=>k69 hu p16 p20)
   let p22:=fun hu=>k373 hu p21
   let p23:=fun hu=>k770 hu p3 p0
   let p24:=fun hu=>k226 p15 hu
   let p25:=nn (fun hu=>k77 p23 p24 hu)
   let p26:=fun hu=>k378 hu p25
   let p27:=nn (fun hu=>k58 p22 hu p26)
   let p28:=fun hu=>k336 hu p27
   let p29:=fun hu=>k160 p9 hu
   let p30:=nn (fun hu=>k719 hu p10 p13 p28 p29 p26)
   let p31:=fun hu=>k384 p6 hu
   k797 p30 p26 p31 p29 p13 p4 p28 a0
  have k816:c 34 = 1 → c 5 = 2 → c 34 ≠ 2 → c 17 ≠ 0 → c 58 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k433 a5 hu
   let p1:=fun hu=>k815 hu
   let p2:=fun hu=>k128 hu a5
   let p3:=fun hu=>k9 hu a1
   let p4:=fun hu=>k336 hu a0
   let p5:=fun hu=>k160 a1 hu
   let p6:=fun hu=>k718 hu p3 p4 p5 a2
   let p7:=nn (fun hu=>k2 p2 hu p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=nn (fun hu=>k31 p1 p8 hu)
   let p10:=fun hu=>k299 p9 hu
   let p11:=nn (fun hu=>k116 p0 hu p10)
   let p12:=fun hu=>k459 hu p11
   let p13:=nn (fun hu=>k756 p12 hu)
   let p14:=fun hu=>k454 hu p13
   let p15:=fun hu=>k413 hu p13
   let p16:=fun hu=>k163 a1 hu
   let p17:=nn (fun hu=>k46 hu p4 p16)
   let p18:=fun hu=>k338 p17 hu
   let p19:=fun hu=>k436 a5 hu
   let p20:=fun hu=>k720 hu p19 p4 a2
   let p21:=nn (fun hu=>k66 p18 hu p20)
   let p22:=fun hu=>k134 p7 hu
   let p23:=fun hu=>k166 a1 hu
   let p24:=fun hu=>k255 hu p9
   let p25:=nn (fun hu=>k24 a3 hu p24)
   let p26:=fun hu=>k260 p25 hu
   let p27:=nn (fun hu=>k729 p21 p22 p23 hu p11 p19 p26)
   let p28:=fun hu=>k312 hu p27
   let p29:=fun hu=>k282 hu p27
   let p30:=fun hu=>k765 hu p14 p15 p28 p29
   let p31:=nn (fun hu=>k719 hu p3 p19 p4 p5 a2)
   let p32:=fun hu=>k210 hu p31
   let p33:=fun hu=>k132 p7 hu
   let p34:=fun hu=>k380 a0 hu
   let p35:=nn (fun hu=>k117 p19 p34 hu)
   let p36:=fun hu=>k452 hu p35
   let p37:=nn (fun hu=>k96 hu p33 p36)
   let p38:=fun hu=>k250 hu p37
   let p39:=fun hu=>k248 hu p21
   let p40:=nn (fun hu=>k23 p38 p39 hu)
   let p41:=fun hu=>k208 hu p40
   let p42:=nn (fun hu=>k15 p32 hu p41)
   let p43:=fun hu=>k209 p42 hu
   let p44:=fun hu=>k353 hu p21
   let p45:=nn (fun hu=>k732 p30 hu p43 p27 p44 p26)
   let p46:=fun hu=>k186 hu p45
   let p47:=fun hu=>k762 p27 hu p44
   let p48:=nn (fun hu=>k108 hu a4 p47)
   let p49:=fun hu=>k360 hu p48
   let p50:=nn (fun hu=>k54 p49 p44 hu)
   let p51:=fun hu=>k193 hu p50
   let p52:=nn (fun hu=>k13 hu p46 p51)
   let p53:=fun hu=>k356 p50 hu
   let p54:=nn (fun hu=>k80 p30 hu p53)
   let p55:=fun hu=>k425 p54 hu
   let p56:=nn (fun hu=>k97 hu p55 p14)
   k194 p52 p56
  have k817:c 5 = 2 → c 55 = 0 → c 58 ≠ 1 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k456 a1 hu
   let p1:=fun hu=>k53 hu a3
   let p2:=fun hu=>k305 hu a3
   let p3:=fun hu=>k770 hu p2 a4
   let p4:=fun hu=>k228 hu a1
   let p5:=nn (fun hu=>k750 hu p4)
   let p6:=fun hu=>k226 p5 hu
   let p7:=nn (fun hu=>k77 p3 p6 hu)
   let p8:=fun hu=>k378 hu p7
   let p9:=fun hu=>k265 hu a1
   let p10:=fun hu=>k349 a3 hu
   let p11:=nn (fun hu=>k755 hu p10)
   let p12:=fun hu=>k816 hu a0 p8 p9 a2 p11
   let p13:=nn (fun hu=>k58 hu p12 p8)
   let p14:=fun hu=>k335 hu p13
   let p15:=fun hu=>k163 a0 hu
   let p16:=nn (fun hu=>k46 p14 hu p15)
   let p17:=fun hu=>k128 hu p11
   let p18:=fun hu=>k784 p1 a4 p16 hu p17
   let p19:=fun hu=>k373 p13 hu
   let p20:=fun hu=>k223 p5 hu
   let p21:=nn (fun hu=>k69 p19 p20 hu)
   let p22:=fun hu=>k400 p21 hu
   k114 p0 p18 p22
  have k818:c 29 = 1 → c 55 = 0 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 a0 hu
   let p1:=fun hu=>k305 hu a2
   let p2:=fun hu=>k770 hu p1 a3
   let p3:=fun hu=>k228 hu a1
   let p4:=nn (fun hu=>k750 hu p3)
   let p5:=fun hu=>k226 p4 hu
   let p6:=nn (fun hu=>k77 p2 p5 hu)
   let p7:=fun hu=>k378 hu p6
   let p8:=nn (fun hu=>k58 hu p0 p7)
   let p9:=fun hu=>k223 p4 hu
   let p10:=fun hu=>k456 a1 hu
   let p11:=fun hu=>k53 hu a2
   let p12:=fun hu=>k349 a2 hu
   let p13:=nn (fun hu=>k755 hu p12)
   let p14:=fun hu=>k128 hu p13
   let p15:=fun hu=>k784 p11 a3 a0 hu p14
   let p16:=nn (fun hu=>k114 p10 p15 hu)
   let p17:=fun hu=>k400 hu p16
   let p18:=nn (fun hu=>k69 hu p9 p17)
   k373 p8 p18
  have k819:c 55 = 0 → c 36 = 1 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k456 a0 hu
   let p1:=fun hu=>k387 a1 hu
   let p2:=fun hu=>k168 hu a1
   let p3:=fun hu=>k390 a1 hu
   let p4:=fun hu=>k817 hu a0 p3 a2 a3
   let p5:=nn (fun hu=>k7 hu p2 p4)
   let p6:=fun hu=>k161 p5 hu
   let p7:=fun hu=>k818 hu a0 a2 a3
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=fun hu=>k343 p8 hu
   let p10:=nn (fun hu=>k99 hu p1 p9)
   let p11:=fun hu=>k439 hu p10
   let p12:=fun hu=>k352 a2 hu
   let p13:=nn (fun hu=>k93 p11 hu p12)
   let p14:=fun hu=>k443 p13 hu
   let p15:=fun hu=>k395 hu p10
   let p16:=fun hu=>k228 hu a0
   let p17:=nn (fun hu=>k750 hu p16)
   let p18:=fun hu=>k223 p17 hu
   let p19:=nn (fun hu=>k69 p15 p18 hu)
   let p20:=fun hu=>k400 p19 hu
   k114 p0 p14 p20
  have k820:c 0 ≠ 1 → c 17 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k2 a2 a0 hu)
   let p1:=fun hu=>k124 p0 hu
   let p2:=nn (fun hu=>k753 p1 hu)
   let p3:=fun hu=>k815 hu
   k674 p2 a1 p3 a0
  have k821:c 39 ≠ 1 → c 19 ≠ 1 → c 39 ≠ 0 → c 37 = 1 → c 33 ≠ 2 → c 63 = 1 → c 56 ≠ 1 → c 64 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k353 hu a3
   let p1:=nn (fun hu=>k729 a3 a6 a4 hu a5 a7 a0)
   let p2:=fun hu=>k762 p1 hu p0
   let p3:=nn (fun hu=>k552 a2 hu a1 p0 p2 a0)
   let p4:=fun hu=>k459 hu a5
   let p5:=nn (fun hu=>k756 p4 hu)
   let p6:=fun hu=>k454 hu p5
   let p7:=fun hu=>k413 hu p5
   let p8:=fun hu=>k312 hu p1
   let p9:=fun hu=>k282 hu p1
   k765 p3 p6 p7 p8 p9
  have k822:c 45 = 0 → c 44 ≠ 2 → c 9 ≠ 2 → c 58 ≠ 2 → c 43 ≠ 1 → c 39 ≠ 2 → c 19 ≠ 1 → c 31 ≠ 1 → c 52 ≠ 2 → c 40 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k312 hu a0
   let p1:=fun hu=>k282 hu a0
   let p2:=fun hu=>k765 hu a8 a9 p0 p1
   let p3:=nn (fun hu=>k80 p2 hu a1)
   let p4:=fun hu=>k425 p3 hu
   let p5:=nn (fun hu=>k97 hu p4 a8)
   let p6:=fun hu=>k194 hu p5
   let p7:=nn (fun hu=>k13 p6 hu a2)
   let p8:=fun hu=>k186 p7 hu
   let p9:=nn (fun hu=>k583 a0 a4 hu p8 p4 a5)
   let p10:=nn (fun hu=>k588 p9 hu a5)
   let p11:=fun hu=>k587 hu a6 a7 p2 p4 p8 a3 a9 a10
   let p12:=nn (fun hu=>k27 hu a6 p11)
   k237 p10 p12
  have k823:c 58 ≠ 2 → c 61 ≠ 1 → c 43 ≠ 1 → c 39 ≠ 2 → c 19 ≠ 1 → c 39 ≠ 0 → c 31 ≠ 1 → c 59 = 2 → c 56 ≠ 1 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k108 hu a9 a0)
   let p1:=fun hu=>k360 hu p0
   let p2:=fun hu=>k175 hu p0
   let p3:=fun hu=>k367 hu a7
   let p4:=nn (fun hu=>k54 p1 a6 hu)
   let p5:=fun hu=>k356 p4 hu
   let p6:=fun hu=>k193 hu p4
   let p7:=fun hu=>k454 hu a7
   let p8:=fun hu=>k413 hu a7
   let p9:=fun hu=>k822 hu p5 p6 a0 a2 a3 a4 a6 p7 p8 a8
   let p10:=fun hu=>k647 hu a1 a4 p3 a8 a0 p9 a6
   let p11:=nn (fun hu=>k97 hu p10 p7)
   let p12:=fun hu=>k194 hu p11
   let p13:=nn (fun hu=>k13 p12 hu p6)
   let p14:=fun hu=>k186 p13 hu
   let p15:=fun hu=>k727 hu a0 a4 a6 a8 p9 a7
   let p16:=nn (fun hu=>k582 p1 hu p2 p14 p15 p10 a4 a6 p8 a8)
   let p17:=nn (fun hu=>k588 p16 hu a3)
   let p18:=fun hu=>k587 hu a4 a6 p15 p10 p14 a0 p8 a8
   let p19:=nn (fun hu=>k27 hu a4 p18)
   k237 p17 p19
  have k824:c 34 ≠ 2 → c 5 = 2 → c 37 ≠ 0 → c 5 ≠ 0 → c 34 ≠ 0 → c 12 ≠ 2 → c 29 ≠ 1 → c 63 = 1 → c 56 ≠ 1 → c 51 ≠ 1 → c 58 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k436 a11 hu
   let p1:=nn (fun hu=>k719 hu a3 p0 a6 a5 a0)
   let p2:=fun hu=>k210 hu p1
   let p3:=nn (fun hu=>k58 a4 hu a0)
   let p4:=fun hu=>k380 p3 hu
   let p5:=nn (fun hu=>k117 p0 p4 hu)
   let p6:=fun hu=>k452 hu p5
   let p7:=nn (fun hu=>k96 hu a9 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k720 hu p0 a6 a0
   let p10:=nn (fun hu=>k66 a2 hu p9)
   let p11:=fun hu=>k248 hu p10
   let p12:=nn (fun hu=>k23 p8 p11 hu)
   let p13:=fun hu=>k208 hu p12
   let p14:=nn (fun hu=>k15 p2 hu p13)
   let p15:=fun hu=>k209 p14 hu
   let p16:=nn (fun hu=>k816 p3 a1 a0 hu a10 a11)
   let p17:=fun hu=>k259 p16 hu
   let p18:=fun hu=>k166 a1 hu
   let p19:=nn (fun hu=>k821 hu p15 p17 p10 p18 a7 a8 p0)
   let p20:=fun hu=>k405 p19 hu
   let p21:=fun hu=>k402 p19 hu
   let p22:=fun hu=>k75 p19 hu
   let p23:=fun hu=>k353 hu p10
   let p24:=fun hu=>k459 hu a7
   let p25:=nn (fun hu=>k756 p24 hu)
   let p26:=nn (fun hu=>k823 hu p20 p21 p22 p15 p17 p23 p25 a8 a10)
   let p27:=fun hu=>k762 hu p26 p23
   let p28:=fun hu=>k182 hu p26
   let p29:=nn (fun hu=>k749 hu p28)
   let p30:=fun hu=>k148 hu p29
   let p31:=fun hu=>k367 hu p25
   let p32:=fun hu=>k652 p31 hu p15 a8
   let p33:=nn (fun hu=>k6 hu p30 p32)
   let p34:=fun hu=>k150 p33 hu
   let p35:=fun hu=>k293 hu p26
   let p36:=nn (fun hu=>k30 p34 hu p35)
   let p37:=fun hu=>k289 p36 hu
   let p38:=fun hu=>k153 p33 hu
   let p39:=nn (fun hu=>k105 p38 a8 hu)
   let p40:=fun hu=>k429 hu p39
   k82 p27 p37 p40
  have k825:c 36 ≠ 0 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k53 hu a1
   let p1:=fun hu=>k349 a1 hu
   let p2:=nn (fun hu=>k755 hu p1)
   let p3:=fun hu=>k433 p2 hu
   let p4:=fun hu=>k815 hu
   let p5:=fun hu=>k346 a1 hu
   let p6:=nn (fun hu=>k62 a0 hu p5)
   let p7:=fun hu=>k819 hu p6 a1 a2
   let p8:=fun hu=>k168 hu p6
   let p9:=fun hu=>k305 hu a1
   let p10:=fun hu=>k697 hu p7 p8 p5 p9
   let p11:=fun hu=>k128 hu p2
   let p12:=nn (fun hu=>k820 hu p10 p11)
   let p13:=fun hu=>k121 p12 hu
   let p14:=nn (fun hu=>k31 p4 p13 hu)
   let p15:=fun hu=>k299 p14 hu
   let p16:=nn (fun hu=>k116 p3 hu p15)
   let p17:=fun hu=>k446 hu p16
   let p18:=fun hu=>k352 a1 hu
   let p19:=nn (fun hu=>k93 hu p17 p18)
   let p20:=fun hu=>k442 p19 hu
   let p21:=fun hu=>k296 p14 hu
   let p22:=nn (fun hu=>k114 p20 hu p21)
   let p23:=fun hu=>k784 p0 a2 hu p22 p11
   let p24:=fun hu=>k439 p19 hu
   let p25:=fun hu=>k387 p6 hu
   let p26:=nn (fun hu=>k99 p24 p25 hu)
   let p27:=fun hu=>k343 hu p26
   let p28:=nn (fun hu=>k46 hu p23 p27)
   let p29:=fun hu=>k161 hu p28
   let p30:=nn (fun hu=>k7 p29 p8 hu)
   let p31:=fun hu=>k338 p28 hu
   let p32:=fun hu=>k335 p28 hu
   let p33:=fun hu=>k791 a1 hu p23 a0 p17
   let p34:=fun hu=>k134 p12 hu
   let p35:=fun hu=>k132 p12 hu
   let p36:=fun hu=>k390 p6 hu
   let p37:=nn (fun hu=>k824 hu p30 p31 p29 p32 p33 p23 p16 p34 p35 p36 p2)
   let p38:=fun hu=>k770 hu p9 a2
   let p39:=fun hu=>k399 hu p22
   let p40:=fun hu=>k397 hu p26
   let p41:=nn (fun hu=>k69 hu p39 p40)
   let p42:=fun hu=>k222 hu p41
   let p43:=nn (fun hu=>k750 hu p42)
   let p44:=fun hu=>k226 p43 hu
   let p45:=nn (fun hu=>k77 p38 p44 hu)
   k378 p37 p45
  have k826:c 34 = 2 → c 38 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k378 a0 hu
   let p1:=nn (fun hu=>k77 a2 hu p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k375 a0 hu
   let p4:=nn (fun hu=>k69 hu a1 p3)
   let p5:=fun hu=>k222 hu p4
   k750 p2 p5
  have k827:c 33 ≠ 0 → c 62 = 1 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k825 hu a2 a3)
   let p1:=fun hu=>k167 hu p0
   let p2:=fun hu=>k399 hu a1
   let p3:=fun hu=>k305 hu a2
   let p4:=fun hu=>k770 hu p3 a3
   let p5:=fun hu=>k826 hu p2 p4
   let p6:=fun hu=>k53 hu a2
   let p7:=fun hu=>k349 a2 hu
   let p8:=nn (fun hu=>k755 hu p7)
   let p9:=fun hu=>k128 hu p8
   let p10:=fun hu=>k784 p6 a3 hu a1 p9
   let p11:=fun hu=>k806 p5 hu p10 p4
   let p12:=nn (fun hu=>k672 hu p1 p11 p10 a0)
   let p13:=nn (fun hu=>k717 p12 a0 hu)
   let p14:=fun hu=>k137 hu p13
   let p15:=nn (fun hu=>k747 hu p14)
   let p16:=fun hu=>k138 p15 hu
   let p17:=fun hu=>k383 p0 hu
   let p18:=fun hu=>k218 p13 hu
   let p19:=nn (fun hu=>k89 p17 hu p18)
   let p20:=fun hu=>k322 hu p19
   let p21:=nn (fun hu=>k41 p16 p20 hu)
   let p22:=fun hu=>k271 hu p21
   let p23:=nn (fun hu=>k752 hu p22)
   let p24:=fun hu=>k197 hu p23
   let p25:=nn (fun hu=>k507 p19 hu p3 p16)
   let p26:=fun hu=>k200 hu p25
   let p27:=nn (fun hu=>k14 p24 p26 hu)
   let p28:=fun hu=>k220 hu p25
   let p29:=nn (fun hu=>k750 p28 hu)
   let p30:=fun hu=>k228 p29 hu
   let p31:=fun hu=>k457 hu a1
   let p32:=nn (fun hu=>k102 p30 p31 hu)
   k204 p27 p32
  have k828:c 58 = 2 → c 45 ≠ 0 → c 4 ≠ 2 → c 56 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k749 hu p0)
   let p2:=fun hu=>k148 hu p1
   let p3:=nn (fun hu=>k6 hu p2 a2)
   let p4:=fun hu=>k150 p3 hu
   let p5:=fun hu=>k293 hu a0
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=fun hu=>k153 p3 hu
   let p9:=nn (fun hu=>k105 p8 a3 hu)
   let p10:=fun hu=>k429 hu p9
   k82 a1 p7 p10
  have k829:c 49 = 1 → c 19 ≠ 1 → c 12 ≠ 2 → c 31 ≠ 1 → c 34 ≠ 2 → c 29 ≠ 1 → c 63 = 1 → c 56 ≠ 1 → c 58 ≠ 0 → c 64 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k214 p1 hu
   let p3:=fun hu=>k459 hu a6
   let p4:=nn (fun hu=>k756 p3 hu)
   let p5:=fun hu=>k367 hu p4
   let p6:=fun hu=>k652 p5 hu a1 a7
   let p7:=fun hu=>k828 hu p2 p6 a7
   let p8:=nn (fun hu=>k108 a8 hu p7)
   let p9:=fun hu=>k292 hu p8
   let p10:=fun hu=>k727 hu p7 a1 a3 a7 p2 p4
   let p11:=nn (fun hu=>k730 p1 a6 a5 a9 a2 hu a4 a10)
   let p12:=fun hu=>k405 p11 hu
   let p13:=fun hu=>k647 hu p12 a1 p5 a7 p7 p2 a3
   let p14:=fun hu=>k243 hu a0
   let p15:=fun hu=>k413 hu p4
   let p16:=fun hu=>k75 p11 hu
   let p17:=nn (fun hu=>k585 p7 p9 p10 p13 a1 a3 hu p14 a8 p15 a7 p16)
   let p18:=fun hu=>k284 hu p17
   let p19:=nn (fun hu=>k584 hu p2 p7 p10 a1 a3 p15 a7)
   let p20:=fun hu=>k279 hu p19
   k648 p18 p20 p15 a7 p2
  have k830:c 58 = 1 → c 15 ≠ 2 → c 19 ≠ 1 → c 37 = 1 → c 33 ≠ 2 → c 63 = 1 → c 56 ≠ 1 → c 64 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=fun hu=>k353 hu a3
   let p2:=fun hu=>k459 hu a5
   let p3:=nn (fun hu=>k756 p2 hu)
   let p4:=fun hu=>k181 hu a0
   let p5:=nn (fun hu=>k749 p4 hu)
   let p6:=fun hu=>k180 p5 hu
   let p7:=nn (fun hu=>k27 hu a2 p6)
   let p8:=fun hu=>k237 hu p7
   let p9:=nn (fun hu=>k21 p8 hu a1)
   let p10:=fun hu=>k239 p9 hu
   let p11:=nn (fun hu=>k728 p0 a2 p1 a6 hu p3 p10)
   let p12:=fun hu=>k635 hu a6 p0
   k767 a2 p11 p10 p12 a0
  have k831:c 0 = 1 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k825 hu a1 a2)
   let p1:=fun hu=>k389 p0 hu
   let p2:=fun hu=>k383 p0 hu
   let p3:=fun hu=>k349 a1 hu
   let p4:=nn (fun hu=>k755 hu p3)
   let p5:=fun hu=>k433 p4 hu
   let p6:=fun hu=>k815 hu
   let p7:=fun hu=>k121 a0 hu
   let p8:=nn (fun hu=>k31 p6 p7 hu)
   let p9:=fun hu=>k299 p8 hu
   let p10:=nn (fun hu=>k116 p5 hu p9)
   let p11:=fun hu=>k446 hu p10
   let p12:=fun hu=>k352 a1 hu
   let p13:=nn (fun hu=>k93 hu p11 p12)
   let p14:=fun hu=>k442 p13 hu
   let p15:=fun hu=>k296 p8 hu
   let p16:=nn (fun hu=>k114 p14 hu p15)
   let p17:=nn (fun hu=>k827 hu p16 a1 a2)
   let p18:=fun hu=>k210 hu p17
   let p19:=fun hu=>k132 a0 hu
   let p20:=fun hu=>k436 p4 hu
   let p21:=fun hu=>k368 p17 hu
   let p22:=fun hu=>k53 hu a1
   let p23:=fun hu=>k3 hu a0
   let p24:=fun hu=>k784 p22 a2 hu p16 p23
   let p25:=fun hu=>k399 hu p16
   let p26:=fun hu=>k305 hu a1
   let p27:=fun hu=>k770 hu p26 a2
   let p28:=fun hu=>k826 hu p25 p27
   let p29:=fun hu=>k720 hu p20 p24 p28
   let p30:=nn (fun hu=>k66 p21 hu p29)
   let p31:=fun hu=>k393 p30 hu
   let p32:=nn (fun hu=>k117 p20 p31 hu)
   let p33:=fun hu=>k452 hu p32
   let p34:=nn (fun hu=>k96 hu p19 p33)
   let p35:=fun hu=>k250 hu p34
   let p36:=fun hu=>k248 hu p30
   let p37:=nn (fun hu=>k23 p35 p36 hu)
   let p38:=fun hu=>k208 hu p37
   let p39:=nn (fun hu=>k15 p18 hu p38)
   let p40:=fun hu=>k209 p39 hu
   let p41:=fun hu=>k371 p17 hu
   let p42:=nn (fun hu=>k754 p41 hu)
   let p43:=fun hu=>k213 hu p42
   let p44:=fun hu=>k353 hu p30
   let p45:=fun hu=>k134 a0 hu
   let p46:=fun hu=>k829 hu p40 p43 p44 p28 p24 p10 p45 p1 p20 p23
   let p47:=nn (fun hu=>k89 p2 p46 hu)
   let p48:=fun hu=>k244 hu p47
   let p49:=fun hu=>k57 p17 hu
   let p50:=fun hu=>k830 hu p48 p40 p30 p49 p10 p45 p20
   let p51:=nn (fun hu=>k108 p1 p50 hu)
   let p52:=fun hu=>k762 hu p51 p44
   let p53:=fun hu=>k459 hu p10
   let p54:=nn (fun hu=>k756 p53 hu)
   let p55:=fun hu=>k367 hu p54
   let p56:=fun hu=>k652 p55 hu p40 p45
   k828 p51 p52 p56 p45
  have k832:c 56 ≠ 1 → c 59 = 1 → c 56 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k105 hu a0 a2)
   let p1:=fun hu=>k427 hu p0
   let p2:=fun hu=>k363 hu p0
   let p3:=fun hu=>k366 hu a1
   let p4:=nn (fun hu=>k55 p2 p3 hu)
   let p5:=fun hu=>k145 hu p4
   let p6:=nn (fun hu=>k748 hu p5)
   let p7:=fun hu=>k142 p6 hu
   let p8:=fun hu=>k487 hu a1
   let p9:=fun hu=>k722 hu p1 p8
   let p10:=fun hu=>k410 hu p0
   let p11:=fun hu=>k412 hu a1
   let p12:=nn (fun hu=>k76 p10 p11 hu)
   let p13:=fun hu=>k278 hu p12
   let p14:=nn (fun hu=>k29 hu p9 p13)
   let p15:=fun hu=>k285 p14 hu
   let p16:=nn (fun hu=>k113 p15 hu p8)
   let p17:=fun hu=>k405 hu p16
   let p18:=nn (fun hu=>k723 p1 p7 hu a0 a1 p17)
   let p19:=fun hu=>k355 p18 hu
   let p20:=fun hu=>k409 p12 hu
   let p21:=nn (fun hu=>k80 hu p19 p20)
   let p22:=fun hu=>k424 p21 hu
   let p23:=fun hu=>k453 hu a1
   let p24:=fun hu=>k502 hu a1
   let p25:=nn (fun hu=>k635 p12 a0 hu)
   let p26:=nn (fun hu=>k828 p25 p1 hu a0)
   let p27:=fun hu=>k152 p26 hu
   let p28:=nn (fun hu=>k30 hu p24 p27)
   let p29:=fun hu=>k185 hu p28
   let p30:=fun hu=>k192 hu p18
   let p31:=nn (fun hu=>k13 p29 p30 hu)
   let p32:=fun hu=>k196 p31 hu
   k97 p22 p23 p32
  have k833:c 45 ≠ 0 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k825 hu a1 a2)
   let p1:=fun hu=>k167 hu p0
   let p2:=fun hu=>k349 a1 hu
   let p3:=nn (fun hu=>k755 hu p2)
   let p4:=fun hu=>k128 hu p3
   let p5:=fun hu=>k831 hu a1 a2
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k124 p6 hu
   let p8:=nn (fun hu=>k753 p7 hu)
   let p9:=fun hu=>k326 p8 hu
   let p10:=fun hu=>k433 p3 hu
   let p11:=fun hu=>k815 hu
   let p12:=fun hu=>k122 p6 hu
   let p13:=nn (fun hu=>k31 p11 hu p12)
   let p14:=fun hu=>k298 p13 hu
   let p15:=nn (fun hu=>k116 p10 p14 hu)
   let p16:=fun hu=>k460 hu p15
   let p17:=nn (fun hu=>k756 hu p16)
   let p18:=fun hu=>k135 p6 hu
   let p19:=nn (fun hu=>k832 hu p17 p18)
   let p20:=fun hu=>k428 hu p19
   let p21:=nn (fun hu=>k82 a0 p20 hu)
   let p22:=fun hu=>k215 hu p21
   let p23:=fun hu=>k717 hu p9 p22
   let p24:=nn (fun hu=>k7 p1 p23 hu)
   let p25:=nn (fun hu=>k820 p5 hu p4)
   let p26:=fun hu=>k346 a1 hu
   let p27:=fun hu=>k305 hu a1
   let p28:=nn (fun hu=>k697 p25 hu p23 p26 p27)
   let p29:=fun hu=>k154 hu p19
   let p30:=fun hu=>k502 hu p17
   let p31:=nn (fun hu=>k480 p29 p30 p18 a0 hu)
   let p32:=fun hu=>k110 hu p31
   k817 p24 p28 p32 a1 a2
  have k834:c 12 ≠ 2 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k831 hu a1 a2
   let p1:=fun hu=>k349 a1 hu
   let p2:=nn (fun hu=>k755 hu p1)
   let p3:=fun hu=>k128 hu p2
   let p4:=nn (fun hu=>k820 p0 hu p3)
   let p5:=nn (fun hu=>k833 hu a1 a2)
   let p6:=fun hu=>k214 hu p5
   let p7:=nn (fun hu=>k16 p6 hu a0)
   let p8:=fun hu=>k159 hu p7
   let p9:=fun hu=>k346 a1 hu
   let p10:=fun hu=>k305 hu a1
   let p11:=nn (fun hu=>k697 p4 hu p8 p9 p10)
   let p12:=fun hu=>k228 hu p11
   let p13:=nn (fun hu=>k750 hu p12)
   let p14:=nn (fun hu=>k2 p3 p0 hu)
   let p15:=nn (fun hu=>k825 hu a1 a2)
   let p16:=fun hu=>k167 hu p15
   let p17:=fun hu=>k818 hu p11 a1 a2
   let p18:=nn (fun hu=>k718 p14 p16 p17 a0 hu)
   let p19:=fun hu=>k770 hu p10 a2
   let p20:=nn (fun hu=>k826 p18 hu p19)
   k223 p13 p20
  have k835:c 34 = 2 → c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k825 hu a1 a2)
   let p1:=fun hu=>k167 hu p0
   let p2:=nn (fun hu=>k834 hu a1 a2)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k7 p1 hu p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k381 a0 hu
   let p7:=fun hu=>k386 p0 hu
   let p8:=fun hu=>k375 a0 hu
   let p9:=fun hu=>k591 hu p5 p6 p7 p8
   let p10:=fun hu=>k349 a1 hu
   let p11:=nn (fun hu=>k755 hu p10)
   let p12:=fun hu=>k436 p11 hu
   let p13:=nn (fun hu=>k117 p12 hu p6)
   let p14:=fun hu=>k393 hu p13
   let p15:=fun hu=>k213 p2 hu
   let p16:=nn (fun hu=>k754 hu p15)
   let p17:=fun hu=>k371 hu p16
   let p18:=fun hu=>k590 hu p5 p3 p17
   k66 p9 p14 p18
  have k836:c 53 ≠ 2 → c 38 ≠ 0 → c 62 ≠ 1 → c 36 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k386 a3 hu
   let p1:=nn (fun hu=>k99 p0 hu a0)
   let p2:=fun hu=>k396 hu p1
   let p3:=nn (fun hu=>k69 a1 p2 hu)
   let p4:=nn (fun hu=>k675 a3 hu a0 a4)
   let p5:=fun hu=>k442 p4 hu
   let p6:=nn (fun hu=>k114 p5 a2 hu)
   k400 p3 p6
  have k837:c 30 = 2 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k825 hu a0 a1)
   let p1:=fun hu=>k167 hu p0
   let p2:=nn (fun hu=>k834 hu a0 a1)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k7 p1 hu p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k386 p0 hu
   let p7:=fun hu=>k383 p0 hu
   let p8:=fun hu=>k218 p2 hu
   let p9:=nn (fun hu=>k89 p7 hu p8)
   let p10:=fun hu=>k305 hu a0
   let p11:=fun hu=>k137 hu p2
   let p12:=nn (fun hu=>k747 hu p11)
   let p13:=fun hu=>k138 p12 hu
   let p14:=nn (fun hu=>k507 p9 hu p10 p13)
   let p15:=fun hu=>k220 hu p14
   let p16:=nn (fun hu=>k750 p15 hu)
   let p17:=fun hu=>k222 p16 hu
   let p18:=fun hu=>k213 p2 hu
   let p19:=nn (fun hu=>k754 hu p18)
   let p20:=fun hu=>k371 hu p19
   let p21:=fun hu=>k827 p20 hu a0 a1
   let p22:=fun hu=>k53 hu a0
   let p23:=nn (fun hu=>k836 hu p17 p21 p0 p22)
   let p24:=fun hu=>k397 hu p23
   let p25:=fun hu=>k511 hu p5 p6 p24
   let p26:=fun hu=>k835 hu a0 a1
   let p27:=nn (fun hu=>k58 p25 hu p26)
   let p28:=nn (fun hu=>k69 p17 hu p24)
   k374 p27 p28
  have k838:c 38 = 1 → c 38 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k815 hu
   let p1:=fun hu=>k837 hu a3
   let p2:=nn (fun hu=>k50 a3 hu p1)
   let p3:=fun hu=>k351 p2 hu
   let p4:=fun hu=>k596 hu p3 a2 a1
   let p5:=fun hu=>k399 a0 hu
   let p6:=nn (fun hu=>k114 p4 p5 hu)
   let p7:=fun hu=>k296 hu p6
   let p8:=nn (fun hu=>k31 p0 hu p7)
   let p9:=fun hu=>k121 hu p8
   let p10:=fun hu=>k396 a0 hu
   let p11:=nn (fun hu=>k99 a2 p10 hu)
   let p12:=fun hu=>k441 hu p11
   let p13:=nn (fun hu=>k93 hu p3 p12)
   let p14:=fun hu=>k445 p13 hu
   let p15:=fun hu=>k298 p8 hu
   let p16:=nn (fun hu=>k116 p14 p15 hu)
   let p17:=fun hu=>k435 hu p16
   let p18:=nn (fun hu=>k755 hu p17)
   let p19:=fun hu=>k128 hu p18
   let p20:=nn (fun hu=>k820 p9 hu p19)
   let p21:=fun hu=>k223 hu a0
   let p22:=nn (fun hu=>k750 p21 hu)
   let p23:=fun hu=>k269 p20 hu
   let p24:=nn (fun hu=>k757 hu p23)
   let p25:=fun hu=>k205 hu p24
   let p26:=fun hu=>k458 hu p6
   let p27:=nn (fun hu=>k513 p22 hu p25 p26)
   let p28:=fun hu=>k319 hu p27
   let p29:=nn (fun hu=>k516 p2 p12 p10 hu)
   let p30:=fun hu=>k383 p29 hu
   let p31:=fun hu=>k388 hu p11
   let p32:=nn (fun hu=>k536 p20 p28 p30 hu p31)
   let p33:=fun hu=>k162 p32 hu
   let p34:=fun hu=>k44 p27 hu
   let p35:=nn (fun hu=>k598 p2 hu p25 p31 p34)
   let p36:=fun hu=>k167 hu p29
   let p37:=fun hu=>k324 hu p24
   let p38:=fun hu=>k264 p20 hu
   let p39:=nn (fun hu=>k754 hu p38)
   let p40:=fun hu=>k212 hu p39
   let p41:=fun hu=>k512 p35 a2 a3 p36 p37 p40 a1 hu
   let p42:=fun hu=>k591 hu p33 p41 a2 a1
   let p43:=fun hu=>k10 p32 hu
   let p44:=nn (fun hu=>k2 p19 p9 hu)
   let p45:=fun hu=>k124 p44 hu
   let p46:=nn (fun hu=>k753 p45 hu)
   let p47:=fun hu=>k326 p46 hu
   let p48:=fun hu=>k590 hu p33 p43 p47
   let p49:=nn (fun hu=>k66 p42 hu p48)
   let p50:=fun hu=>k436 p18 hu
   let p51:=nn (fun hu=>k117 p50 hu p41)
   k393 p49 p51
  have k839:c 62 = 2 → c 38 ≠ 1 → c 38 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k837 hu a3
   let p1:=nn (fun hu=>k50 a3 hu p0)
   let p2:=fun hu=>k304 hu p1
   let p3:=nn (fun hu=>k69 hu a1 a2)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k750 hu p4)
   let p6:=fun hu=>k229 p5 hu
   let p7:=fun hu=>k680 a0 hu p6
   let p8:=fun hu=>k815 hu
   let p9:=fun hu=>k296 hu a0
   let p10:=nn (fun hu=>k31 p8 hu p9)
   let p11:=fun hu=>k121 hu p10
   let p12:=nn (fun hu=>k2 p7 p11 hu)
   let p13:=fun hu=>k130 p12 hu
   let p14:=fun hu=>k510 hu p2 a3 p13
   let p15:=fun hu=>k220 p5 hu
   let p16:=fun hu=>k775 hu p14 p15
   let p17:=nn (fun hu=>k35 hu p2 p16)
   let p18:=fun hu=>k309 p17 hu
   let p19:=nn (fun hu=>k820 p11 hu p7)
   let p20:=fun hu=>k269 p19 hu
   let p21:=nn (fun hu=>k757 hu p20)
   let p22:=fun hu=>k324 hu p21
   let p23:=fun hu=>k507 hu p15 p16 p22
   let p24:=nn (fun hu=>k89 p18 p23 hu)
   let p25:=fun hu=>k385 hu p24
   let p26:=fun hu=>k373 hu p3
   let p27:=fun hu=>k826 hu a1 p14
   let p28:=nn (fun hu=>k58 p26 hu p27)
   let p29:=fun hu=>k336 hu p28
   let p30:=fun hu=>k380 p28 hu
   let p31:=fun hu=>k706 hu p12 p30
   let p32:=fun hu=>k124 p12 hu
   let p33:=nn (fun hu=>k753 p32 hu)
   let p34:=fun hu=>k326 p33 hu
   let p35:=nn (fun hu=>k659 hu p25 p29 p31 a2 p34 p26)
   let p36:=fun hu=>k218 hu p24
   k717 p35 p34 p36
  have k840:c 5 = 1 → c 33 ≠ 0 → c 47 ≠ 2 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k717 a0 a1 hu)
   let p1:=fun hu=>k137 hu p0
   let p2:=nn (fun hu=>k747 hu p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=nn (fun hu=>k755 hu a2)
   let p5:=fun hu=>k436 p4 hu
   let p6:=fun hu=>k8 hu a0
   let p7:=fun hu=>k837 hu a5
   let p8:=nn (fun hu=>k50 a5 hu p7)
   let p9:=fun hu=>k304 hu p8
   let p10:=fun hu=>k414 hu p4
   let p11:=fun hu=>k775 hu p10 a3
   let p12:=nn (fun hu=>k35 hu p9 p11)
   let p13:=fun hu=>k309 p12 hu
   k782 p0 p3 a1 p5 a4 a5 p6 p13 a3
  have k841:c 33 ≠ 0 → c 47 ≠ 2 → c 29 ≠ 1 → c 38 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k755 hu a1)
   let p1:=fun hu=>k414 hu p0
   let p2:=fun hu=>k838 hu a3 a4 a5
   let p3:=nn (fun hu=>k69 hu p2 a3)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k750 hu p4)
   let p6:=fun hu=>k226 p5 hu
   let p7:=nn (fun hu=>k77 p1 p6 hu)
   let p8:=fun hu=>k220 p5 hu
   let p9:=fun hu=>k840 hu a0 a1 p8 a4 a5
   let p10:=fun hu=>k436 p0 hu
   let p11:=fun hu=>k826 hu p2 p1
   let p12:=fun hu=>k720 hu p10 a2 p11
   let p13:=fun hu=>k511 hu a2 a4 a3
   let p14:=nn (fun hu=>k659 p9 hu a2 p12 a3 a0 p13)
   let p15:=fun hu=>k64 hu p14
   let p16:=fun hu=>k837 hu a5
   let p17:=nn (fun hu=>k50 a5 hu p16)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k775 hu p1 p8
   let p20:=nn (fun hu=>k35 hu p18 p19)
   let p21:=fun hu=>k309 p20 hu
   let p22:=nn (fun hu=>k672 p9 hu p12 a2 a0)
   let p23:=fun hu=>k158 p22 hu
   let p24:=nn (fun hu=>k58 p13 hu p11)
   let p25:=fun hu=>k380 p24 hu
   let p26:=nn (fun hu=>k117 p10 p25 hu)
   let p27:=nn (fun hu=>k508 p7 p4 p15 a0 hu p21 p23 a3 p26)
   let p28:=fun hu=>k138 hu p27
   let p29:=nn (fun hu=>k747 p28 hu)
   let p30:=fun hu=>k385 p14 hu
   let p31:=nn (fun hu=>k89 p21 hu p30)
   let p32:=fun hu=>k217 hu p31
   let p33:=nn (fun hu=>k16 p23 p32 hu)
   k137 p29 p33
  have k842:c 58 = 1 → c 19 ≠ 1 → c 12 ≠ 2 → c 37 = 1 → c 33 ≠ 2 → c 49 ≠ 0 → c 56 ≠ 1 → c 63 = 1 → c 34 ≠ 2 → c 64 ≠ 0 → c 0 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k830 a0 hu a1 a3 a4 a7 a6 a9)
   let p1:=fun hu=>k353 hu a3
   let p2:=fun hu=>k109 hu a0
   let p3:=fun hu=>k829 hu a1 a2 p1 a8 a11 a7 a6 p2 a9 a10
   let p4:=nn (fun hu=>k89 a5 p3 hu)
   k244 p0 p4
  have k843:c 47 ≠ 2 → c 29 ≠ 1 → c 38 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k841 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k164 hu p0
   let p2:=fun hu=>k838 hu a2 a3 a4
   let p3:=nn (fun hu=>k755 hu a0)
   let p4:=fun hu=>k414 hu p3
   let p5:=fun hu=>k826 hu p2 p4
   let p6:=fun hu=>k368 p0 hu
   let p7:=fun hu=>k511 hu a1 a3 a2
   let p8:=fun hu=>k371 p0 hu
   let p9:=nn (fun hu=>k754 p8 hu)
   let p10:=fun hu=>k213 hu p9
   let p11:=fun hu=>k433 p3 hu
   let p12:=fun hu=>k815 hu
   let p13:=nn (fun hu=>k69 hu p2 a2)
   let p14:=fun hu=>k398 p13 hu
   let p15:=fun hu=>k839 hu p2 a2 a4
   let p16:=nn (fun hu=>k114 p14 hu p15)
   let p17:=fun hu=>k295 hu p16
   let p18:=nn (fun hu=>k31 p12 p17 hu)
   let p19:=fun hu=>k299 p18 hu
   let p20:=nn (fun hu=>k116 p11 hu p19)
   let p21:=fun hu=>k326 hu p0
   let p22:=nn (fun hu=>k753 hu p21)
   let p23:=fun hu=>k258 hu p22
   let p24:=fun hu=>k128 hu p3
   let p25:=nn (fun hu=>k820 hu p23 p24)
   let p26:=fun hu=>k134 p25 hu
   let p27:=fun hu=>k132 p25 hu
   let p28:=fun hu=>k210 hu p0
   let p29:=fun hu=>k436 p3 hu
   let p30:=nn (fun hu=>k58 p7 hu p5)
   let p31:=fun hu=>k380 p30 hu
   let p32:=nn (fun hu=>k117 p29 p31 hu)
   let p33:=fun hu=>k452 hu p32
   let p34:=nn (fun hu=>k96 hu p27 p33)
   let p35:=fun hu=>k250 hu p34
   let p36:=fun hu=>k720 hu p29 a1 p5
   let p37:=nn (fun hu=>k66 p6 hu p36)
   let p38:=fun hu=>k248 hu p37
   let p39:=nn (fun hu=>k23 p35 p38 hu)
   let p40:=fun hu=>k208 hu p39
   let p41:=nn (fun hu=>k15 p28 hu p40)
   let p42:=fun hu=>k209 p41 hu
   let p43:=fun hu=>k57 p0 hu
   let p44:=fun hu=>k837 hu a4
   let p45:=nn (fun hu=>k50 a4 hu p44)
   let p46:=fun hu=>k304 hu p45
   let p47:=fun hu=>k222 hu p13
   let p48:=nn (fun hu=>k750 hu p47)
   let p49:=fun hu=>k220 p48 hu
   let p50:=fun hu=>k775 hu p4 p49
   let p51:=nn (fun hu=>k35 hu p46 p50)
   let p52:=fun hu=>k309 p51 hu
   let p53:=fun hu=>k842 hu p42 p10 p37 p43 p52 p26 p20 p5 p29 p24 a1
   let p54:=fun hu=>k824 p5 hu p6 p1 p7 p10 a1 p20 p26 p27 p53 p3
   let p55:=nn (fun hu=>k7 p1 hu p54)
   let p56:=fun hu=>k159 p55 hu
   let p57:=nn (fun hu=>k16 hu p56 p10)
   let p58:=fun hu=>k214 p57 hu
   let p59:=fun hu=>k459 hu p20
   let p60:=nn (fun hu=>k756 p59 hu)
   let p61:=fun hu=>k367 hu p60
   let p62:=fun hu=>k652 p61 hu p42 p26
   let p63:=fun hu=>k828 hu p58 p62 p26
   let p64:=nn (fun hu=>k729 p37 p26 p43 p58 p20 p29 hu)
   let p65:=fun hu=>k405 p64 hu
   let p66:=fun hu=>k402 p64 hu
   let p67:=fun hu=>k75 p64 hu
   let p68:=fun hu=>k73 hu p64
   let p69:=fun hu=>k353 hu p37
   k823 p63 p65 p66 p67 p42 p68 p69 p60 p26 p53
  have k844:c 33 = 0 → c 27 ≠ 2 → c 23 ≠ 0 → c 27 ≠ 1 → c 30 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k371 a0 hu
   let p1:=nn (fun hu=>k754 p0 hu)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k43 hu a3 a1)
   let p4:=fun hu=>k318 hu p3
   let p5:=fun hu=>k569 hu p2 p4
   let p6:=fun hu=>k199 hu p3
   let p7:=nn (fun hu=>k598 a4 p5 p6 hu a1)
   let p8:=fun hu=>k164 hu a0
   k681 p7 p5 p2 p8
  have k845:c 36 = 2 → c 33 ≠ 0 → c 37 ≠ 0 → c 64 ≠ 2 → c 29 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 a0 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=fun hu=>k743 a1 hu a2 a3 a4 p0 p1
   let p3:=nn (fun hu=>k820 p2 a5 hu)
   let p4:=fun hu=>k123 p3 hu
   let p5:=nn (fun hu=>k753 hu p4)
   let p6:=fun hu=>k590 hu a4 p1 a1
   let p7:=nn (fun hu=>k66 a2 hu p6)
   let p8:=fun hu=>k369 hu p7
   let p9:=nn (fun hu=>k56 a1 p8 hu)
   k327 p5 p9
  have k846:c 29 ≠ 1 → c 38 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k838 hu a1 a2 a3
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=fun hu=>k222 hu p1
   let p3:=nn (fun hu=>k750 hu p2)
   let p4:=fun hu=>k226 p3 hu
   let p5:=nn (fun hu=>k843 hu a0 a1 a2 a3)
   let p6:=fun hu=>k416 hu p5
   let p7:=nn (fun hu=>k77 hu p4 p6)
   let p8:=nn (fun hu=>k770 p7 hu a3)
   let p9:=fun hu=>k302 p8 hu
   let p10:=fun hu=>k306 hu p7
   let p11:=fun hu=>k220 p3 hu
   let p12:=fun hu=>k837 hu a3
   let p13:=nn (fun hu=>k50 a3 hu p12)
   let p14:=fun hu=>k844 hu p9 p10 p11 p13
   let p15:=fun hu=>k438 p5 hu
   let p16:=fun hu=>k591 hu a0 p15 a2 a1
   let p17:=fun hu=>k815 hu
   let p18:=fun hu=>k398 p1 hu
   let p19:=fun hu=>k839 hu p0 a1 a3
   let p20:=nn (fun hu=>k114 p18 hu p19)
   let p21:=fun hu=>k295 hu p20
   let p22:=nn (fun hu=>k31 p17 p21 hu)
   let p23:=fun hu=>k255 hu p22
   let p24:=fun hu=>k845 hu p14 p16 p15 a0 p23
   let p25:=nn (fun hu=>k43 hu p11 p9)
   let p26:=fun hu=>k199 hu p25
   let p27:=nn (fun hu=>k598 p13 hu p26 p24 p9)
   let p28:=nn (fun hu=>k678 p27 hu p11 p10)
   let p29:=fun hu=>k160 hu p28
   let p30:=fun hu=>k590 hu a0 p29 p14
   let p31:=fun hu=>k511 hu a0 a2 a1
   let p32:=nn (fun hu=>k659 hu p24 a0 p30 a1 p14 p31)
   let p33:=fun hu=>k165 p32 hu
   let p34:=nn (fun hu=>k56 p14 p33 hu)
   let p35:=fun hu=>k327 hu p34
   let p36:=nn (fun hu=>k753 p35 hu)
   let p37:=nn (fun hu=>k674 p36 p23 p17 hu)
   let p38:=nn (fun hu=>k743 p14 p37 p16 p15 a0 hu p29)
   let p39:=nn (fun hu=>k66 p16 hu p30)
   let p40:=fun hu=>k353 hu p39
   let p41:=fun hu=>k762 hu p38 p40
   let p42:=fun hu=>k134 p37 hu
   let p43:=nn (fun hu=>k828 p38 p41 hu p42)
   let p44:=fun hu=>k182 hu p38
   let p45:=nn (fun hu=>k749 hu p44)
   let p46:=fun hu=>k179 p45 hu
   let p47:=nn (fun hu=>k652 hu p43 p46 p42)
   let p48:=fun hu=>k213 p28 hu
   let p49:=nn (fun hu=>k754 hu p48)
   let p50:=fun hu=>k262 hu p49
   let p51:=nn (fun hu=>k24 p50 hu p23)
   let p52:=fun hu=>k260 p51 hu
   let p53:=fun hu=>k723 p41 p46 p40 p42 hu p52
   let p54:=nn (fun hu=>k756 p53 hu)
   k367 p47 p54
  have k847:c 38 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k837 hu a2
   let p1:=nn (fun hu=>k50 a2 hu p0)
   let p2:=nn (fun hu=>k846 hu a0 a1 a2)
   let p3:=fun hu=>k342 p2 hu
   let p4:=nn (fun hu=>k99 a1 p3 hu)
   let p5:=fun hu=>k441 hu p4
   let p6:=nn (fun hu=>k516 p1 p5 p3 hu)
   let p7:=fun hu=>k383 p6 hu
   let p8:=fun hu=>k167 hu p6
   let p9:=fun hu=>k162 hu p2
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k160 p10 hu
   let p12:=fun hu=>k838 hu a0 a1 a2
   let p13:=nn (fun hu=>k69 hu p12 a0)
   let p14:=fun hu=>k222 hu p13
   let p15:=nn (fun hu=>k750 hu p14)
   let p16:=fun hu=>k220 p15 hu
   let p17:=fun hu=>k373 hu p13
   let p18:=fun hu=>k336 p2 hu
   let p19:=nn (fun hu=>k58 p17 p18 hu)
   let p20:=nn (fun hu=>k826 p19 p12 hu)
   let p21:=fun hu=>k306 hu p20
   let p22:=fun hu=>k678 hu p11 p16 p21
   let p23:=nn (fun hu=>k770 p20 hu a2)
   let p24:=fun hu=>k311 p23 hu
   k89 p7 p22 p24
  have k848:c 27 ≠ 2 → c 5 ≠ 0 → c 49 = 1 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k43 hu a3 a0)
   let p1:=fun hu=>k300 hu p0
   let p2:=fun hu=>k837 hu a5
   let p3:=nn (fun hu=>k50 a5 hu p2)
   let p4:=fun hu=>k844 hu a0 p1 a3 p3
   let p5:=fun hu=>k318 hu p0
   let p6:=nn (fun hu=>k569 a2 hu p5)
   let p7:=fun hu=>k160 hu p6
   let p8:=nn (fun hu=>k7 a1 hu p7)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k56 p4 p9 hu)
   let p11:=fun hu=>k327 hu p10
   let p12:=nn (fun hu=>k753 p11 hu)
   let p13:=fun hu=>k123 hu p12
   let p14:=nn (fun hu=>k507 a2 a3 hu p5)
   let p15:=nn (fun hu=>k775 p14 hu a3)
   let p16:=fun hu=>k310 hu a2
   let p17:=nn (fun hu=>k510 p15 p16 a5 hu)
   let p18:=fun hu=>k130 hu p17
   let p19:=nn (fun hu=>k2 p13 hu p18)
   let p20:=fun hu=>k438 p17 hu
   let p21:=fun hu=>k90 hu a2
   let p22:=nn (fun hu=>k782 p6 p5 p4 hu a4 a5 a1 p21 a3)
   let p23:=fun hu=>k392 hu p22
   let p24:=fun hu=>k162 p8 hu
   let p25:=fun hu=>k590 hu p24 p7 p4
   let p26:=nn (fun hu=>k66 p23 hu p25)
   let p27:=nn (fun hu=>k637 p19 p4 hu p20 p26)
   let p28:=fun hu=>k353 hu p26
   let p29:=fun hu=>k762 hu p27 p28
   let p30:=fun hu=>k134 p19 hu
   let p31:=nn (fun hu=>k828 p27 p29 hu p30)
   let p32:=fun hu=>k149 p31 hu
   let p33:=nn (fun hu=>k749 hu p32)
   let p34:=fun hu=>k179 p33 hu
   let p35:=nn (fun hu=>k652 hu p31 p34 p30)
   let p36:=fun hu=>k155 p31 hu
   let p37:=fun hu=>k832 p30 hu p36
   let p38:=nn (fun hu=>k756 p37 hu)
   k367 p35 p38
  have k849:c 36 = 0 → c 49 = 1 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k848 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k302 hu p1
   let p3:=fun hu=>k770 hu p2 a4
   let p4:=nn (fun hu=>k847 hu a3 a4)
   let p5:=fun hu=>k71 hu p4
   let p6:=fun hu=>k773 p3 hu p5
   let p7:=fun hu=>k397 p4 hu
   let p8:=nn (fun hu=>k99 a3 hu p7)
   let p9:=fun hu=>k342 hu p8
   let p10:=nn (fun hu=>k507 a1 a2 p2 hu)
   let p11:=fun hu=>k138 hu p10
   let p12:=nn (fun hu=>k747 p11 hu)
   let p13:=fun hu=>k137 p12 hu
   let p14:=fun hu=>k375 hu p4
   let p15:=nn (fun hu=>k719 hu p0 p6 p9 p13 p14)
   let p16:=fun hu=>k210 hu p15
   let p17:=fun hu=>k324 p10 hu
   let p18:=nn (fun hu=>k757 p17 hu)
   let p19:=fun hu=>k269 hu p18
   let p20:=fun hu=>k368 p15 hu
   let p21:=fun hu=>k720 hu p6 p9 p14
   let p22:=nn (fun hu=>k66 p20 hu p21)
   let p23:=fun hu=>k393 p22 hu
   let p24:=nn (fun hu=>k117 p6 p23 hu)
   let p25:=fun hu=>k438 hu p24
   let p26:=nn (fun hu=>k755 hu p25)
   let p27:=fun hu=>k128 hu p26
   let p28:=nn (fun hu=>k820 hu p19 p27)
   let p29:=fun hu=>k132 p28 hu
   let p30:=fun hu=>k452 hu p24
   let p31:=nn (fun hu=>k96 hu p29 p30)
   let p32:=fun hu=>k250 hu p31
   let p33:=fun hu=>k248 hu p22
   let p34:=nn (fun hu=>k23 p32 p33 hu)
   let p35:=fun hu=>k208 hu p34
   let p36:=nn (fun hu=>k15 p16 hu p35)
   let p37:=fun hu=>k353 hu p22
   let p38:=fun hu=>k433 p26 hu
   let p39:=fun hu=>k809 a0 hu
   let p40:=fun hu=>k121 p28 hu
   let p41:=nn (fun hu=>k31 p39 p40 hu)
   let p42:=fun hu=>k299 p41 hu
   let p43:=nn (fun hu=>k116 p38 hu p42)
   let p44:=fun hu=>k134 p28 hu
   let p45:=fun hu=>k389 a0 hu
   let p46:=nn (fun hu=>k829 a1 hu p13 p37 p14 p9 p43 p44 p45 p6 p27)
   k209 p36 p46
  have k850:c 23 ≠ 2 → c 49 = 1 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k849 hu a1 a2 a3 a4
   let p1:=fun hu=>k384 hu a1
   let p2:=nn (fun hu=>k62 p0 p1 hu)
   let p3:=fun hu=>k391 p2 hu
   let p4:=fun hu=>k217 hu a1
   let p5:=nn (fun hu=>k507 a1 a2 a0 hu)
   let p6:=fun hu=>k138 hu p5
   let p7:=nn (fun hu=>k747 p6 hu)
   let p8:=fun hu=>k137 p7 hu
   let p9:=nn (fun hu=>k16 hu p4 p8)
   let p10:=fun hu=>k158 hu p9
   let p11:=nn (fun hu=>k847 hu a3 a4)
   let p12:=fun hu=>k375 hu p11
   let p13:=fun hu=>k770 hu a0 a4
   let p14:=fun hu=>k726 hu p12 p13
   let p15:=fun hu=>k388 p2 hu
   let p16:=nn (fun hu=>k99 a3 hu p15)
   let p17:=fun hu=>k342 hu p16
   let p18:=nn (fun hu=>k719 hu p10 p14 p17 p8 p12)
   let p19:=fun hu=>k368 p18 hu
   let p20:=fun hu=>k720 hu p14 p17 p12
   let p21:=nn (fun hu=>k66 p19 hu p20)
   let p22:=fun hu=>k324 p5 hu
   let p23:=nn (fun hu=>k757 p22 hu)
   let p24:=fun hu=>k269 hu p23
   let p25:=fun hu=>k393 p21 hu
   let p26:=nn (fun hu=>k117 p14 p25 hu)
   let p27:=fun hu=>k438 hu p26
   let p28:=nn (fun hu=>k755 hu p27)
   let p29:=fun hu=>k128 hu p28
   let p30:=nn (fun hu=>k820 hu p24 p29)
   let p31:=fun hu=>k134 p30 hu
   let p32:=fun hu=>k57 p18 hu
   let p33:=fun hu=>k214 p9 hu
   let p34:=fun hu=>k433 p28 hu
   let p35:=fun hu=>k815 hu
   let p36:=fun hu=>k121 p30 hu
   let p37:=nn (fun hu=>k31 p35 p36 hu)
   let p38:=fun hu=>k299 p37 hu
   let p39:=nn (fun hu=>k116 p34 hu p38)
   let p40:=nn (fun hu=>k729 p21 p31 p32 p33 p39 p14 hu)
   let p41:=fun hu=>k405 p40 hu
   let p42:=fun hu=>k402 p40 hu
   let p43:=fun hu=>k75 p40 hu
   let p44:=fun hu=>k210 hu p18
   let p45:=fun hu=>k132 p30 hu
   let p46:=fun hu=>k452 hu p26
   let p47:=nn (fun hu=>k96 hu p45 p46)
   let p48:=fun hu=>k250 hu p47
   let p49:=fun hu=>k248 hu p21
   let p50:=nn (fun hu=>k23 p48 p49 hu)
   let p51:=fun hu=>k208 hu p50
   let p52:=nn (fun hu=>k15 p44 hu p51)
   let p53:=fun hu=>k209 p52 hu
   let p54:=fun hu=>k73 hu p40
   let p55:=fun hu=>k353 hu p21
   let p56:=fun hu=>k459 hu p39
   let p57:=nn (fun hu=>k756 p56 hu)
   let p58:=nn (fun hu=>k823 p3 p41 p42 p43 p53 p54 p55 p57 p31 hu)
   let p59:=fun hu=>k90 hu a1
   k842 p58 p53 p8 p21 p32 p59 p31 p39 p12 p14 p29 p17
  have k851:c 49 = 1 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k850 hu a0 a1 a2 a3)
   let p1:=fun hu=>k302 p0 hu
   let p2:=fun hu=>k37 hu p0
   let p3:=fun hu=>k837 hu a3
   let p4:=nn (fun hu=>k50 a3 hu p3)
   let p5:=fun hu=>k844 hu p1 p2 a1 p4
   let p6:=nn (fun hu=>k775 p0 hu a1)
   let p7:=fun hu=>k376 hu p6
   let p8:=nn (fun hu=>k847 hu a2 a3)
   let p9:=fun hu=>k375 hu p8
   let p10:=nn (fun hu=>k58 p7 hu p9)
   let p11:=fun hu=>k380 p10 hu
   let p12:=fun hu=>k310 hu a0
   let p13:=nn (fun hu=>k510 p6 p12 a3 hu)
   let p14:=fun hu=>k438 p13 hu
   let p15:=nn (fun hu=>k117 hu p11 p14)
   let p16:=fun hu=>k392 hu p15
   let p17:=fun hu=>k849 hu a0 a1 a2 a3
   let p18:=fun hu=>k71 hu p8
   let p19:=fun hu=>k785 p4 hu p17 p2 a1 p18
   let p20:=fun hu=>k384 hu a0
   let p21:=nn (fun hu=>k62 p17 p20 hu)
   let p22:=fun hu=>k391 p21 hu
   let p23:=fun hu=>k169 hu p21
   let p24:=fun hu=>k743 p5 hu p16 p14 p19 p22 p23
   let p25:=fun hu=>k130 hu p13
   let p26:=nn (fun hu=>k2 hu p24 p25)
   let p27:=nn (fun hu=>k678 a0 hu a1 p2)
   let p28:=fun hu=>k213 p27 hu
   let p29:=nn (fun hu=>k754 hu p28)
   let p30:=fun hu=>k262 hu p29
   let p31:=nn (fun hu=>k845 p21 p5 p16 p14 p19 hu)
   let p32:=fun hu=>k255 p31 hu
   k664 p26 p30 p32
  have k852:c 27 ≠ 2 → c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k43 hu a1 a0)
   let p1:=fun hu=>k300 hu p0
   let p2:=fun hu=>k837 hu a3
   let p3:=nn (fun hu=>k50 a3 hu p2)
   let p4:=fun hu=>k844 hu a0 p1 a1 p3
   let p5:=fun hu=>k304 hu p3
   let p6:=nn (fun hu=>k35 p1 p5 hu)
   let p7:=nn (fun hu=>k775 p6 hu a1)
   let p8:=fun hu=>k376 hu p7
   let p9:=nn (fun hu=>k847 hu a2 a3)
   let p10:=fun hu=>k375 hu p9
   let p11:=nn (fun hu=>k58 p8 hu p10)
   let p12:=fun hu=>k380 p11 hu
   let p13:=nn (fun hu=>k510 p7 p5 a3 hu)
   let p14:=fun hu=>k438 p13 hu
   let p15:=nn (fun hu=>k117 hu p12 p14)
   let p16:=fun hu=>k392 hu p15
   let p17:=fun hu=>k397 p9 hu
   let p18:=nn (fun hu=>k99 a2 hu p17)
   let p19:=fun hu=>k342 hu p18
   let p20:=fun hu=>k851 hu a1 a2 a3
   let p21:=fun hu=>k199 hu p0
   let p22:=nn (fun hu=>k598 p3 p20 p21 hu a0)
   let p23:=fun hu=>k391 p22 hu
   let p24:=fun hu=>k169 hu p22
   let p25:=fun hu=>k743 p4 hu p16 p14 p19 p23 p24
   let p26:=fun hu=>k130 hu p13
   let p27:=nn (fun hu=>k2 hu p25 p26)
   let p28:=nn (fun hu=>k845 p22 p4 p16 p14 p19 hu)
   let p29:=fun hu=>k25 hu p28
   let p30:=fun hu=>k255 p28 hu
   k664 p27 p29 p30
  have k853:c 27 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k837 hu a2
   let p1:=nn (fun hu=>k50 a2 hu p0)
   let p2:=fun hu=>k304 hu p1
   let p3:=nn (fun hu=>k852 hu a0 a1 a2)
   let p4:=fun hu=>k302 hu p3
   let p5:=nn (fun hu=>k35 hu p2 p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k851 hu a0 a1 a2
   let p8:=nn (fun hu=>k89 p6 p7 hu)
   let p9:=nn (fun hu=>k734 p8 p0 hu p2)
   let p10:=fun hu=>k389 p9 hu
   let p11:=fun hu=>k244 hu p8
   let p12:=fun hu=>k167 hu p9
   let p13:=fun hu=>k770 hu p4 a2
   let p14:=nn (fun hu=>k847 hu a1 a2)
   let p15:=fun hu=>k71 hu p14
   let p16:=fun hu=>k773 p13 hu p15
   let p17:=fun hu=>k397 p14 hu
   let p18:=nn (fun hu=>k99 a1 hu p17)
   let p19:=fun hu=>k342 hu p18
   let p20:=fun hu=>k218 hu p8
   let p21:=fun hu=>k375 hu p14
   let p22:=nn (fun hu=>k719 hu p12 p16 p19 p20 p21)
   let p23:=fun hu=>k210 hu p22
   let p24:=fun hu=>k326 hu p22
   let p25:=nn (fun hu=>k753 hu p24)
   let p26:=fun hu=>k258 hu p25
   let p27:=fun hu=>k368 p22 hu
   let p28:=fun hu=>k720 hu p16 p19 p21
   let p29:=nn (fun hu=>k66 p27 hu p28)
   let p30:=fun hu=>k393 p29 hu
   let p31:=nn (fun hu=>k117 p16 p30 hu)
   let p32:=fun hu=>k438 hu p31
   let p33:=nn (fun hu=>k755 hu p32)
   let p34:=fun hu=>k128 hu p33
   let p35:=nn (fun hu=>k820 hu p26 p34)
   let p36:=fun hu=>k132 p35 hu
   let p37:=fun hu=>k452 hu p31
   let p38:=nn (fun hu=>k96 hu p36 p37)
   let p39:=fun hu=>k250 hu p38
   let p40:=fun hu=>k248 hu p29
   let p41:=nn (fun hu=>k23 p39 p40 hu)
   let p42:=fun hu=>k208 hu p41
   let p43:=nn (fun hu=>k15 p23 hu p42)
   let p44:=fun hu=>k209 p43 hu
   let p45:=fun hu=>k57 p22 hu
   let p46:=fun hu=>k433 p33 hu
   let p47:=fun hu=>k815 hu
   let p48:=fun hu=>k121 p35 hu
   let p49:=nn (fun hu=>k31 p47 p48 hu)
   let p50:=fun hu=>k299 p49 hu
   let p51:=nn (fun hu=>k116 p46 hu p50)
   let p52:=fun hu=>k134 p35 hu
   let p53:=fun hu=>k830 hu p11 p44 p29 p45 p51 p52 p16
   let p54:=nn (fun hu=>k108 p10 p53 hu)
   let p55:=fun hu=>k353 hu p29
   let p56:=fun hu=>k762 hu p54 p55
   let p57:=fun hu=>k459 hu p51
   let p58:=nn (fun hu=>k756 p57 hu)
   let p59:=fun hu=>k367 hu p58
   let p60:=fun hu=>k652 p59 hu p44 p52
   k828 p54 p56 p60 p52
  have k854:c 49 ≠ 0 → c 49 ≠ 1 → c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k89 a0 a1 hu)
   let p1:=fun hu=>k837 hu a3
   let p2:=nn (fun hu=>k853 hu a2 a3)
   let p3:=fun hu=>k301 hu p2
   let p4:=nn (fun hu=>k734 p0 p1 hu p3)
   let p5:=fun hu=>k389 p4 hu
   let p6:=fun hu=>k244 hu p0
   let p7:=fun hu=>k167 hu p4
   let p8:=nn (fun hu=>k847 hu a2 a3)
   let p9:=fun hu=>k375 hu p8
   let p10:=fun hu=>k311 hu p0
   let p11:=fun hu=>k770 hu p10 a3
   let p12:=fun hu=>k726 hu p9 p11
   let p13:=fun hu=>k397 p8 hu
   let p14:=nn (fun hu=>k99 a2 hu p13)
   let p15:=fun hu=>k342 hu p14
   let p16:=fun hu=>k218 hu p0
   let p17:=nn (fun hu=>k719 hu p7 p12 p15 p16 p9)
   let p18:=fun hu=>k210 hu p17
   let p19:=fun hu=>k44 p2 hu
   let p20:=nn (fun hu=>k550 p0 p3 hu p19)
   let p21:=fun hu=>k205 p20 hu
   let p22:=nn (fun hu=>k757 p21 hu)
   let p23:=fun hu=>k269 hu p22
   let p24:=fun hu=>k368 p17 hu
   let p25:=fun hu=>k720 hu p12 p15 p9
   let p26:=nn (fun hu=>k66 p24 hu p25)
   let p27:=fun hu=>k393 p26 hu
   let p28:=nn (fun hu=>k117 p12 p27 hu)
   let p29:=fun hu=>k438 hu p28
   let p30:=nn (fun hu=>k755 hu p29)
   let p31:=fun hu=>k128 hu p30
   let p32:=nn (fun hu=>k820 hu p23 p31)
   let p33:=fun hu=>k132 p32 hu
   let p34:=fun hu=>k452 hu p28
   let p35:=nn (fun hu=>k96 hu p33 p34)
   let p36:=fun hu=>k250 hu p35
   let p37:=fun hu=>k248 hu p26
   let p38:=nn (fun hu=>k23 p36 p37 hu)
   let p39:=fun hu=>k208 hu p38
   let p40:=nn (fun hu=>k15 p18 hu p39)
   let p41:=fun hu=>k209 p40 hu
   let p42:=fun hu=>k57 p17 hu
   let p43:=fun hu=>k433 p30 hu
   let p44:=fun hu=>k815 hu
   let p45:=fun hu=>k121 p32 hu
   let p46:=nn (fun hu=>k31 p44 p45 hu)
   let p47:=fun hu=>k299 p46 hu
   let p48:=nn (fun hu=>k116 p43 hu p47)
   let p49:=fun hu=>k134 p32 hu
   let p50:=fun hu=>k830 hu p6 p41 p26 p42 p48 p49 p12
   let p51:=nn (fun hu=>k108 p5 p50 hu)
   let p52:=fun hu=>k353 hu p26
   let p53:=fun hu=>k762 hu p51 p52
   let p54:=fun hu=>k459 hu p48
   let p55:=nn (fun hu=>k756 p54 hu)
   let p56:=fun hu=>k367 hu p55
   let p57:=fun hu=>k652 p56 hu p41 p49
   k828 p51 p53 p57 p49
  have k855:c 10 ≠ 0 → c 55 ≠ 0 → c 10 ≠ 1 → c 62 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k14 a0 a2 hu)
   let p1:=fun hu=>k204 p0 hu
   let p2:=nn (fun hu=>k102 a1 hu p1)
   let p3:=fun hu=>k758 a0 p1 hu a4
   let p4:=nn (fun hu=>k114 p3 hu a3)
   k457 p2 p4
  have k856:c 53 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k853 hu a0 a1)
   let p1:=fun hu=>k319 hu p0
   let p2:=fun hu=>k220 hu p0
   let p3:=nn (fun hu=>k750 p2 hu)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k200 hu p0
   let p6:=nn (fun hu=>k847 hu a0 a1)
   let p7:=fun hu=>k400 p6 hu
   let p8:=fun hu=>k837 hu a1
   let p9:=nn (fun hu=>k855 hu p4 p5 p7 p8)
   let p10:=fun hu=>k197 p9 hu
   let p11:=nn (fun hu=>k752 p10 hu)
   let p12:=fun hu=>k271 p11 hu
   let p13:=nn (fun hu=>k41 hu p1 p12)
   let p14:=fun hu=>k321 p13 hu
   let p15:=nn (fun hu=>k854 p14 hu a0 a1)
   let p16:=fun hu=>k217 hu p15
   let p17:=fun hu=>k138 hu p13
   let p18:=nn (fun hu=>k747 p17 hu)
   let p19:=fun hu=>k137 p18 hu
   let p20:=nn (fun hu=>k16 hu p16 p19)
   let p21:=fun hu=>k214 p20 hu
   let p22:=fun hu=>k375 hu p6
   let p23:=fun hu=>k225 p3 hu
   let p24:=fun hu=>k726 hu p22 p23
   let p25:=fun hu=>k158 hu p20
   let p26:=fun hu=>k397 p6 hu
   let p27:=nn (fun hu=>k99 a0 hu p26)
   let p28:=fun hu=>k342 hu p27
   let p29:=nn (fun hu=>k719 hu p25 p24 p28 p19 p22)
   let p30:=fun hu=>k368 p29 hu
   let p31:=fun hu=>k806 p22 hu p28 p23
   let p32:=nn (fun hu=>k66 p30 hu p31)
   let p33:=fun hu=>k393 p32 hu
   let p34:=nn (fun hu=>k117 p24 p33 hu)
   let p35:=fun hu=>k438 hu p34
   let p36:=nn (fun hu=>k755 hu p35)
   let p37:=fun hu=>k433 p36 hu
   let p38:=fun hu=>k815 hu
   let p39:=fun hu=>k205 p9 hu
   let p40:=nn (fun hu=>k757 p39 hu)
   let p41:=fun hu=>k269 hu p40
   let p42:=fun hu=>k128 hu p36
   let p43:=nn (fun hu=>k820 hu p41 p42)
   let p44:=fun hu=>k121 p43 hu
   let p45:=nn (fun hu=>k31 p38 p44 hu)
   let p46:=fun hu=>k299 p45 hu
   let p47:=nn (fun hu=>k116 p37 hu p46)
   let p48:=fun hu=>k459 hu p47
   let p49:=nn (fun hu=>k756 p48 hu)
   let p50:=fun hu=>k367 hu p49
   let p51:=fun hu=>k210 hu p29
   let p52:=fun hu=>k132 p43 hu
   let p53:=fun hu=>k452 hu p34
   let p54:=nn (fun hu=>k96 hu p52 p53)
   let p55:=fun hu=>k250 hu p54
   let p56:=fun hu=>k248 hu p32
   let p57:=nn (fun hu=>k23 p55 p56 hu)
   let p58:=fun hu=>k208 hu p57
   let p59:=nn (fun hu=>k15 p51 hu p58)
   let p60:=fun hu=>k209 p59 hu
   let p61:=fun hu=>k134 p43 hu
   let p62:=fun hu=>k652 p50 hu p60 p61
   let p63:=fun hu=>k828 hu p21 p62 p61
   let p64:=fun hu=>k57 p29 hu
   let p65:=nn (fun hu=>k729 p32 p61 p64 p21 p47 p24 hu)
   let p66:=fun hu=>k405 p65 hu
   let p67:=fun hu=>k402 p65 hu
   let p68:=fun hu=>k75 p65 hu
   let p69:=fun hu=>k73 hu p65
   let p70:=fun hu=>k353 hu p32
   let p71:=fun hu=>k842 hu p60 p19 p32 p64 p14 p61 p47 p22 p24 p42 p28
   k823 p63 p66 p67 p68 p60 p69 p70 p49 p61 p71
  have k857:c 27 = 1 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k856 hu a1)
   let p1:=fun hu=>k386 hu p0
   let p2:=fun hu=>k837 hu a1
   let p3:=nn (fun hu=>k50 a1 hu p2)
   let p4:=fun hu=>k345 p3 hu
   let p5:=nn (fun hu=>k62 p1 p4 hu)
   let p6:=fun hu=>k391 p5 hu
   let p7:=fun hu=>k319 hu a0
   let p8:=fun hu=>k220 hu a0
   let p9:=nn (fun hu=>k750 p8 hu)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k200 hu a0
   let p12:=fun hu=>k100 p0 hu
   let p13:=nn (fun hu=>k516 p3 hu p12 p1)
   let p14:=fun hu=>k444 p13 hu
   let p15:=nn (fun hu=>k855 hu p10 p11 p14 p2)
   let p16:=fun hu=>k197 p15 hu
   let p17:=nn (fun hu=>k752 p16 hu)
   let p18:=fun hu=>k271 p17 hu
   let p19:=nn (fun hu=>k41 hu p7 p18)
   let p20:=fun hu=>k321 p19 hu
   let p21:=fun hu=>k301 hu a0
   let p22:=fun hu=>k734 hu p2 p1 p21
   let p23:=nn (fun hu=>k89 p20 hu p22)
   let p24:=fun hu=>k217 hu p23
   let p25:=fun hu=>k138 hu p19
   let p26:=nn (fun hu=>k747 p25 hu)
   let p27:=fun hu=>k137 p26 hu
   let p28:=nn (fun hu=>k16 hu p24 p27)
   let p29:=fun hu=>k158 hu p28
   let p30:=fun hu=>k169 hu p5
   let p31:=nn (fun hu=>k7 p29 hu p30)
   let p32:=nn (fun hu=>k717 p31 hu p27)
   let p33:=fun hu=>k368 p32 hu
   let p34:=fun hu=>k341 hu p0
   let p35:=fun hu=>k162 p31 hu
   let p36:=nn (fun hu=>k46 p34 p35 hu)
   let p37:=fun hu=>k340 p36 hu
   let p38:=nn (fun hu=>k66 p33 hu p37)
   let p39:=fun hu=>k205 p15 hu
   let p40:=nn (fun hu=>k757 p39 hu)
   let p41:=fun hu=>k269 hu p40
   let p42:=fun hu=>k337 p36 hu
   let p43:=fun hu=>k225 p9 hu
   let p44:=fun hu=>k726 hu p42 p43
   let p45:=fun hu=>k393 p38 hu
   let p46:=nn (fun hu=>k117 p44 p45 hu)
   let p47:=fun hu=>k438 hu p46
   let p48:=nn (fun hu=>k755 hu p47)
   let p49:=fun hu=>k128 hu p48
   let p50:=nn (fun hu=>k820 hu p41 p49)
   let p51:=fun hu=>k134 p50 hu
   let p52:=fun hu=>k212 p28 hu
   let p53:=nn (fun hu=>k754 p52 hu)
   let p54:=fun hu=>k372 hu p53
   let p55:=fun hu=>k214 p28 hu
   let p56:=fun hu=>k433 p48 hu
   let p57:=fun hu=>k447 p13 hu
   let p58:=nn (fun hu=>k116 p56 hu p57)
   let p59:=nn (fun hu=>k729 p38 p51 p54 p55 p58 p44 hu)
   let p60:=fun hu=>k405 p59 hu
   let p61:=fun hu=>k402 p59 hu
   let p62:=fun hu=>k75 p59 hu
   let p63:=fun hu=>k210 hu p32
   let p64:=fun hu=>k132 p50 hu
   let p65:=fun hu=>k452 hu p46
   let p66:=nn (fun hu=>k96 hu p64 p65)
   let p67:=fun hu=>k250 hu p66
   let p68:=fun hu=>k248 hu p38
   let p69:=nn (fun hu=>k23 p67 p68 hu)
   let p70:=fun hu=>k208 hu p69
   let p71:=nn (fun hu=>k15 p63 hu p70)
   let p72:=fun hu=>k209 p71 hu
   let p73:=fun hu=>k73 hu p59
   let p74:=fun hu=>k353 hu p38
   let p75:=fun hu=>k459 hu p58
   let p76:=nn (fun hu=>k756 p75 hu)
   let p77:=nn (fun hu=>k823 p6 p60 p61 p62 p72 p73 p74 p76 p51 hu)
   k842 p77 p72 p27 p38 p54 p20 p51 p58 p42 p44 p49 p35
  have k858:c 23 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k856 hu a1)
   let p1:=fun hu=>k386 hu p0
   let p2:=fun hu=>k837 hu a1
   let p3:=nn (fun hu=>k50 a1 hu p2)
   let p4:=fun hu=>k345 p3 hu
   let p5:=nn (fun hu=>k62 p1 p4 hu)
   let p6:=fun hu=>k391 p5 hu
   let p7:=fun hu=>k304 hu p3
   let p8:=nn (fun hu=>k35 hu p7 a0)
   let p9:=fun hu=>k309 p8 hu
   let p10:=fun hu=>k734 hu p2 p1 p7
   let p11:=nn (fun hu=>k89 p9 hu p10)
   let p12:=fun hu=>k217 hu p11
   let p13:=fun hu=>k857 hu a1
   let p14:=nn (fun hu=>k507 p11 p13 a0 hu)
   let p15:=fun hu=>k138 hu p14
   let p16:=nn (fun hu=>k747 p15 hu)
   let p17:=fun hu=>k137 p16 hu
   let p18:=nn (fun hu=>k16 hu p12 p17)
   let p19:=fun hu=>k158 hu p18
   let p20:=fun hu=>k169 hu p5
   let p21:=nn (fun hu=>k7 p19 hu p20)
   let p22:=nn (fun hu=>k717 p21 hu p17)
   let p23:=fun hu=>k368 p22 hu
   let p24:=fun hu=>k341 hu p0
   let p25:=fun hu=>k162 p21 hu
   let p26:=nn (fun hu=>k46 p24 p25 hu)
   let p27:=fun hu=>k340 p26 hu
   let p28:=nn (fun hu=>k66 p23 hu p27)
   let p29:=fun hu=>k324 p14 hu
   let p30:=nn (fun hu=>k757 p29 hu)
   let p31:=fun hu=>k269 hu p30
   let p32:=fun hu=>k337 p26 hu
   let p33:=fun hu=>k770 hu a0 a1
   let p34:=fun hu=>k726 hu p32 p33
   let p35:=fun hu=>k393 p28 hu
   let p36:=nn (fun hu=>k117 p34 p35 hu)
   let p37:=fun hu=>k438 hu p36
   let p38:=nn (fun hu=>k755 hu p37)
   let p39:=fun hu=>k128 hu p38
   let p40:=nn (fun hu=>k820 hu p31 p39)
   let p41:=fun hu=>k134 p40 hu
   let p42:=fun hu=>k212 p18 hu
   let p43:=nn (fun hu=>k754 p42 hu)
   let p44:=fun hu=>k372 hu p43
   let p45:=fun hu=>k214 p18 hu
   let p46:=fun hu=>k433 p38 hu
   let p47:=fun hu=>k100 p0 hu
   let p48:=nn (fun hu=>k516 p3 hu p47 p1)
   let p49:=fun hu=>k447 p48 hu
   let p50:=nn (fun hu=>k116 p46 hu p49)
   let p51:=nn (fun hu=>k729 p28 p41 p44 p45 p50 p34 hu)
   let p52:=fun hu=>k405 p51 hu
   let p53:=fun hu=>k402 p51 hu
   let p54:=fun hu=>k75 p51 hu
   let p55:=fun hu=>k210 hu p22
   let p56:=fun hu=>k132 p40 hu
   let p57:=fun hu=>k452 hu p36
   let p58:=nn (fun hu=>k96 hu p56 p57)
   let p59:=fun hu=>k250 hu p58
   let p60:=fun hu=>k248 hu p28
   let p61:=nn (fun hu=>k23 p59 p60 hu)
   let p62:=fun hu=>k208 hu p61
   let p63:=nn (fun hu=>k15 p55 hu p62)
   let p64:=fun hu=>k209 p63 hu
   let p65:=fun hu=>k73 hu p51
   let p66:=fun hu=>k353 hu p28
   let p67:=fun hu=>k459 hu p50
   let p68:=nn (fun hu=>k756 p67 hu)
   let p69:=nn (fun hu=>k823 p6 p52 p53 p54 p64 p65 p66 p68 p41 hu)
   k842 p69 p64 p17 p28 p44 p9 p41 p50 p32 p34 p39 p25
  have k859:c 30 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k858 hu a1)
   let p1:=fun hu=>k302 p0 hu
   let p2:=fun hu=>k37 hu p0
   let p3:=fun hu=>k857 hu a1
   let p4:=nn (fun hu=>k50 a1 hu a0)
   let p5:=fun hu=>k844 hu p1 p2 p3 p4
   let p6:=nn (fun hu=>k775 p0 hu p3)
   let p7:=fun hu=>k376 hu p6
   let p8:=nn (fun hu=>k856 hu a1)
   let p9:=fun hu=>k341 hu p8
   let p10:=fun hu=>k386 hu p8
   let p11:=nn (fun hu=>k43 hu p3 p1)
   let p12:=fun hu=>k219 hu p11
   let p13:=nn (fun hu=>k750 hu p12)
   let p14:=fun hu=>k223 p13 hu
   let p15:=fun hu=>k785 p4 hu p10 p2 p3 p14
   let p16:=nn (fun hu=>k46 p9 p15 hu)
   let p17:=fun hu=>k337 p16 hu
   let p18:=nn (fun hu=>k58 p7 hu p17)
   let p19:=fun hu=>k380 p18 hu
   let p20:=fun hu=>k304 hu p4
   let p21:=nn (fun hu=>k510 p6 p20 a1 hu)
   let p22:=fun hu=>k438 p21 hu
   let p23:=nn (fun hu=>k117 hu p19 p22)
   let p24:=fun hu=>k392 hu p23
   let p25:=fun hu=>k345 p4 hu
   let p26:=nn (fun hu=>k62 p10 p25 hu)
   let p27:=fun hu=>k391 p26 hu
   let p28:=fun hu=>k169 hu p26
   let p29:=fun hu=>k743 p5 hu p24 p22 p15 p27 p28
   let p30:=fun hu=>k130 hu p21
   let p31:=nn (fun hu=>k2 hu p29 p30)
   let p32:=nn (fun hu=>k845 p26 p5 p24 p22 p15 hu)
   let p33:=fun hu=>k25 hu p32
   let p34:=fun hu=>k255 p32 hu
   k664 p31 p33 p34
  have k860:c 30 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k837 hu a0
   k859 p0 a0
  have k861:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k52 hu a0
   k837 a0 p0
  have k862:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k37 a0 hu
   let p1:=fun hu=>k303 a0 hu
   k858 p0 p1
  have k863:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k386 a0 hu
   let p1:=fun hu=>k344 hu a0
   k856 p0 p1
  have k864:c 47 = 0 → False :=fun a0=>
   let p0:=fun hu=>k347 hu a0
   let p1:=fun hu=>k837 hu p0
   k859 p1 p0
  have k865:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k439 a0 hu
   let p1:=fun hu=>k350 hu a0
   k856 p0 p1
  have k866:c 47 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k755 hu a0)
   k864 p0
  have k867:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k755 hu p0)
   k864 p1
  have k868:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k416 a0 hu
   let p1:=nn (fun hu=>k755 hu p0)
   k864 p1
  have k869:c 64 = 2 → False :=fun a0=>
   let p0:=fun hu=>k438 hu a0
   let p1:=nn (fun hu=>k755 hu p0)
   k864 p1
  have k870:c 0 = 0 → c 64 ≠ 1 → c 37 ≠ 0 → c 33 ≠ 0 → c 29 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k865 hu
   let p1:=fun hu=>k223 a5 hu
   let p2:=fun hu=>k123 a0 hu
   let p3:=nn (fun hu=>k753 hu p2)
   let p4:=fun hu=>k327 p3 hu
   let p5:=fun hu=>k863 hu
   let p6:=fun hu=>k869 hu
   let p7:=fun hu=>k258 hu p3
   let p8:=fun hu=>k845 hu a3 a2 p6 a4 p7
   let p9:=nn (fun hu=>k62 p5 hu p8)
   let p10:=fun hu=>k698 hu a2 p4 p9 a1
   let p11:=nn (fun hu=>k69 hu p1 p10)
   let p12:=fun hu=>k398 p11 hu
   let p13:=fun hu=>k229 a5 hu
   let p14:=fun hu=>k680 hu a0 p13
   let p15:=nn (fun hu=>k114 p12 hu p14)
   let p16:=fun hu=>k443 hu p15
   let p17:=fun hu=>k395 p11 hu
   let p18:=fun hu=>k387 p9 hu
   let p19:=nn (fun hu=>k99 p17 p18 hu)
   let p20:=fun hu=>k441 hu p19
   k93 p0 p16 p20
  have k871:c 38 = 0 → c 53 ≠ 1 → c 62 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k865 hu
   let p1:=fun hu=>k398 a0 hu
   let p2:=nn (fun hu=>k114 p1 hu a2)
   let p3:=fun hu=>k443 hu p2
   let p4:=fun hu=>k395 a0 hu
   let p5:=nn (fun hu=>k99 p4 a1 hu)
   let p6:=fun hu=>k441 hu p5
   k93 p0 p3 p6
  have k872:c 64 ≠ 1 → c 37 ≠ 0 → c 33 ≠ 0 → c 29 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k870 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k867 hu
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=fun hu=>k869 hu
   let p4:=fun hu=>k863 hu
   let p5:=fun hu=>k815 hu
   let p6:=fun hu=>k121 p2 hu
   let p7:=nn (fun hu=>k31 p5 p6 hu)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k845 hu a2 a1 p3 a3 p8
   let p10:=nn (fun hu=>k62 p4 hu p9)
   let p11:=fun hu=>k387 p10 hu
   let p12:=fun hu=>k296 p7 hu
   let p13:=fun hu=>k871 hu p11 p12
   let p14:=fun hu=>k223 a4 hu
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k226 a4 hu
   let p17:=fun hu=>k868 hu
   let p18:=nn (fun hu=>k77 hu p16 p17)
   let p19:=fun hu=>k376 hu p18
   let p20:=nn (fun hu=>k679 p15 p11 hu p19)
   let p21:=fun hu=>k163 hu p20
   let p22:=nn (fun hu=>k743 a2 p2 a1 p3 a3 hu p21)
   let p23:=fun hu=>k340 p20 hu
   let p24:=nn (fun hu=>k66 a1 hu p23)
   let p25:=fun hu=>k353 hu p24
   let p26:=fun hu=>k762 hu p22 p25
   let p27:=fun hu=>k134 p2 hu
   let p28:=nn (fun hu=>k828 p22 p26 hu p27)
   let p29:=fun hu=>k182 hu p22
   let p30:=nn (fun hu=>k749 hu p29)
   let p31:=fun hu=>k179 p30 hu
   let p32:=nn (fun hu=>k652 hu p28 p31 p27)
   let p33:=nn (fun hu=>k698 p15 a1 hu p10 a0)
   let p34:=fun hu=>k327 hu p33
   let p35:=nn (fun hu=>k753 p34 hu)
   let p36:=fun hu=>k256 hu p35
   let p37:=nn (fun hu=>k24 p36 hu p8)
   let p38:=fun hu=>k260 p37 hu
   let p39:=fun hu=>k723 p26 p31 p25 p27 hu p38
   let p40:=nn (fun hu=>k756 p39 hu)
   k367 p32 p40
  have k873:c 37 ≠ 0 → c 33 ≠ 0 → c 29 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k866 hu)
   let p1:=fun hu=>k868 hu
   let p2:=fun hu=>k862 hu
   let p3:=nn (fun hu=>k787 hu p1 p2 a3)
   let p4:=fun hu=>k225 hu p3
   let p5:=nn (fun hu=>k750 hu p4)
   let p6:=fun hu=>k229 p5 hu
   let p7:=fun hu=>k223 p5 hu
   let p8:=fun hu=>k376 hu p3
   let p9:=nn (fun hu=>k872 hu a0 a1 a2 p5)
   let p10:=fun hu=>k380 hu p9
   let p11:=nn (fun hu=>k58 p8 p10 hu)
   let p12:=fun hu=>k375 p11 hu
   let p13:=nn (fun hu=>k69 hu p7 p12)
   let p14:=fun hu=>k398 p13 hu
   let p15:=nn (fun hu=>k860 hu)
   let p16:=fun hu=>k393 hu p9
   let p17:=nn (fun hu=>k66 a0 p16 hu)
   let p18:=nn (fun hu=>k590 p17 a2 hu a1)
   let p19:=fun hu=>k160 p18 hu
   let p20:=fun hu=>k118 hu p9
   let p21:=fun hu=>k863 hu
   let p22:=fun hu=>k678 hu p19 a3 p2
   let p23:=nn (fun hu=>k788 p15 p19 p20 a2 p21 p2 p22 a3 hu)
   let p24:=fun hu=>k95 p23 hu
   let p25:=fun hu=>k446 p23 hu
   let p26:=fun hu=>k705 hu p6 p14 p24 p25
   let p27:=fun hu=>k169 p18 hu
   let p28:=nn (fun hu=>k62 p21 hu p27)
   let p29:=fun hu=>k387 p28 hu
   let p30:=nn (fun hu=>k871 p13 p29 hu)
   let p31:=fun hu=>k296 hu p30
   k529 p0 p26 p25 p31
  have k874:c 37 = 0 → c 29 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 a0 hu
   let p1:=fun hu=>k869 hu
   let p2:=nn (fun hu=>k117 p0 hu p1)
   let p3:=fun hu=>k380 hu p2
   let p4:=fun hu=>k338 hu a0
   let p5:=nn (fun hu=>k46 p4 a1 hu)
   let p6:=fun hu=>k337 p5 hu
   k58 a2 p3 p6
  have k875:c 29 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k868 hu
   let p1:=fun hu=>k862 hu
   let p2:=nn (fun hu=>k787 hu p0 p1 a1)
   let p3:=fun hu=>k376 hu p2
   let p4:=fun hu=>k874 hu a0 p3
   let p5:=nn (fun hu=>k873 p4 hu a0 a1)
   let p6:=fun hu=>k326 hu p5
   let p7:=nn (fun hu=>k753 hu p6)
   let p8:=fun hu=>k258 hu p7
   let p9:=fun hu=>k225 hu p2
   let p10:=nn (fun hu=>k750 hu p9)
   let p11:=fun hu=>k223 p10 hu
   let p12:=fun hu=>k863 hu
   let p13:=fun hu=>k371 p5 hu
   let p14:=nn (fun hu=>k754 p13 hu)
   let p15:=fun hu=>k213 hu p14
   let p16:=fun hu=>k678 hu p15 a1 p1
   let p17:=fun hu=>k164 hu p5
   let p18:=fun hu=>k681 hu p16 p15 p17
   let p19:=nn (fun hu=>k62 p12 hu p18)
   let p20:=fun hu=>k387 p19 hu
   let p21:=fun hu=>k168 hu p19
   let p22:=nn (fun hu=>k7 p17 p21 hu)
   let p23:=fun hu=>k163 p22 hu
   let p24:=fun hu=>k679 hu p20 p23 p3
   let p25:=nn (fun hu=>k69 hu p11 p24)
   let p26:=nn (fun hu=>k871 p25 p20 hu)
   let p27:=fun hu=>k229 p10 hu
   let p28:=fun hu=>k680 p26 hu p27
   let p29:=nn (fun hu=>k820 hu p8 p28)
   let p30:=fun hu=>k815 hu
   let p31:=fun hu=>k296 hu p26
   let p32:=nn (fun hu=>k31 p30 hu p31)
   k121 p29 p32
  have k876:c 27 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k868 hu
   let p1:=fun hu=>k862 hu
   let p2:=nn (fun hu=>k787 hu p0 p1 a0)
   let p3:=fun hu=>k225 hu p2
   let p4:=nn (fun hu=>k750 hu p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=nn (fun hu=>k875 hu a0)
   let p7:=fun hu=>k342 p6 hu
   let p8:=fun hu=>k49 p6 hu
   let p9:=fun hu=>k376 hu p2
   let p10:=fun hu=>k679 hu p7 p8 p9
   let p11:=nn (fun hu=>k69 hu p5 p10)
   let p12:=nn (fun hu=>k871 p11 p7 hu)
   let p13:=fun hu=>k229 p4 hu
   let p14:=fun hu=>k680 p12 hu p13
   let p15:=fun hu=>k867 hu
   let p16:=nn (fun hu=>k2 p14 hu p15)
   let p17:=fun hu=>k863 hu
   let p18:=nn (fun hu=>k519 p12 hu p6 p17 p1 p0)
   k121 p16 p18
  have k877:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k200 a0 hu
   k876 p0
  have k878:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k220 a0 hu
   k876 p0
  have k879:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k301 a0 hu
   k876 p0
  have k880:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k319 a0 hu
   k876 p0
  have k881:c 23 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k862 hu
   let p1:=fun hu=>k879 hu
   k35 p0 p1 a0
  have k882:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k311 hu a0
   k881 p0
  have k883:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k750 hu p0)
   k878 p1
  have k884:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k225 hu a0
   let p1:=nn (fun hu=>k750 hu p0)
   k878 p1
  have k885:c 55 = 0 → False :=fun a0=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k750 hu p0)
   k878 p1
  have k886:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k884 hu
   let p1:=fun hu=>k868 hu
   k77 p0 a0 p1
  have k887:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k377 a0 hu
   k886 p0
  have k888:c 25 = 2 → c 29 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 a0 hu
   let p1:=nn (fun hu=>k757 hu p0)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k752 hu p3)
   let p5:=fun hu=>k197 hu p4
   let p6:=fun hu=>k885 hu
   let p7:=fun hu=>k877 hu
   let p8:=fun hu=>k861 hu
   let p9:=nn (fun hu=>k855 p5 p6 p7 hu p8)
   let p10:=fun hu=>k296 hu p9
   let p11:=fun hu=>k664 hu p2 p10
   let p12:=fun hu=>k867 hu
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k863 hu
   let p15:=fun hu=>k862 hu
   let p16:=fun hu=>k868 hu
   let p17:=nn (fun hu=>k519 p9 hu a1 p14 p15 p16)
   k121 p13 p17
  have k889:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k888 hu a0
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k882 hu
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k217 hu p5
   let p7:=fun hu=>k138 hu p2
   let p8:=nn (fun hu=>k747 p7 hu)
   let p9:=fun hu=>k137 p8 hu
   let p10:=nn (fun hu=>k16 hu p6 p9)
   let p11:=fun hu=>k158 hu p10
   let p12:=fun hu=>k162 hu a0
   let p13:=fun hu=>k863 hu
   let p14:=fun hu=>k384 hu p5
   let p15:=nn (fun hu=>k62 p13 p14 hu)
   let p16:=fun hu=>k169 hu p15
   k7 p11 p12 p16
  have k890:c 62 = 2 → False :=fun a0=>
   let p0:=fun hu=>k880 hu
   let p1:=nn (fun hu=>k866 hu)
   let p2:=fun hu=>k815 hu
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k31 p2 hu p3)
   let p5:=fun hu=>k298 p4 hu
   let p6:=nn (fun hu=>k529 p1 hu p5 p3)
   let p7:=nn (fun hu=>k664 p6 hu p3)
   let p8:=fun hu=>k268 p7 hu
   let p9:=nn (fun hu=>k757 p8 hu)
   let p10:=fun hu=>k325 hu p9
   let p11:=nn (fun hu=>k41 hu p0 p10)
   let p12:=fun hu=>k321 p11 hu
   let p13:=fun hu=>k882 hu
   let p14:=nn (fun hu=>k89 p12 hu p13)
   let p15:=fun hu=>k217 hu p14
   let p16:=fun hu=>k262 p7 hu
   let p17:=nn (fun hu=>k754 p16 hu)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k16 hu p15 p18)
   let p20:=fun hu=>k158 hu p19
   let p21:=fun hu=>k863 hu
   let p22:=fun hu=>k384 hu p14
   let p23:=nn (fun hu=>k62 p21 p22 hu)
   let p24:=fun hu=>k169 hu p23
   let p25:=nn (fun hu=>k7 p20 hu p24)
   let p26:=nn (fun hu=>k717 p25 hu p18)
   let p27:=fun hu=>k368 p26 hu
   let p28:=fun hu=>k883 hu
   let p29:=fun hu=>k400 hu a0
   let p30:=nn (fun hu=>k69 p28 hu p29)
   let p31:=fun hu=>k396 p30 hu
   let p32:=fun hu=>k388 p23 hu
   let p33:=nn (fun hu=>k99 hu p31 p32)
   let p34:=fun hu=>k341 hu p33
   let p35:=fun hu=>k889 hu
   let p36:=nn (fun hu=>k46 p34 p35 hu)
   let p37:=fun hu=>k340 p36 hu
   let p38:=nn (fun hu=>k66 p27 hu p37)
   let p39:=fun hu=>k337 p36 hu
   let p40:=fun hu=>k884 hu
   let p41:=fun hu=>k726 hu p39 p40
   let p42:=fun hu=>k869 hu
   let p43:=nn (fun hu=>k117 p41 hu p42)
   k393 p38 p43
  have k891:c 10 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k885 hu
   let p1:=fun hu=>k877 hu
   let p2:=fun hu=>k890 hu
   let p3:=fun hu=>k861 hu
   k855 a0 p0 p1 p2 p3
  have k892:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k197 hu a0
   k891 p0
  have k893:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k752 hu p0)
   k892 p1
  have k894:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k893 hu
   k41 a0 p0 p1
  have k895:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k138 a0 hu
   k894 p0
  have k896:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k321 hu a0
   k894 p0
  have k897:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k896 hu
   let p1:=fun hu=>k882 hu
   k89 p0 a0 p1
  have k898:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k137 hu a0
   let p1:=nn (fun hu=>k747 hu p0)
   k895 p1
  have k899:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k217 a0 hu
   k897 p0
  have k900:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k384 a0 hu
   k897 p0
  have k901:c 12 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k899 hu
   let p1:=fun hu=>k898 hu
   k16 a0 p0 p1
  have k902:c 36 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k863 hu
   let p1:=fun hu=>k900 hu
   k62 p0 p1 a0
  have k903:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k158 a0 hu
   k901 p0
  have k904:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k212 hu a0
   k901 p0
  have k905:c 5 = 2 → False :=fun a0=>
   let p0:=fun hu=>k169 a0 hu
   k902 p0
  have k906:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k388 hu a0
   k902 p0
  have k907:c 5 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k903 hu
   let p1:=fun hu=>k905 hu
   k7 p0 a0 p1
  have k908:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k372 a0 hu
   let p1:=nn (fun hu=>k754 hu p0)
   k904 p1
  have k909:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k165 hu a0
   k907 p0
  have k910:c 33 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k909 hu
   let p1:=fun hu=>k908 hu
   k56 a0 p0 p1
  have k911:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k368 hu a0
   k910 p0
  have k912:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k911 hu
   let p1:=fun hu=>k379 a0 hu
   let p2:=fun hu=>k869 hu
   let p3:=nn (fun hu=>k117 p1 hu p2)
   let p4:=fun hu=>k393 hu p3
   let p5:=fun hu=>k335 hu a0
   let p6:=fun hu=>k889 hu
   let p7:=nn (fun hu=>k46 p5 p6 hu)
   let p8:=fun hu=>k340 p7 hu
   k66 p0 p4 p8
  have k913:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k912 hu
   let p1:=fun hu=>k887 hu
   k58 p0 p1 a0
  have k914:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k337 a0 hu
   k913 p0
  have k915:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k375 hu a0
   k913 p0
  have k916:c 38 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k883 hu
   let p1:=fun hu=>k915 hu
   k69 p0 a0 p1
  have k917:c 29 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k889 hu
   let p1:=fun hu=>k914 hu
   k46 a0 p0 p1
  have k918:c 53 = 1 → False :=fun a0=>
   let p0:=fun hu=>k396 hu a0
   k916 p0
  have k919:c 53 = 0 → False :=fun a0=>
   let p0:=fun hu=>k341 hu a0
   k917 p0
  have k920:False :=
   let p0:=fun hu=>k919 hu
   let p1:=fun hu=>k918 hu
   let p2:=fun hu=>k906 hu
   k99 p0 p1 p2
  exact k920
