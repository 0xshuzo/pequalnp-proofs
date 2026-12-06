import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27834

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

end PEqualNP.Outside.L_lib_27834

open PEqualNP.Outside.L_lib_27834 in
theorem PEqualNP.Outside.L_lib_27834 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 24), (0, 49), (0, 56), (0, 60), (1, 36), (1, 39), (1, 41), (2, 10), (2, 14), (2, 16), (2, 28), (3, 35), (3, 38), (3, 39), (4, 5), (4, 17), (4, 34), (4, 53), (5, 23), (5, 37), (5, 47), (6, 7), (6, 42), (6, 56), (6, 60), (7, 30), (7, 41), (8, 40), (8, 44), (8, 45), (9, 15), (9, 22), (9, 40), (9, 45), (10, 13), (10, 27), (10, 29), (11, 16), (11, 38), (11, 44), (12, 37), (12, 46), (12, 51), (12, 54), (13, 15), (13, 28), (13, 45), (14, 22), (14, 27), (14, 40), (15, 29), (15, 38), (16, 21), (16, 22), (17, 23), (17, 41), (18, 33), (18, 35), (18, 41), (19, 36), (19, 39), (19, 49), (19, 56), (20, 41), (20, 52), (20, 55), (21, 28), (21, 44), (22, 38), (23, 25), (23, 26), (24, 31), (24, 41), (25, 31), (25, 41), (26, 31), (26, 37), (26, 54), (27, 57), (27, 59), (28, 58), (29, 41), (29, 57), (30, 42), (30, 48), (30, 50), (31, 49), (32, 33), (32, 35), (32, 42), (32, 50), (33, 34), (33, 53), (34, 41), (35, 43), (36, 46), (36, 54), (37, 55), (39, 43), (40, 59), (41, 44), (41, 46), (41, 48), (41, 51), (41, 60), (42, 43), (43, 56), (44, 57), (44, 58), (44, 59), (45, 58), (47, 52), (47, 53), (47, 55), (48, 52), (49, 54), (50, 52), (50, 53), (51, 55)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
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
  let c : ℕ → Fin 3 := fun n => perm (col0 41) (col0 44) (col0 n)
  have h : ∀ e ∈ [(0, 24), (0, 49), (0, 56), (0, 60), (1, 36), (1, 39), (1, 41), (2, 10), (2, 14), (2, 16), (2, 28), (3, 35), (3, 38), (3, 39), (4, 5), (4, 17), (4, 34), (4, 53), (5, 23), (5, 37), (5, 47), (6, 7), (6, 42), (6, 56), (6, 60), (7, 30), (7, 41), (8, 40), (8, 44), (8, 45), (9, 15), (9, 22), (9, 40), (9, 45), (10, 13), (10, 27), (10, 29), (11, 16), (11, 38), (11, 44), (12, 37), (12, 46), (12, 51), (12, 54), (13, 15), (13, 28), (13, 45), (14, 22), (14, 27), (14, 40), (15, 29), (15, 38), (16, 21), (16, 22), (17, 23), (17, 41), (18, 33), (18, 35), (18, 41), (19, 36), (19, 39), (19, 49), (19, 56), (20, 41), (20, 52), (20, 55), (21, 28), (21, 44), (22, 38), (23, 25), (23, 26), (24, 31), (24, 41), (25, 31), (25, 41), (26, 31), (26, 37), (26, 54), (27, 57), (27, 59), (28, 58), (29, 41), (29, 57), (30, 42), (30, 48), (30, 50), (31, 49), (32, 33), (32, 35), (32, 42), (32, 50), (33, 34), (33, 53), (34, 41), (35, 43), (36, 46), (36, 54), (37, 55), (39, 43), (40, 59), (41, 44), (41, 46), (41, 48), (41, 51), (41, 60), (42, 43), (43, 56), (44, 57), (44, 58), (44, 59), (45, 58), (47, 52), (47, 53), (47, 55), (48, 52), (49, 54), (50, 52), (50, 53), (51, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 41) (col0 44) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 41 = 0 := perm_left (col0 41) (col0 44)
  have cv0 : c 44 = 1 := perm_right (col0 41) (col0 44) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e118 := (peel h).1
  have k0 : c 41 ≠ 0 → False := fun h => h cu0
  have k1 : c 44 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k25 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k38 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k39 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k40 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k41 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k42 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k44 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k50 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k51 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k55 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k56 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k58 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k59 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k60 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k61 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k62 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k63 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k64 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k65 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k66 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k67 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k68 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k69 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k70 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k72 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k74 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k75 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k76 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k77 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k78 : c 0 = 1 → c 24 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k80 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k81 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k83 : c 0 = 0 → c 56 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k84 : c 0 = 1 → c 56 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k85 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k86 : c 0 = 1 → c 60 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k87 : c 0 = 2 → c 60 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k88 : c 1 = 1 → c 36 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k89 : c 1 = 2 → c 36 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k90 : c 1 = 1 → c 39 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k91 : c 1 = 2 → c 39 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k92 : c 1 = 0 → c 41 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 10 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k94 : c 2 = 1 → c 10 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k95 : c 2 = 2 → c 10 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k96 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k97 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k98 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k99 : c 2 = 0 → c 16 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k100 : c 2 = 1 → c 16 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k101 : c 2 = 2 → c 16 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k102 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k103 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k104 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k105 : c 3 = 1 → c 35 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k106 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k107 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k108 : c 3 = 1 → c 39 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k109 : c 3 = 2 → c 39 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k110 : c 4 = 0 → c 5 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 4 = 1 → c 5 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 4 = 2 → c 5 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k113 : c 4 = 1 → c 17 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k114 : c 4 = 2 → c 17 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k115 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 4 = 2 → c 34 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k117 : c 4 = 0 → c 53 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k118 : c 4 = 1 → c 53 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k119 : c 4 = 2 → c 53 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k120 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k121 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k122 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k123 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k124 : c 5 = 1 → c 37 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k125 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k126 : c 5 = 0 → c 47 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k127 : c 5 = 1 → c 47 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 5 = 2 → c 47 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k129 : c 6 = 1 → c 7 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 6 = 0 → c 42 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k132 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 6 = 2 → c 42 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 6 = 0 → c 56 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k135 : c 6 = 1 → c 56 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k136 : c 6 = 2 → c 56 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k137 : c 6 = 1 → c 60 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k138 : c 6 = 2 → c 60 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k139 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k140 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k141 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k142 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k143 : c 8 = 2 → c 40 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k144 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k145 : c 8 = 0 → c 45 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k146 : c 8 = 2 → c 45 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k147 : c 9 = 0 → c 15 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k148 : c 9 = 1 → c 15 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k149 : c 9 = 2 → c 15 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 9 = 0 → c 22 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k151 : c 9 = 1 → c 22 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k152 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k153 : c 9 = 0 → c 40 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k154 : c 9 = 1 → c 40 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k155 : c 9 = 2 → c 40 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k156 : c 9 = 0 → c 45 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k157 : c 9 = 1 → c 45 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k158 : c 9 = 2 → c 45 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k159 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k160 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k161 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k162 : c 10 = 0 → c 27 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k163 : c 10 = 1 → c 27 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k164 : c 10 = 2 → c 27 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k165 : c 10 = 1 → c 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k166 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k167 : c 11 = 0 → c 16 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k168 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k169 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k170 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k171 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k172 : c 12 = 0 → c 37 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k173 : c 12 = 1 → c 37 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k174 : c 12 = 2 → c 37 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k175 : c 12 = 1 → c 46 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k176 : c 12 = 2 → c 46 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k177 : c 12 = 1 → c 51 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k178 : c 12 = 2 → c 51 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k179 : c 12 = 0 → c 54 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k180 : c 12 = 1 → c 54 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k181 : c 12 = 2 → c 54 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k182 : c 13 = 0 → c 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k183 : c 13 = 1 → c 15 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k184 : c 13 = 2 → c 15 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k185 : c 13 = 0 → c 28 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k186 : c 13 = 1 → c 28 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k187 : c 13 = 2 → c 28 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k188 : c 13 = 0 → c 45 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 13 = 1 → c 45 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k190 : c 13 = 2 → c 45 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k191 : c 14 = 0 → c 22 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k192 : c 14 = 1 → c 22 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k193 : c 14 = 2 → c 22 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k194 : c 14 = 0 → c 27 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k195 : c 14 = 1 → c 27 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k196 : c 14 = 2 → c 27 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k197 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k198 : c 14 = 1 → c 40 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k199 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k200 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k201 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k202 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k203 : c 15 = 1 → c 38 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k204 : c 15 = 2 → c 38 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k205 : c 16 = 0 → c 21 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k206 : c 16 = 2 → c 21 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k207 : c 16 = 0 → c 22 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k208 : c 16 = 1 → c 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k209 : c 16 = 2 → c 22 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k210 : c 17 = 1 → c 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k211 : c 17 = 2 → c 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k212 : c 17 = 0 → c 41 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k213 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k214 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k215 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k216 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k217 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k218 : c 19 = 0 → c 36 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k219 : c 19 = 1 → c 36 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k220 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k221 : c 19 = 0 → c 39 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k222 : c 19 = 1 → c 39 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k223 : c 19 = 2 → c 39 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k224 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k225 : c 19 = 1 → c 49 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k226 : c 19 = 2 → c 49 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k227 : c 19 = 0 → c 56 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k228 : c 19 = 1 → c 56 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k229 : c 19 = 2 → c 56 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k230 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k231 : c 20 = 1 → c 52 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k232 : c 20 = 2 → c 52 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k233 : c 20 = 1 → c 55 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k234 : c 20 = 2 → c 55 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k235 : c 21 = 0 → c 28 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k236 : c 21 = 2 → c 28 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k237 : c 21 = 1 → c 44 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k238 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k239 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k240 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k241 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k242 : c 23 = 0 → c 26 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k243 : c 23 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k244 : c 23 = 2 → c 26 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k245 : c 24 = 1 → c 31 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k246 : c 24 = 2 → c 31 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k247 : c 24 = 0 → c 41 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k248 : c 25 = 1 → c 31 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k249 : c 25 = 2 → c 31 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k250 : c 25 = 0 → c 41 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k251 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k252 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k253 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k254 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k255 : c 26 = 1 → c 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k256 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k257 : c 26 = 0 → c 54 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k258 : c 26 = 1 → c 54 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k259 : c 26 = 2 → c 54 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k260 : c 27 = 0 → c 57 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k261 : c 27 = 0 → c 59 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k262 : c 27 = 2 → c 59 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k263 : c 28 = 0 → c 58 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k264 : c 28 = 2 → c 58 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k265 : c 29 = 0 → c 41 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k266 : c 29 = 2 → c 57 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k267 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k268 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k269 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k270 : c 30 = 1 → c 48 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k271 : c 30 = 2 → c 48 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k272 : c 30 = 0 → c 50 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k273 : c 30 = 1 → c 50 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k274 : c 30 = 2 → c 50 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k275 : c 31 = 0 → c 49 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k276 : c 31 = 1 → c 49 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k277 : c 31 = 2 → c 49 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k278 : c 32 = 0 → c 33 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k279 : c 32 = 1 → c 33 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k280 : c 32 = 2 → c 33 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k281 : c 32 = 0 → c 35 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k282 : c 32 = 1 → c 35 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k283 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 32 = 0 → c 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k285 : c 32 = 1 → c 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k286 : c 32 = 2 → c 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k287 : c 32 = 0 → c 50 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k288 : c 32 = 1 → c 50 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k289 : c 32 = 2 → c 50 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k290 : c 33 = 1 → c 34 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k291 : c 33 = 2 → c 34 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k292 : c 33 = 0 → c 53 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k293 : c 33 = 1 → c 53 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k294 : c 33 = 2 → c 53 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k295 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k296 : c 35 = 0 → c 43 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k297 : c 35 = 1 → c 43 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k298 : c 35 = 2 → c 43 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k299 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k300 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k301 : c 36 = 0 → c 54 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k302 : c 36 = 1 → c 54 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k303 : c 36 = 2 → c 54 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k304 : c 37 = 0 → c 55 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k305 : c 37 = 1 → c 55 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k306 : c 37 = 2 → c 55 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k307 : c 39 = 0 → c 43 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k308 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k309 : c 39 = 2 → c 43 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k310 : c 40 = 0 → c 59 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k311 : c 40 = 2 → c 59 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k312 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k313 : c 41 = 0 → c 48 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k314 : c 41 = 0 → c 51 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k315 : c 41 = 0 → c 60 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k316 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k317 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k318 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k319 : c 43 = 0 → c 56 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k320 : c 43 = 1 → c 56 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k321 : c 43 = 2 → c 56 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k322 : c 44 = 1 → c 57 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k323 : c 44 = 1 → c 58 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k324 : c 44 = 1 → c 59 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k325 : c 45 = 0 → c 58 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k326 : c 45 = 2 → c 58 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k327 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k328 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k329 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k330 : c 47 = 0 → c 53 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k331 : c 47 = 1 → c 53 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k332 : c 47 = 2 → c 53 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k333 : c 47 = 0 → c 55 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k334 : c 47 = 1 → c 55 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k335 : c 47 = 2 → c 55 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k336 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k337 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k338 : c 49 = 0 → c 54 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k339 : c 49 = 1 → c 54 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k340 : c 49 = 2 → c 54 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k341 : c 50 = 0 → c 52 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k342 : c 50 = 1 → c 52 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k343 : c 50 = 2 → c 52 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k344 : c 50 = 0 → c 53 = 0 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k345 : c 50 = 1 → c 53 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k346 : c 50 = 2 → c 53 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k347 : c 51 = 1 → c 55 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k348 : c 51 = 2 → c 55 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k349:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k92 a0 p0
  have k350:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k141 a0 p0
  have k351:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k144 a0 p0
  have k352:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k171 a0 p0
  have k353:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k212 a0 p0
  have k354:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k217 a0 p0
  have k355:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k230 a0 p0
  have k356:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k237 a0 p0
  have k357:c 24 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k247 a0 p0
  have k358:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k250 a0 p0
  have k359:c 29 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k265 a0 p0
  have k360:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k295 a0 p0
  have k361:c 46 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k312 p0 a0
  have k362:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k313 p0 a0
  have k363:c 51 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k314 p0 a0
  have k364:c 60 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k315 p0 a0
  have k365:c 57 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k322 p0 a0
  have k366:c 58 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k323 p0 a0
  have k367:c 59 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k324 p0 a0
  have k368:c 23 = 2 → c 4 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k9 hu a2 p0)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k353 hu
   let p4:=fun hu=>k211 hu a0
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k113 hu p5
   k6 p2 p6 a1
  have k369:c 2 = 2 → c 38 = 2 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k170 hu a1
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k101 a0 hu
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k98 a0 hu
   let p7:=nn (fun hu=>k21 hu a2 p6)
   let p8:=fun hu=>k191 p7 hu
   let p9:=fun hu=>k239 hu a1
   let p10:=nn (fun hu=>k31 p8 hu p9)
   k208 p5 p10
  have k370:c 38 = 2 → c 14 ≠ 1 → c 13 ≠ 1 → c 29 = 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k165 hu a3
   let p1:=fun hu=>k200 hu a3
   let p2:=fun hu=>k204 hu a0
   let p3:=nn (fun hu=>k22 hu p1 p2)
   let p4:=fun hu=>k182 hu p3
   let p5:=nn (fun hu=>k20 p4 a2 hu)
   let p6:=fun hu=>k161 hu p5
   let p7:=nn (fun hu=>k16 hu p0 p6)
   let p8:=fun hu=>k93 hu p7
   let p9:=fun hu=>k369 hu a0 a1
   let p10:=nn (fun hu=>k4 p8 hu p9)
   let p11:=fun hu=>k103 p10 hu
   let p12:=nn (fun hu=>k37 hu p11 a4)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k356 hu
   let p15:=fun hu=>k352 hu
   let p16:=fun hu=>k170 hu a0
   let p17:=nn (fun hu=>k17 hu p15 p16)
   let p18:=fun hu=>k167 p17 hu
   let p19:=fun hu=>k100 p10 hu
   let p20:=nn (fun hu=>k24 p18 p19 hu)
   let p21:=fun hu=>k206 p20 hu
   k30 p13 p14 p21
  have k371:c 16 = 2 → c 22 ≠ 1 → c 45 = 1 → c 29 = 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k206 a0 hu
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k235 p2 hu
   let p4:=nn (fun hu=>k37 p3 hu a4)
   let p5:=fun hu=>k103 hu p4
   let p6:=fun hu=>k101 hu a0
   let p7:=nn (fun hu=>k4 hu p5 p6)
   let p8:=fun hu=>k93 p7 hu
   let p9:=fun hu=>k165 hu a3
   let p10:=nn (fun hu=>k16 p8 p9 hu)
   let p11:=fun hu=>k200 hu a3
   let p12:=fun hu=>k209 a0 hu
   let p13:=nn (fun hu=>k31 hu a1 p12)
   let p14:=fun hu=>k150 hu p13
   let p15:=fun hu=>k157 hu a2
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k149 p16 hu
   let p18:=nn (fun hu=>k22 hu p11 p17)
   let p19:=fun hu=>k182 hu p18
   let p20:=fun hu=>k189 hu a2
   let p21:=nn (fun hu=>k20 p19 p20 hu)
   k161 p10 p21
  have k372:c 2 = 0 → c 22 ≠ 1 → c 14 ≠ 1 → c 45 = 1 → c 29 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 a0 hu
   let p1:=nn (fun hu=>k21 p0 a2 hu)
   let p2:=fun hu=>k193 p1 hu
   let p3:=nn (fun hu=>k31 hu a1 p2)
   let p4:=fun hu=>k150 hu p3
   let p5:=fun hu=>k157 hu a3
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k189 hu a3
   let p8:=fun hu=>k93 a0 hu
   let p9:=fun hu=>k165 hu a4
   let p10:=nn (fun hu=>k16 p8 p9 hu)
   let p11:=fun hu=>k161 p10 hu
   let p12:=nn (fun hu=>k20 hu p7 p11)
   let p13:=fun hu=>k182 p12 hu
   let p14:=fun hu=>k200 hu a4
   let p15:=nn (fun hu=>k22 p13 p14 hu)
   k149 p6 p15
  have k373:c 2 = 1 → c 16 ≠ 2 → c 22 ≠ 1 → c 45 = 1 → c 15 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 hu a3
   let p1:=fun hu=>k100 a0 hu
   let p2:=nn (fun hu=>k24 hu p1 a1)
   let p3:=fun hu=>k207 p2 hu
   let p4:=nn (fun hu=>k31 p3 a2 hu)
   let p5:=fun hu=>k152 hu p4
   let p6:=nn (fun hu=>k15 hu p0 p5)
   let p7:=fun hu=>k103 a0 hu
   let p8:=nn (fun hu=>k37 hu p7 a5)
   let p9:=fun hu=>k185 hu p8
   let p10:=fun hu=>k189 hu a3
   let p11:=nn (fun hu=>k20 p9 p10 hu)
   let p12:=fun hu=>k184 p11 hu
   let p13:=nn (fun hu=>k22 hu a4 p12)
   k147 p6 p13
  have k374:c 14 ≠ 1 → c 38 ≠ 0 → c 45 = 1 → c 29 = 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 hu a2
   let p1:=fun hu=>k189 hu a2
   let p2:=fun hu=>k370 hu a0 p1 a3 a4
   let p3:=nn (fun hu=>k54 a1 hu p2)
   let p4:=fun hu=>k238 hu p3
   let p5:=fun hu=>k372 hu p4 a0 a2 a3
   let p6:=fun hu=>k371 hu p4 a2 a3 a4
   let p7:=fun hu=>k200 hu a3
   let p8:=fun hu=>k373 hu p6 p4 a2 p7 a4
   let p9:=nn (fun hu=>k4 p5 p8 hu)
   let p10:=fun hu=>k98 p9 hu
   let p11:=nn (fun hu=>k21 hu a0 p10)
   let p12:=fun hu=>k191 p11 hu
   let p13:=nn (fun hu=>k31 p12 p4 hu)
   let p14:=fun hu=>k152 hu p13
   let p15:=nn (fun hu=>k15 hu p0 p14)
   let p16:=fun hu=>k165 hu a3
   let p17:=fun hu=>k95 p9 hu
   let p18:=nn (fun hu=>k16 hu p16 p17)
   let p19:=fun hu=>k159 p18 hu
   let p20:=nn (fun hu=>k20 p19 p1 hu)
   let p21:=fun hu=>k184 p20 hu
   let p22:=nn (fun hu=>k22 hu p7 p21)
   k147 p15 p22
  have k375:c 14 = 1 → c 45 = 1 → c 29 = 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a1
   let p1:=fun hu=>k195 a0 hu
   let p2:=fun hu=>k262 hu a3
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k162 hu p3
   let p5:=fun hu=>k165 hu a2
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k161 p6 hu
   let p8:=nn (fun hu=>k20 hu p0 p7)
   let p9:=fun hu=>k200 hu a2
   let p10:=fun hu=>k198 a0 hu
   let p11:=fun hu=>k311 hu a3
   let p12:=nn (fun hu=>k57 hu p10 p11)
   let p13:=fun hu=>k153 hu p12
   let p14:=fun hu=>k157 hu a1
   let p15:=nn (fun hu=>k15 p13 p14 hu)
   let p16:=fun hu=>k149 p15 hu
   let p17:=nn (fun hu=>k22 hu p9 p16)
   k182 p8 p17
  have k376:c 35 = 2 → c 32 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k41 hu a1 p0)
   let p2:=fun hu=>k278 p1 hu
   let p3:=fun hu=>k354 hu
   let p4:=fun hu=>k216 hu a0
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k213 p5 hu
   k43 p2 p6 a2
  have k377:c 45 = 1 → c 29 = 1 → c 28 ≠ 2 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k375 hu a0 a1 a3
   let p2:=nn (fun hu=>k374 p1 hu a0 a1 a2)
   let p3:=fun hu=>k202 hu p2
   let p4:=fun hu=>k200 hu a1
   let p5:=nn (fun hu=>k22 p3 p4 hu)
   let p6:=fun hu=>k184 hu p5
   let p7:=nn (fun hu=>k20 hu p0 p6)
   let p8:=fun hu=>k185 p7 hu
   let p9:=nn (fun hu=>k37 p8 hu a2)
   let p10:=fun hu=>k103 hu p9
   let p11:=fun hu=>k159 hu p7
   let p12:=fun hu=>k165 hu a1
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k95 hu p13
   let p15:=nn (fun hu=>k4 hu p10 p14)
   let p16:=fun hu=>k99 p15 hu
   let p17:=fun hu=>k169 hu p2
   let p18:=fun hu=>k352 hu
   let p19:=nn (fun hu=>k17 p17 p18 hu)
   let p20:=fun hu=>k168 p19 hu
   let p21:=nn (fun hu=>k24 p16 hu p20)
   let p22:=nn (fun hu=>k372 p15 hu p1 a0 a1)
   k208 p21 p22
  have k378:c 2 = 1 → c 16 ≠ 2 → c 14 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k207 p1 hu
   let p3:=fun hu=>k97 a0 hu
   let p4:=nn (fun hu=>k21 a2 p3 hu)
   let p5:=fun hu=>k193 p4 hu
   k31 p2 a3 p5
  have k379:c 15 = 2 → c 13 ≠ 0 → c 9 ≠ 0 → c 10 ≠ 1 → c 28 ≠ 2 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k20 a1 hu p0)
   let p2:=fun hu=>k186 p1 hu
   let p3:=nn (fun hu=>k37 hu p2 a4)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k235 hu p3
   let p6:=fun hu=>k356 hu
   let p7:=nn (fun hu=>k30 p5 p6 hu)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k149 hu a0
   let p10:=nn (fun hu=>k15 a2 hu p9)
   let p11:=fun hu=>k154 p10 hu
   let p12:=fun hu=>k311 hu a5
   let p13:=nn (fun hu=>k57 hu p11 p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k151 p10 hu
   let p16:=fun hu=>k378 hu p8 p14 p15
   let p17:=nn (fun hu=>k4 p4 p16 hu)
   let p18:=fun hu=>k95 p17 hu
   let p19:=nn (fun hu=>k16 hu a3 p18)
   let p20:=fun hu=>k162 p19 hu
   let p21:=fun hu=>k98 p17 hu
   let p22:=nn (fun hu=>k21 p14 hu p21)
   let p23:=fun hu=>k195 p22 hu
   let p24:=fun hu=>k262 hu a5
   k36 p20 p23 p24
  have k380:c 14 = 1 → c 13 ≠ 0 → c 10 ≠ 1 → c 28 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k97 hu a0
   let p1:=fun hu=>k195 a0 hu
   let p2:=nn (fun hu=>k36 hu p1 a4)
   let p3:=fun hu=>k162 hu p2
   let p4:=nn (fun hu=>k16 p3 a2 hu)
   let p5:=fun hu=>k95 hu p4
   let p6:=nn (fun hu=>k4 hu p0 p5)
   let p7:=fun hu=>k102 p6 hu
   let p8:=fun hu=>k161 p4 hu
   let p9:=nn (fun hu=>k20 a1 hu p8)
   let p10:=fun hu=>k186 p9 hu
   k37 p7 p10 a3
  have k381:c 2 = 0 → c 13 ≠ 0 → c 10 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k93 a0 hu
   let p4:=nn (fun hu=>k16 p3 a2 hu)
   let p5:=fun hu=>k161 p4 hu
   k20 a1 p2 p5
  have k382:c 2 = 1 → c 38 ≠ 0 → c 9 ≠ 0 → c 28 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=fun hu=>k103 a0 hu
   let p2:=nn (fun hu=>k37 hu p1 a3)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k356 hu
   let p5:=nn (fun hu=>k30 p3 p4 hu)
   let p6:=fun hu=>k206 hu p5
   let p7:=nn (fun hu=>k24 hu p0 p6)
   let p8:=fun hu=>k207 p7 hu
   let p9:=fun hu=>k167 hu p7
   let p10:=fun hu=>k352 hu
   let p11:=nn (fun hu=>k17 p9 p10 hu)
   let p12:=fun hu=>k170 p11 hu
   let p13:=nn (fun hu=>k54 a1 hu p12)
   let p14:=fun hu=>k238 hu p13
   let p15:=nn (fun hu=>k31 p8 p14 hu)
   let p16:=fun hu=>k152 hu p15
   let p17:=nn (fun hu=>k15 a2 hu p16)
   let p18:=nn (fun hu=>k378 a0 p6 hu p14)
   let p19:=fun hu=>k197 p18 hu
   let p20:=nn (fun hu=>k57 p19 hu a4)
   k154 p17 p20
  have k383:c 29 = 1 → c 58 = 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 hu a1
   let p1:=fun hu=>k377 hu a0 p0 a2
   let p2:=fun hu=>k326 hu a1
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k156 hu p3
   let p5:=fun hu=>k188 hu p3
   let p6:=fun hu=>k165 hu a0
   let p7:=fun hu=>k262 hu a2
   let p8:=fun hu=>k380 hu p5 p6 p0 p7
   let p9:=fun hu=>k381 hu p5 p6 p0
   let p10:=fun hu=>k200 hu a0
   let p11:=fun hu=>k379 hu p5 p4 p6 p0 a2
   let p12:=nn (fun hu=>k22 hu p10 p11)
   let p13:=fun hu=>k202 p12 hu
   let p14:=fun hu=>k311 hu a2
   let p15:=fun hu=>k382 hu p13 p4 p0 p14
   let p16:=nn (fun hu=>k4 p9 p15 hu)
   let p17:=fun hu=>k98 p16 hu
   let p18:=nn (fun hu=>k21 hu p8 p17)
   let p19:=fun hu=>k197 p18 hu
   let p20:=nn (fun hu=>k57 p19 hu p14)
   let p21:=fun hu=>k154 hu p20
   let p22:=fun hu=>k191 p18 hu
   let p23:=fun hu=>k369 p16 hu p8
   let p24:=nn (fun hu=>k54 p13 hu p23)
   let p25:=fun hu=>k238 hu p24
   let p26:=nn (fun hu=>k31 p22 p25 hu)
   let p27:=fun hu=>k152 hu p26
   k15 p4 p21 p27
  have k384:c 42 = 0 → c 30 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k131 hu a0
   let p2:=nn (fun hu=>k12 p1 hu a2)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k267 hu a0
   let p5:=nn (fun hu=>k39 p4 a1 hu)
   let p6:=fun hu=>k140 hu p5
   k13 p0 p3 p6
  have k385:c 54 = 2 → c 31 ≠ 2 → c 26 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k35 hu a2 p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k340 hu a0
   let p4:=nn (fun hu=>k64 a3 hu p3)
   let p5:=fun hu=>k276 hu p4
   k40 p2 p5 a1
  have k386:c 36 = 2 → c 19 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k27 hu a1 p0)
   let p2:=fun hu=>k221 p1 hu
   let p3:=fun hu=>k349 hu
   let p4:=fun hu=>k89 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k90 p5 hu
   k55 p2 p6 a2
  have k387:c 54 = 0 → c 12 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k301 hu a0
   let p2:=nn (fun hu=>k49 p1 hu a2)
   let p3:=fun hu=>k299 p2 hu
   let p4:=fun hu=>k179 hu a0
   let p5:=nn (fun hu=>k18 p4 a1 hu)
   let p6:=fun hu=>k176 p5 hu
   k61 p0 p3 p6
  have k388:c 54 = 1 → c 36 ≠ 2 → c 49 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k49 hu p0 a1)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k339 hu a0
   let p4:=nn (fun hu=>k64 a2 p3 hu)
   let p5:=fun hu=>k226 hu p4
   k27 p2 a3 p5
  have k389:c 37 = 1 → c 54 ≠ 1 → c 36 ≠ 2 → c 49 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k387 hu p1 a2
   let p3:=nn (fun hu=>k69 p2 a1 hu)
   let p4:=fun hu=>k259 hu p3
   let p5:=nn (fun hu=>k35 hu p0 p4)
   let p6:=fun hu=>k242 hu p5
   let p7:=fun hu=>k124 hu a0
   let p8:=fun hu=>k368 hu a4 p7
   let p9:=nn (fun hu=>k32 p6 hu p8)
   let p10:=fun hu=>k358 hu
   let p11:=nn (fun hu=>k385 p3 hu p0 a3)
   let p12:=fun hu=>k249 hu p11
   let p13:=nn (fun hu=>k34 p10 hu p12)
   k240 p9 p13
  have k390:c 47 = 0 → c 55 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k333 a0 hu
   let p2:=nn (fun hu=>k71 p1 hu a1)
   let p3:=fun hu=>k233 hu p2
   let p4:=fun hu=>k327 a0 hu
   let p5:=nn (fun hu=>k67 p4 a2 hu)
   let p6:=fun hu=>k232 hu p5
   k29 p0 p3 p6
  have k391:c 23 = 1 → c 54 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k34 p0 p1 hu)
   let p3:=fun hu=>k243 a0 hu
   let p4:=nn (fun hu=>k385 a1 hu p3 a2)
   k249 p2 p4
  have k392:c 55 = 2 → c 12 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k50 hu a2 p0)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k348 hu a0
   let p5:=nn (fun hu=>k66 p3 hu p4)
   let p6:=fun hu=>k177 hu p5
   k18 p2 p6 a1
  have k393:c 54 = 2 → c 37 ≠ 1 → c 49 ≠ 0 → c 52 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k391 hu a0 a2
   let p1:=fun hu=>k119 hu a4
   let p2:=fun hu=>k181 hu a0
   let p3:=fun hu=>k392 hu p2 a1
   let p4:=fun hu=>k390 hu p3 a3
   let p5:=fun hu=>k332 hu a4
   let p6:=nn (fun hu=>k62 p4 hu p5)
   let p7:=fun hu=>k127 hu p6
   let p8:=fun hu=>k368 hu p1 p7
   let p9:=nn (fun hu=>k32 hu p0 p8)
   let p10:=fun hu=>k120 hu p9
   let p11:=nn (fun hu=>k9 p10 p7 hu)
   let p12:=fun hu=>k334 p6 hu
   let p13:=nn (fun hu=>k71 hu p12 p3)
   let p14:=fun hu=>k304 hu p13
   let p15:=nn (fun hu=>k50 p14 a1 hu)
   k125 p11 p15
  have k394:c 35 = 0 → c 50 = 1 → c 53 = 2 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a1
   let p1:=fun hu=>k138 hu a3
   let p2:=fun hu=>k384 hu p0 p1
   let p3:=fun hu=>k281 hu a0
   let p4:=fun hu=>k288 hu a1
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k286 p5 hu
   let p7:=nn (fun hu=>k58 p2 hu p6)
   let p8:=fun hu=>k132 hu p7
   let p9:=nn (fun hu=>k12 hu p8 p1)
   let p10:=fun hu=>k134 p9 hu
   let p11:=fun hu=>k296 a0 hu
   let p12:=fun hu=>k317 p7 hu
   let p13:=nn (fun hu=>k59 p11 p12 hu)
   let p14:=fun hu=>k321 p13 hu
   let p15:=nn (fun hu=>k73 p10 hu p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=fun hu=>k309 hu p13
   let p18:=fun hu=>k386 hu p16 p17
   let p19:=fun hu=>k84 hu p15
   let p20:=fun hu=>k87 hu a3
   let p21:=nn (fun hu=>k2 hu p19 p20)
   let p22:=fun hu=>k80 p21 hu
   let p23:=fun hu=>k388 hu p18 p22 p16
   let p24:=fun hu=>k119 hu a2
   let p25:=fun hu=>k389 hu p23 p18 p22 p24
   let p26:=fun hu=>k342 a1 hu
   let p27:=fun hu=>k393 hu p25 p22 p26 a2
   let p28:=nn (fun hu=>k69 hu p23 p27)
   let p29:=nn (fun hu=>k387 p28 hu p18)
   let p30:=fun hu=>k19 p29 hu
   let p31:=fun hu=>k392 hu p30 p25
   let p32:=fun hu=>k390 hu p31 p26
   let p33:=fun hu=>k332 hu a2
   let p34:=nn (fun hu=>k62 p32 hu p33)
   let p35:=fun hu=>k127 hu p34
   let p36:=fun hu=>k334 p34 hu
   let p37:=nn (fun hu=>k71 hu p36 p31)
   let p38:=fun hu=>k304 hu p37
   let p39:=nn (fun hu=>k50 p38 p25 hu)
   let p40:=fun hu=>k125 hu p39
   let p41:=nn (fun hu=>k9 hu p35 p40)
   let p42:=fun hu=>k120 p41 hu
   let p43:=fun hu=>k257 hu p28
   let p44:=fun hu=>k256 hu p39
   let p45:=nn (fun hu=>k35 p43 hu p44)
   let p46:=fun hu=>k243 hu p45
   let p47:=fun hu=>k368 hu p24 p35
   k32 p42 p46 p47
  have k395:c 19 = 1 → c 39 ≠ 2 → c 43 ≠ 1 → c 42 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=fun hu=>k222 a0 hu
   let p2:=nn (fun hu=>k55 hu p1 a1)
   let p3:=fun hu=>k307 p2 hu
   let p4:=nn (fun hu=>k59 p3 a2 hu)
   let p5:=fun hu=>k321 p4 hu
   let p6:=nn (fun hu=>k73 hu p0 p5)
   let p7:=fun hu=>k134 hu p6
   let p8:=fun hu=>k318 hu p4
   let p9:=nn (fun hu=>k58 a3 hu p8)
   let p10:=fun hu=>k132 hu p9
   k12 p7 p10 a4
  have k396:c 49 ≠ 0 → c 54 ≠ 2 → c 36 ≠ 2 → c 19 ≠ 1 → c 52 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k388 hu a2 a0 a3
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=nn (fun hu=>k387 p1 hu a2)
   let p3:=fun hu=>k19 p2 hu
   let p4:=fun hu=>k119 hu a5
   let p5:=fun hu=>k389 hu p0 a2 a0 p4
   let p6:=fun hu=>k392 hu p3 p5
   let p7:=fun hu=>k390 hu p6 a4
   let p8:=fun hu=>k332 hu a5
   let p9:=nn (fun hu=>k62 p7 hu p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k334 p9 hu
   let p12:=nn (fun hu=>k71 hu p11 p6)
   let p13:=fun hu=>k304 hu p12
   let p14:=nn (fun hu=>k50 p13 p5 hu)
   let p15:=fun hu=>k125 hu p14
   let p16:=nn (fun hu=>k9 hu p10 p15)
   let p17:=fun hu=>k120 p16 hu
   let p18:=fun hu=>k257 hu p1
   let p19:=fun hu=>k256 hu p14
   let p20:=nn (fun hu=>k35 p18 hu p19)
   let p21:=fun hu=>k243 hu p20
   let p22:=fun hu=>k368 hu p4 p10
   k32 p17 p21 p22
  have k397:c 56 = 0 → c 43 ≠ 1 → c 42 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 hu a0
   let p1:=nn (fun hu=>k12 p0 hu a3)
   let p2:=fun hu=>k132 p1 hu
   let p3:=fun hu=>k319 hu a0
   let p4:=nn (fun hu=>k59 p3 a1 hu)
   let p5:=fun hu=>k318 hu p4
   k58 a2 p2 p5
  have k398:c 49 ≠ 0 → c 36 ≠ 2 → c 19 ≠ 1 → c 52 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k388 hu a1 a0 a2
   let p1:=fun hu=>k119 hu a4
   let p2:=fun hu=>k389 hu p0 a1 a0 p1
   let p3:=fun hu=>k393 hu p2 a0 a3 a4
   k396 a0 p3 a1 a2 a3 a4
  have k399:c 50 = 1 → c 53 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu a0 a1 a3
   let p1:=fun hu=>k288 hu a0
   let p2:=fun hu=>k294 hu a1
   let p3:=fun hu=>k376 hu p1 p2
   let p4:=nn (fun hu=>k47 p0 hu p3)
   let p5:=fun hu=>k297 p4 hu
   let p6:=fun hu=>k273 hu a0
   let p7:=fun hu=>k138 hu a3
   let p8:=fun hu=>k384 hu p6 p7
   let p9:=fun hu=>k397 hu p5 p8 p7
   let p10:=fun hu=>k105 hu p4
   let p11:=nn (fun hu=>k5 a2 p10 hu)
   let p12:=fun hu=>k109 p11 hu
   let p13:=fun hu=>k395 hu p12 p5 p8 p7
   let p14:=fun hu=>k386 hu p13 p12
   let p15:=fun hu=>k342 a0 hu
   let p16:=nn (fun hu=>k398 hu p14 p13 p15 a1)
   let p17:=fun hu=>k80 hu p16
   let p18:=fun hu=>k87 hu a3
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k84 p19 hu
   let p21:=fun hu=>k224 hu p16
   let p22:=nn (fun hu=>k27 p21 p13 hu)
   let p23:=fun hu=>k229 p22 hu
   k73 p9 p20 p23
  have k400:c 26 = 0 → c 37 ≠ 1 → c 5 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a3)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k254 a0 hu
   let p4:=nn (fun hu=>k50 p3 a1 hu)
   let p5:=fun hu=>k125 hu p4
   k9 a2 p2 p5
  have k401:c 49 = 0 → c 43 ≠ 1 → c 42 ≠ 0 → c 53 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k399 hu a3 a4 a5
   let p1:=fun hu=>k346 hu a3
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k272 hu p2
   let p6:=fun hu=>k138 hu a5
   let p7:=fun hu=>k397 hu a1 a2 p6
   let p8:=fun hu=>k80 hu a0
   let p9:=fun hu=>k87 hu a5
   let p10:=nn (fun hu=>k2 p8 hu p9)
   let p11:=fun hu=>k84 p10 hu
   let p12:=nn (fun hu=>k73 p7 p11 hu)
   let p13:=fun hu=>k321 hu p12
   let p14:=nn (fun hu=>k59 hu a1 p13)
   let p15:=fun hu=>k296 hu p14
   let p16:=fun hu=>k224 hu a0
   let p17:=fun hu=>k229 hu p12
   let p18:=nn (fun hu=>k27 p16 hu p17)
   let p19:=nn (fun hu=>k395 p18 hu a1 a2 p6)
   let p20:=fun hu=>k109 hu p19
   let p21:=nn (fun hu=>k5 a4 hu p20)
   let p22:=fun hu=>k105 p21 hu
   let p23:=nn (fun hu=>k47 p15 p22 hu)
   let p24:=fun hu=>k294 hu a3
   let p25:=nn (fun hu=>k376 p23 hu p24)
   let p26:=fun hu=>k285 p25 hu
   let p27:=nn (fun hu=>k58 a2 p26 hu)
   let p28:=fun hu=>k269 hu p27
   let p29:=nn (fun hu=>k39 p5 hu p28)
   let p30:=fun hu=>k270 p29 hu
   let p31:=nn (fun hu=>k63 p4 p30 hu)
   let p32:=fun hu=>k337 p31 hu
   let p33:=nn (fun hu=>k67 p3 hu p32)
   let p34:=fun hu=>k328 hu p33
   let p35:=fun hu=>k332 hu a3
   let p36:=nn (fun hu=>k62 hu p34 p35)
   let p37:=fun hu=>k333 p36 hu
   let p38:=fun hu=>k355 hu
   let p39:=fun hu=>k231 hu p33
   let p40:=nn (fun hu=>k29 p38 p39 hu)
   let p41:=fun hu=>k234 p40 hu
   let p42:=nn (fun hu=>k71 p37 hu p41)
   let p43:=fun hu=>k305 hu p42
   let p44:=fun hu=>k126 hu p36
   let p45:=fun hu=>k358 hu
   let p46:=fun hu=>k275 hu a0
   let p47:=fun hu=>k357 hu
   let p48:=fun hu=>k78 p10 hu
   let p49:=nn (fun hu=>k33 p47 p48 hu)
   let p50:=fun hu=>k246 p49 hu
   let p51:=nn (fun hu=>k40 p46 hu p50)
   let p52:=fun hu=>k248 hu p51
   let p53:=nn (fun hu=>k34 p45 p52 hu)
   let p54:=fun hu=>k241 hu p53
   let p55:=fun hu=>k400 hu p43 p44 p54
   let p56:=fun hu=>k252 hu p51
   let p57:=nn (fun hu=>k35 p55 p56 hu)
   let p58:=fun hu=>k256 p57 hu
   let p59:=nn (fun hu=>k50 hu p43 p58)
   let p60:=fun hu=>k172 hu p59
   let p61:=fun hu=>k338 a0 hu
   let p62:=fun hu=>k259 p57 hu
   let p63:=nn (fun hu=>k69 p61 hu p62)
   let p64:=fun hu=>k180 hu p63
   let p65:=fun hu=>k363 hu
   let p66:=fun hu=>k347 hu p42
   let p67:=nn (fun hu=>k66 p65 p66 hu)
   let p68:=fun hu=>k178 hu p67
   k18 p60 p64 p68
  have k402:c 55 = 1 → c 12 ≠ 0 → c 47 = 0 → c 49 ≠ 0 → c 43 ≠ 1 → c 42 ≠ 0 → c 50 = 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k272 hu a6
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k72 a0 hu
   let p4:=nn (fun hu=>k390 a2 p3 hu)
   let p5:=fun hu=>k336 hu p4
   let p6:=nn (fun hu=>k63 p2 p5 hu)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k39 p1 hu p7)
   let p9:=fun hu=>k268 p8 hu
   let p10:=nn (fun hu=>k58 a5 p9 hu)
   let p11:=fun hu=>k318 p10 hu
   let p12:=nn (fun hu=>k59 hu a4 p11)
   let p13:=fun hu=>k307 hu p12
   let p14:=fun hu=>k296 hu p12
   let p15:=fun hu=>k287 hu a6
   let p16:=fun hu=>k286 hu p10
   let p17:=nn (fun hu=>k41 p15 hu p16)
   let p18:=fun hu=>k282 p17 hu
   let p19:=nn (fun hu=>k47 p14 p18 hu)
   let p20:=fun hu=>k106 hu p19
   let p21:=nn (fun hu=>k5 a7 hu p20)
   let p22:=fun hu=>k108 p21 hu
   let p23:=nn (fun hu=>k55 p13 p22 hu)
   let p24:=fun hu=>k91 hu p23
   let p25:=nn (fun hu=>k3 p0 hu p24)
   let p26:=fun hu=>k88 p25 hu
   let p27:=fun hu=>k361 hu
   let p28:=fun hu=>k363 hu
   let p29:=fun hu=>k347 hu a0
   let p30:=nn (fun hu=>k66 p28 p29 hu)
   let p31:=fun hu=>k178 hu p30
   let p32:=nn (fun hu=>k18 a1 hu p31)
   let p33:=fun hu=>k175 p32 hu
   let p34:=nn (fun hu=>k61 p27 p33 hu)
   let p35:=fun hu=>k300 hu p34
   let p36:=nn (fun hu=>k49 hu p26 p35)
   let p37:=fun hu=>k218 hu p36
   let p38:=fun hu=>k223 hu p23
   let p39:=nn (fun hu=>k27 p37 hu p38)
   let p40:=fun hu=>k225 p39 hu
   let p41:=fun hu=>k301 p36 hu
   let p42:=fun hu=>k180 p32 hu
   let p43:=nn (fun hu=>k69 p41 p42 hu)
   let p44:=fun hu=>k340 hu p43
   k64 a3 p40 p44
  have k403:c 39 = 2 → c 35 ≠ 2 → c 43 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=nn (fun hu=>k59 hu a2 p0)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k5 a3 hu p3)
   let p5:=fun hu=>k105 p4 hu
   k47 p2 p5 a1
  have k404:c 52 ≠ 1 → c 49 ≠ 0 → c 43 ≠ 1 → c 42 ≠ 0 → c 52 ≠ 0 → c 30 ≠ 0 → c 53 = 2 → c 3 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k362 hu
   let p1:=nn (fun hu=>k67 a4 a0 hu)
   let p2:=fun hu=>k337 hu p1
   let p3:=nn (fun hu=>k63 p0 hu p2)
   let p4:=fun hu=>k270 hu p3
   let p5:=nn (fun hu=>k39 a5 p4 hu)
   let p6:=fun hu=>k269 p5 hu
   let p7:=nn (fun hu=>k58 a3 hu p6)
   let p8:=fun hu=>k285 hu p7
   let p9:=fun hu=>k294 hu a6
   let p10:=fun hu=>k376 hu p8 p9
   let p11:=fun hu=>k403 hu p10 a2 a7
   let p12:=fun hu=>k395 hu p11 a2 a3 a8
   let p13:=nn (fun hu=>k398 a1 hu p12 a0 a6)
   k386 p13 p12 p11
  have k405:c 54 = 1 → c 26 ≠ 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k258 hu a0
   let p2:=nn (fun hu=>k35 hu p1 a1)
   let p3:=fun hu=>k251 p2 hu
   let p4:=fun hu=>k339 hu a0
   let p5:=nn (fun hu=>k64 a4 p4 hu)
   let p6:=fun hu=>k277 hu p5
   let p7:=nn (fun hu=>k40 p3 hu p6)
   let p8:=fun hu=>k248 hu p7
   let p9:=nn (fun hu=>k400 p2 a3 a2 hu)
   let p10:=fun hu=>k241 p9 hu
   k34 p0 p8 p10
  have k406:c 54 = 2 → c 36 ≠ 1 → c 19 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k49 hu a1 p0)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k340 hu a0
   let p4:=nn (fun hu=>k64 a3 hu p3)
   let p5:=fun hu=>k225 hu p4
   k27 p2 p5 a2
  have k407:c 37 ≠ 1 → c 54 = 1 → c 37 ≠ 0 → c 5 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k50 a2 a0 hu)
   let p1:=fun hu=>k256 hu p0
   k405 a1 p1 a3 a0 a4
  have k408:c 43 ≠ 1 → c 42 ≠ 0 → c 53 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k399 hu a2 a3 a4
   let p2:=fun hu=>k346 hu a2
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k362 hu
   let p6:=fun hu=>k401 hu a0 a1 a2 a3 a4
   let p7:=fun hu=>k341 p3 hu
   let p8:=fun hu=>k138 hu a4
   let p9:=nn (fun hu=>k404 hu p6 a0 a1 p7 p4 a2 a3 p8)
   let p10:=fun hu=>k336 hu p9
   let p11:=nn (fun hu=>k63 p5 p10 hu)
   let p12:=fun hu=>k271 hu p11
   let p13:=nn (fun hu=>k39 p4 hu p12)
   let p14:=fun hu=>k268 p13 hu
   let p15:=nn (fun hu=>k58 a1 p14 hu)
   let p16:=fun hu=>k318 p15 hu
   let p17:=nn (fun hu=>k59 hu a0 p16)
   let p18:=fun hu=>k307 hu p17
   let p19:=fun hu=>k296 hu p17
   let p20:=fun hu=>k287 hu p3
   let p21:=fun hu=>k286 hu p15
   let p22:=nn (fun hu=>k41 p20 hu p21)
   let p23:=fun hu=>k282 p22 hu
   let p24:=nn (fun hu=>k47 p19 p23 hu)
   let p25:=fun hu=>k106 hu p24
   let p26:=nn (fun hu=>k5 a3 hu p25)
   let p27:=fun hu=>k108 p26 hu
   let p28:=nn (fun hu=>k55 p18 p27 hu)
   let p29:=fun hu=>k91 hu p28
   let p30:=nn (fun hu=>k3 p0 hu p29)
   let p31:=fun hu=>k328 hu p9
   let p32:=fun hu=>k332 hu a2
   let p33:=nn (fun hu=>k62 hu p31 p32)
   let p34:=fun hu=>k333 p33 hu
   let p35:=fun hu=>k355 hu
   let p36:=fun hu=>k231 hu p9
   let p37:=nn (fun hu=>k29 p35 p36 hu)
   let p38:=fun hu=>k234 p37 hu
   let p39:=nn (fun hu=>k71 p34 hu p38)
   let p40:=nn (fun hu=>k402 p39 hu p33 p6 a0 a1 p3 a3)
   let p41:=fun hu=>k179 p40 hu
   let p42:=fun hu=>k305 hu p39
   let p43:=fun hu=>k172 p40 hu
   let p44:=fun hu=>k126 hu p33
   let p45:=fun hu=>k407 p42 hu p43 p44 p6
   let p46:=nn (fun hu=>k69 p41 p45 hu)
   let p47:=fun hu=>k223 hu p28
   let p48:=nn (fun hu=>k406 p46 hu p47 p6)
   k88 p30 p48
  have k409:c 54 = 1 → c 49 ≠ 0 → c 12 ≠ 2 → c 37 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k18 hu p0 a2)
   let p2:=nn (fun hu=>k407 a3 a0 hu a4 a1)
   k172 p1 p2
  have k410:c 19 = 2 → c 49 ≠ 0 → c 56 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k73 hu a2 p0)
   let p2:=fun hu=>k83 hu p1
   let p3:=fun hu=>k226 a0 hu
   let p4:=nn (fun hu=>k64 a1 hu p3)
   let p5:=fun hu=>k81 hu p4
   k2 p2 p5 a3
  have k411:c 19 = 0 → c 36 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k218 a0 hu
   let p2:=nn (fun hu=>k49 p1 hu a1)
   let p3:=fun hu=>k88 hu p2
   let p4:=fun hu=>k221 a0 hu
   let p5:=nn (fun hu=>k55 p4 a2 hu)
   let p6:=fun hu=>k91 hu p5
   k3 p0 p3 p6
  have k412:c 36 ≠ 2 → c 19 ≠ 2 → c 54 ≠ 1 → c 49 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k411 hu a0 a4
   let p1:=nn (fun hu=>k27 p0 hu a1)
   let p2:=fun hu=>k219 p1 hu
   let p3:=nn (fun hu=>k49 hu p2 a0)
   let p4:=fun hu=>k406 hu p2 a1 a3
   let p5:=nn (fun hu=>k69 hu a2 p4)
   k301 p3 p5
  have k413:c 49 ≠ 0 → c 12 ≠ 2 → c 37 ≠ 1 → c 5 ≠ 0 → c 56 ≠ 1 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k409 hu a0 a1 a2 a3
   let p1:=fun hu=>k410 hu a0 a4 a6
   let p2:=nn (fun hu=>k412 hu p1 p0 a0 a5)
   let p3:=fun hu=>k303 p2 hu
   let p4:=nn (fun hu=>k69 hu p0 p3)
   let p5:=fun hu=>k179 hu p4
   let p6:=fun hu=>k361 hu
   let p7:=fun hu=>k300 p2 hu
   let p8:=nn (fun hu=>k61 p6 hu p7)
   let p9:=fun hu=>k175 hu p8
   k18 p5 p9 a1
  have k414:c 12 ≠ 2 → c 37 ≠ 1 → c 0 ≠ 2 → c 5 ≠ 0 → c 56 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k358 hu
   let p1:=nn (fun hu=>k413 hu a0 a1 a3 a4 a5 a2)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k357 hu
   let p4:=fun hu=>k80 hu p1
   let p5:=nn (fun hu=>k2 p4 hu a2)
   let p6:=fun hu=>k78 p5 hu
   let p7:=nn (fun hu=>k33 p3 p6 hu)
   let p8:=fun hu=>k246 p7 hu
   let p9:=nn (fun hu=>k40 p2 hu p8)
   let p10:=fun hu=>k248 hu p9
   let p11:=nn (fun hu=>k34 p0 p10 hu)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k400 hu a1 a3 p12
   let p14:=fun hu=>k252 hu p9
   let p15:=nn (fun hu=>k35 p13 p14 hu)
   let p16:=fun hu=>k256 p15 hu
   let p17:=nn (fun hu=>k50 hu a1 p16)
   let p18:=fun hu=>k172 hu p17
   let p19:=fun hu=>k338 p1 hu
   let p20:=fun hu=>k259 p15 hu
   let p21:=nn (fun hu=>k69 p19 hu p20)
   let p22:=fun hu=>k180 hu p21
   k18 p18 p22 a0
  have k415:c 42 ≠ 0 → c 53 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k399 hu a1 a2 a3
   let p1:=fun hu=>k346 hu a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k272 hu p2
   let p6:=nn (fun hu=>k408 hu a0 a1 a2 a3)
   let p7:=fun hu=>k317 hu p6
   let p8:=nn (fun hu=>k58 a0 p7 hu)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k39 p5 hu p9)
   let p11:=fun hu=>k270 p10 hu
   let p12:=nn (fun hu=>k63 p4 p11 hu)
   let p13:=fun hu=>k337 p12 hu
   let p14:=nn (fun hu=>k67 p3 hu p13)
   let p15:=fun hu=>k328 hu p14
   let p16:=fun hu=>k332 hu a1
   let p17:=nn (fun hu=>k62 hu p15 p16)
   let p18:=fun hu=>k333 p17 hu
   let p19:=fun hu=>k355 hu
   let p20:=fun hu=>k231 hu p14
   let p21:=nn (fun hu=>k29 p19 p20 hu)
   let p22:=fun hu=>k234 p21 hu
   let p23:=nn (fun hu=>k71 p18 hu p22)
   let p24:=fun hu=>k305 hu p23
   let p25:=fun hu=>k87 hu a3
   let p26:=fun hu=>k126 hu p17
   let p27:=fun hu=>k320 p6 hu
   let p28:=fun hu=>k308 hu p6
   let p29:=nn (fun hu=>k414 hu p24 p25 p26 p27 p28)
   let p30:=fun hu=>k363 hu
   let p31:=fun hu=>k347 hu p23
   let p32:=nn (fun hu=>k66 p30 p31 hu)
   k178 p29 p32
  have k416:c 53 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu a0 a1 a2
   let p1:=fun hu=>k346 hu a0
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k362 hu
   let p5:=nn (fun hu=>k415 hu a0 a1 a2)
   let p6:=fun hu=>k138 hu a2
   let p7:=nn (fun hu=>k384 p5 hu p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k63 p4 p8 hu)
   let p10:=fun hu=>k337 p9 hu
   let p11:=nn (fun hu=>k67 p3 hu p10)
   let p12:=fun hu=>k328 hu p11
   let p13:=fun hu=>k332 hu a0
   let p14:=nn (fun hu=>k62 hu p12 p13)
   let p15:=fun hu=>k333 p14 hu
   let p16:=fun hu=>k355 hu
   let p17:=fun hu=>k231 hu p11
   let p18:=nn (fun hu=>k29 p16 p17 hu)
   let p19:=fun hu=>k234 p18 hu
   let p20:=nn (fun hu=>k71 p15 hu p19)
   let p21:=fun hu=>k305 hu p20
   let p22:=fun hu=>k126 hu p14
   let p23:=fun hu=>k358 hu
   let p24:=fun hu=>k131 hu p5
   let p25:=nn (fun hu=>k12 p24 hu p6)
   let p26:=fun hu=>k135 p25 hu
   let p27:=fun hu=>k316 p5 hu
   let p28:=fun hu=>k363 hu
   let p29:=fun hu=>k347 hu p20
   let p30:=nn (fun hu=>k66 p28 p29 hu)
   let p31:=fun hu=>k178 hu p30
   let p32:=fun hu=>k87 hu a2
   let p33:=nn (fun hu=>k414 p31 p21 p32 p22 p26 hu)
   let p34:=fun hu=>k308 p33 hu
   let p35:=nn (fun hu=>k59 p27 p34 hu)
   let p36:=fun hu=>k321 p35 hu
   let p37:=nn (fun hu=>k73 hu p26 p36)
   let p38:=fun hu=>k227 hu p37
   let p39:=fun hu=>k222 hu p33
   let p40:=nn (fun hu=>k27 p38 p39 hu)
   let p41:=nn (fun hu=>k410 p40 hu p26 p32)
   let p42:=fun hu=>k275 hu p41
   let p43:=fun hu=>k357 hu
   let p44:=fun hu=>k83 hu p37
   let p45:=nn (fun hu=>k2 p44 hu p32)
   let p46:=fun hu=>k78 p45 hu
   let p47:=nn (fun hu=>k33 p43 p46 hu)
   let p48:=fun hu=>k246 p47 hu
   let p49:=nn (fun hu=>k40 p42 hu p48)
   let p50:=fun hu=>k248 hu p49
   let p51:=nn (fun hu=>k34 p23 p50 hu)
   let p52:=fun hu=>k241 hu p51
   let p53:=fun hu=>k400 hu p21 p22 p52
   let p54:=fun hu=>k252 hu p49
   let p55:=nn (fun hu=>k35 p53 p54 hu)
   let p56:=fun hu=>k256 p55 hu
   let p57:=nn (fun hu=>k50 hu p21 p56)
   let p58:=fun hu=>k172 hu p57
   let p59:=fun hu=>k338 p41 hu
   let p60:=fun hu=>k259 p55 hu
   let p61:=nn (fun hu=>k69 p59 hu p60)
   let p62:=fun hu=>k180 hu p61
   k18 p58 p62 p31
  have k417:c 56 = 0 → c 12 ≠ 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 56 ≠ 1 → c 19 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k227 hu a0
   let p2:=nn (fun hu=>k27 p1 a5 hu)
   let p3:=nn (fun hu=>k410 p2 hu a4 a6)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k357 hu
   let p6:=fun hu=>k83 hu a0
   let p7:=nn (fun hu=>k2 p6 hu a6)
   let p8:=fun hu=>k78 p7 hu
   let p9:=nn (fun hu=>k33 p5 p8 hu)
   let p10:=fun hu=>k246 p9 hu
   let p11:=nn (fun hu=>k40 p4 hu p10)
   let p12:=fun hu=>k248 hu p11
   let p13:=nn (fun hu=>k34 p0 p12 hu)
   let p14:=fun hu=>k241 hu p13
   let p15:=fun hu=>k400 hu a3 a2 p14
   let p16:=fun hu=>k252 hu p11
   let p17:=nn (fun hu=>k35 p15 p16 hu)
   let p18:=fun hu=>k256 p17 hu
   let p19:=nn (fun hu=>k50 hu a3 p18)
   let p20:=fun hu=>k172 hu p19
   let p21:=fun hu=>k338 p3 hu
   let p22:=fun hu=>k259 p17 hu
   let p23:=nn (fun hu=>k69 p21 hu p22)
   let p24:=fun hu=>k180 hu p23
   k18 p20 p24 a1
  have k418:c 47 = 0 → c 33 ≠ 2 → c 32 ≠ 1 → c 42 ≠ 0 → c 55 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k390 a0 a4 hu)
   let p1:=fun hu=>k342 hu p0
   let p2:=fun hu=>k330 a0 hu
   let p3:=nn (fun hu=>k68 p2 hu a5)
   let p4:=fun hu=>k293 hu p3
   let p5:=nn (fun hu=>k43 hu p4 a1)
   let p6:=fun hu=>k278 hu p5
   let p7:=nn (fun hu=>k41 p6 a2 hu)
   let p8:=fun hu=>k289 p7 hu
   let p9:=nn (fun hu=>k65 hu p1 p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k286 p7 hu
   let p12:=nn (fun hu=>k58 a3 hu p11)
   let p13:=fun hu=>k268 hu p12
   let p14:=fun hu=>k362 hu
   let p15:=fun hu=>k336 hu p0
   let p16:=nn (fun hu=>k63 p14 p15 hu)
   let p17:=fun hu=>k271 hu p16
   k39 p10 p13 p17
  have k419:c 33 = 1 → c 4 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k290 a0 hu
   let p5:=nn (fun hu=>k46 p3 p4 hu)
   let p6:=fun hu=>k116 hu p5
   k6 p2 a1 p6
  have k420:c 52 = 1 → c 47 ≠ 0 → c 33 ≠ 2 → c 32 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k342 hu a0
   let p1:=fun hu=>k328 hu a0
   let p2:=nn (fun hu=>k62 a1 p1 hu)
   let p3:=fun hu=>k128 hu p2
   let p4:=nn (fun hu=>k9 a5 hu p3)
   let p5:=fun hu=>k111 hu p4
   let p6:=fun hu=>k419 hu p5 a6
   let p7:=nn (fun hu=>k43 hu p6 a2)
   let p8:=fun hu=>k278 hu p7
   let p9:=nn (fun hu=>k41 p8 a3 hu)
   let p10:=fun hu=>k289 p9 hu
   let p11:=nn (fun hu=>k65 hu p0 p10)
   let p12:=fun hu=>k272 hu p11
   let p13:=fun hu=>k286 p9 hu
   let p14:=nn (fun hu=>k58 a4 hu p13)
   let p15:=fun hu=>k268 hu p14
   let p16:=fun hu=>k362 hu
   let p17:=fun hu=>k336 hu a0
   let p18:=nn (fun hu=>k63 p16 p17 hu)
   let p19:=fun hu=>k271 hu p18
   k39 p12 p15 p19
  have k421:c 33 = 0 → c 52 ≠ 1 → c 47 ≠ 0 → c 32 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a4)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k278 hu a0
   let p4:=nn (fun hu=>k41 p3 a3 hu)
   let p5:=fun hu=>k289 p4 hu
   let p6:=nn (fun hu=>k65 hu p2 p5)
   let p7:=fun hu=>k341 p6 hu
   let p8:=fun hu=>k331 hu p1
   let p9:=nn (fun hu=>k62 a2 p8 hu)
   let p10:=fun hu=>k329 p9 hu
   k67 p7 a1 p10
  have k422:c 12 ≠ 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 56 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 1 → c 53 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k417 hu a0 a1 a2 a3 a6 a8
   let p2:=nn (fun hu=>k73 p1 a3 hu)
   let p3:=fun hu=>k321 hu p2
   let p4:=nn (fun hu=>k59 hu a5 p3)
   let p5:=fun hu=>k296 hu p4
   let p6:=nn (fun hu=>k47 p5 hu a4)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k26 p0 p7 hu)
   let p9:=fun hu=>k214 p8 hu
   let p10:=fun hu=>k282 hu p6
   let p11:=fun hu=>k316 hu p4
   let p12:=fun hu=>k392 hu a0 a2
   let p13:=fun hu=>k418 hu p9 p10 p11 p12 a7
   let p14:=fun hu=>k420 hu p13 p9 p10 p11 a1 a7
   let p15:=fun hu=>k421 hu p14 p13 p10 a7
   let p16:=nn (fun hu=>k43 p15 hu p9)
   let p17:=nn (fun hu=>k419 p16 hu a7)
   let p18:=fun hu=>k111 p17 hu
   let p19:=nn (fun hu=>k9 a1 p18 hu)
   let p20:=fun hu=>k125 p19 hu
   let p21:=nn (fun hu=>k50 hu a2 p20)
   let p22:=fun hu=>k304 p21 hu
   let p23:=fun hu=>k128 p19 hu
   let p24:=nn (fun hu=>k62 p13 hu p23)
   let p25:=fun hu=>k334 p24 hu
   k71 p22 p25 p12
  have k423:c 5 ≠ 0 → c 37 ≠ 1 → c 56 ≠ 1 → c 35 ≠ 2 → c 36 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 1 → c 53 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k355 hu
   let p2:=fun hu=>k87 hu a8
   let p3:=nn (fun hu=>k422 hu a0 a1 a2 a3 a5 a6 a7 p2)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k50 hu a1 p4)
   let p6:=fun hu=>k304 p5 hu
   let p7:=fun hu=>k363 hu
   let p8:=fun hu=>k178 p3 hu
   let p9:=nn (fun hu=>k66 p7 hu p8)
   let p10:=fun hu=>k347 p9 hu
   let p11:=nn (fun hu=>k71 p6 p10 hu)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k29 p1 hu p12)
   let p14:=fun hu=>k231 p13 hu
   let p15:=fun hu=>k362 hu
   let p16:=fun hu=>k361 hu
   let p17:=fun hu=>k176 p3 hu
   let p18:=nn (fun hu=>k61 p16 hu p17)
   let p19:=fun hu=>k299 hu p18
   let p20:=nn (fun hu=>k49 hu p19 a4)
   let p21:=fun hu=>k218 hu p20
   let p22:=nn (fun hu=>k27 p21 a6 hu)
   let p23:=fun hu=>k229 p22 hu
   let p24:=nn (fun hu=>k73 hu a2 p23)
   let p25:=fun hu=>k138 hu a8
   let p26:=nn (fun hu=>k397 p24 a5 hu p25)
   let p27:=nn (fun hu=>k384 p26 hu p25)
   let p28:=fun hu=>k270 p27 hu
   let p29:=nn (fun hu=>k63 p15 p28 hu)
   let p30:=fun hu=>k337 p29 hu
   let p31:=nn (fun hu=>k67 hu p14 p30)
   let p32:=fun hu=>k327 hu p31
   let p33:=fun hu=>k335 hu p11
   let p34:=nn (fun hu=>k62 p32 hu p33)
   let p35:=fun hu=>k331 p34 hu
   let p36:=nn (fun hu=>k68 hu p35 a7)
   let p37:=fun hu=>k117 hu p36
   let p38:=fun hu=>k127 hu p34
   let p39:=nn (fun hu=>k9 a0 p38 hu)
   let p40:=fun hu=>k112 hu p39
   let p41:=nn (fun hu=>k6 p37 hu p40)
   let p42:=fun hu=>k115 p41 hu
   let p43:=fun hu=>k292 hu p36
   let p44:=fun hu=>k284 hu p26
   let p45:=fun hu=>k341 hu p31
   let p46:=fun hu=>k273 p27 hu
   let p47:=nn (fun hu=>k65 p45 p46 hu)
   let p48:=fun hu=>k289 hu p47
   let p49:=nn (fun hu=>k41 p44 hu p48)
   let p50:=fun hu=>k279 p49 hu
   let p51:=nn (fun hu=>k43 p43 p50 hu)
   let p52:=fun hu=>k291 p51 hu
   k46 p0 p42 p52
  have k424:c 33 = 2 → c 5 = 0 → c 56 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k214 hu a0
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k47 hu p3 a3)
   let p5:=fun hu=>k296 p4 hu
   let p6:=nn (fun hu=>k59 p5 a4 hu)
   let p7:=fun hu=>k321 p6 hu
   let p8:=nn (fun hu=>k73 hu a2 p7)
   let p9:=fun hu=>k227 hu p8
   let p10:=nn (fun hu=>k27 p9 a5 hu)
   let p11:=nn (fun hu=>k410 p10 hu a2 a6)
   let p12:=fun hu=>k275 hu p11
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k120 a1 hu
   let p15:=fun hu=>k353 hu
   let p16:=fun hu=>k110 hu a1
   let p17:=fun hu=>k360 hu
   let p18:=fun hu=>k291 a0 hu
   let p19:=nn (fun hu=>k46 p17 hu p18)
   let p20:=fun hu=>k115 hu p19
   let p21:=nn (fun hu=>k6 p16 p20 hu)
   let p22:=fun hu=>k114 p21 hu
   let p23:=nn (fun hu=>k25 p15 hu p22)
   let p24:=fun hu=>k210 p23 hu
   let p25:=nn (fun hu=>k32 p14 p24 hu)
   let p26:=fun hu=>k241 p25 hu
   let p27:=nn (fun hu=>k34 p13 hu p26)
   let p28:=fun hu=>k248 p27 hu
   let p29:=fun hu=>k357 hu
   let p30:=fun hu=>k83 hu p8
   let p31:=nn (fun hu=>k2 p30 hu a6)
   let p32:=fun hu=>k78 p31 hu
   let p33:=nn (fun hu=>k33 p29 p32 hu)
   let p34:=fun hu=>k246 p33 hu
   k40 p12 p28 p34
  have k425:c 56 = 0 → c 31 ≠ 1 → c 56 ≠ 1 → c 19 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k27 p0 a3 hu)
   let p2:=nn (fun hu=>k410 p1 hu a2 a4)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k357 hu
   let p5:=fun hu=>k83 hu a0
   let p6:=nn (fun hu=>k2 p5 hu a4)
   let p7:=fun hu=>k78 p6 hu
   let p8:=nn (fun hu=>k33 p4 p7 hu)
   let p9:=fun hu=>k246 p8 hu
   k40 p3 a1 p9
  have k426:c 4 ≠ 1 → c 5 = 0 → c 56 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 1 → c 53 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k419 hu a0 a6
   let p1:=fun hu=>k424 hu a1 a2 a3 a4 a5 a7
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=nn (fun hu=>k68 p3 hu a6)
   let p5:=fun hu=>k345 hu p4
   let p6:=fun hu=>k278 hu p2
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k120 a1 hu
   let p9:=fun hu=>k353 hu
   let p10:=fun hu=>k110 hu a1
   let p11:=nn (fun hu=>k6 p10 a0 hu)
   let p12:=fun hu=>k114 p11 hu
   let p13:=nn (fun hu=>k25 p9 hu p12)
   let p14:=fun hu=>k210 p13 hu
   let p15:=nn (fun hu=>k32 p8 p14 hu)
   let p16:=fun hu=>k241 p15 hu
   let p17:=nn (fun hu=>k34 p7 hu p16)
   let p18:=fun hu=>k248 p17 hu
   let p19:=fun hu=>k425 hu p18 a2 a5 a7
   let p20:=nn (fun hu=>k73 p19 a2 hu)
   let p21:=fun hu=>k321 hu p20
   let p22:=nn (fun hu=>k59 hu a4 p21)
   let p23:=fun hu=>k296 hu p22
   let p24:=nn (fun hu=>k47 p23 hu a3)
   let p25:=fun hu=>k282 hu p24
   let p26:=nn (fun hu=>k41 p6 p25 hu)
   let p27:=fun hu=>k289 p26 hu
   let p28:=nn (fun hu=>k65 hu p5 p27)
   let p29:=fun hu=>k272 hu p28
   let p30:=fun hu=>k316 hu p22
   let p31:=fun hu=>k286 p26 hu
   let p32:=nn (fun hu=>k58 p30 hu p31)
   let p33:=fun hu=>k268 hu p32
   let p34:=fun hu=>k362 hu
   let p35:=fun hu=>k126 a1 hu
   let p36:=nn (fun hu=>k421 p2 hu p35 p25 a6)
   let p37:=fun hu=>k336 hu p36
   let p38:=nn (fun hu=>k63 p34 p37 hu)
   let p39:=fun hu=>k271 hu p38
   k39 p29 p33 p39
  have k427:c 49 ≠ 0 → c 54 ≠ 0 → c 23 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a3
   let p1:=fun hu=>k56 a3 hu
   let p2:=fun hu=>k386 hu p0 p1
   let p3:=fun hu=>k388 hu p2 a0 p0
   let p4:=fun hu=>k391 a2 hu a0
   k69 a1 p3 p4
  have k428:c 37 ≠ 1 → c 56 ≠ 1 → c 35 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k222 hu a3
   let p1:=fun hu=>k56 a3 hu
   let p2:=fun hu=>k386 hu p0 p1
   let p3:=fun hu=>k308 a3 hu
   let p4:=nn (fun hu=>k423 hu a0 a1 a2 p2 p3 p0 a4 a5)
   let p5:=fun hu=>k87 hu a5
   let p6:=nn (fun hu=>k426 hu p4 a1 a2 p3 p0 a4 p5)
   let p7:=fun hu=>k118 p6 hu
   let p8:=nn (fun hu=>k68 hu p7 a4)
   let p9:=fun hu=>k344 hu p8
   let p10:=fun hu=>k120 p4 hu
   let p11:=fun hu=>k8 p6 hu
   let p12:=fun hu=>k10 p4 hu
   let p13:=fun hu=>k368 hu p11 p12
   let p14:=nn (fun hu=>k32 p10 hu p13)
   let p15:=fun hu=>k243 p14 hu
   let p16:=fun hu=>k123 p4 hu
   let p17:=nn (fun hu=>k50 p16 a0 hu)
   let p18:=fun hu=>k256 hu p17
   let p19:=nn (fun hu=>k35 hu p15 p18)
   let p20:=fun hu=>k257 p19 hu
   let p21:=nn (fun hu=>k427 hu p20 p14 a3)
   let p22:=fun hu=>k224 hu p21
   let p23:=nn (fun hu=>k27 p22 p0 hu)
   let p24:=fun hu=>k229 p23 hu
   let p25:=nn (fun hu=>k73 hu a1 p24)
   let p26:=fun hu=>k138 hu a5
   let p27:=nn (fun hu=>k397 p25 p3 hu p26)
   let p28:=nn (fun hu=>k384 p27 hu p26)
   let p29:=fun hu=>k273 p28 hu
   let p30:=fun hu=>k284 hu p27
   let p31:=fun hu=>k292 hu p8
   let p32:=fun hu=>k424 hu p4 a1 a2 p3 p0 p5
   let p33:=nn (fun hu=>k43 p31 hu p32)
   let p34:=fun hu=>k279 hu p33
   let p35:=nn (fun hu=>k41 p30 p34 hu)
   let p36:=fun hu=>k289 p35 hu
   k65 p9 p29 p36
  have k429:c 53 = 0 → c 33 ≠ 2 → c 50 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k344 hu a0
   let p4:=nn (fun hu=>k65 p3 a2 hu)
   let p5:=fun hu=>k289 hu p4
   k41 a3 p2 p5
  have k430:c 47 = 0 → c 52 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k327 a0 hu
   let p2:=nn (fun hu=>k67 p1 hu a1)
   let p3:=fun hu=>k231 hu p2
   let p4:=fun hu=>k333 a0 hu
   let p5:=nn (fun hu=>k71 p4 a2 hu)
   let p6:=fun hu=>k234 hu p5
   k29 p0 p3 p6
  have k431:c 5 = 0 → c 50 ≠ 1 → c 32 ≠ 0 → c 56 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 1 → c 53 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k426 hu a0 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k424 hu a0 a3 a4 a5 a6 a8
   let p2:=fun hu=>k429 hu p1 a1 a2
   let p3:=nn (fun hu=>k68 p2 hu a7)
   k118 p0 p3
  have k432:c 23 = 1 → c 56 ≠ 1 → c 35 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k428 hu a1 a2 a3 a4 a5)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k222 hu a3
   let p5:=fun hu=>k56 a3 hu
   let p6:=fun hu=>k386 hu p4 p5
   let p7:=fun hu=>k387 hu p3 p6
   let p8:=nn (fun hu=>k427 hu p7 a0 a3)
   let p9:=fun hu=>k224 hu p8
   let p10:=nn (fun hu=>k27 p9 p4 hu)
   let p11:=fun hu=>k229 p10 hu
   let p12:=nn (fun hu=>k73 hu a1 p11)
   let p13:=fun hu=>k308 a3 hu
   let p14:=fun hu=>k138 hu a5
   let p15:=nn (fun hu=>k397 p12 p13 hu p14)
   let p16:=nn (fun hu=>k384 p15 hu p14)
   let p17:=fun hu=>k270 p16 hu
   let p18:=nn (fun hu=>k63 p1 p17 hu)
   let p19:=fun hu=>k337 p18 hu
   let p20:=fun hu=>k305 p2 hu
   let p21:=fun hu=>k430 hu p19 p20
   let p22:=fun hu=>k273 p16 hu
   let p23:=fun hu=>k284 hu p15
   let p24:=fun hu=>k87 hu a5
   let p25:=fun hu=>k431 hu p22 p23 a1 a2 p13 p4 a4 p24
   let p26:=fun hu=>k121 hu a0
   let p27:=nn (fun hu=>k9 p25 p26 hu)
   let p28:=fun hu=>k128 p27 hu
   let p29:=nn (fun hu=>k62 p21 hu p28)
   let p30:=fun hu=>k331 p29 hu
   let p31:=nn (fun hu=>k68 hu p30 a4)
   let p32:=fun hu=>k117 hu p31
   let p33:=fun hu=>k353 hu
   let p34:=fun hu=>k210 hu a0
   let p35:=nn (fun hu=>k25 p33 p34 hu)
   let p36:=fun hu=>k114 hu p35
   let p37:=nn (fun hu=>k6 p32 hu p36)
   let p38:=fun hu=>k115 p37 hu
   let p39:=nn (fun hu=>k429 p31 hu p22 p23)
   let p40:=fun hu=>k291 p39 hu
   k46 p0 p38 p40
  have k433:c 23 = 0 → c 54 ≠ 0 → c 55 ≠ 1 → c 26 ≠ 1 → c 5 ≠ 1 → c 56 ≠ 1 → c 39 = 1 → c 53 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k242 a0 hu
   let p3:=nn (fun hu=>k35 p2 a3 hu)
   let p4:=fun hu=>k259 p3 hu
   let p5:=nn (fun hu=>k69 a1 hu p4)
   let p6:=fun hu=>k302 hu p5
   let p7:=fun hu=>k222 hu a6
   let p8:=fun hu=>k56 a6 hu
   let p9:=fun hu=>k386 hu p7 p8
   let p10:=nn (fun hu=>k49 hu p6 p9)
   let p11:=fun hu=>k218 hu p10
   let p12:=nn (fun hu=>k27 p11 p7 hu)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k73 hu a5 p13)
   let p15:=fun hu=>k308 a6 hu
   let p16:=nn (fun hu=>k397 p14 p15 hu a8)
   let p17:=nn (fun hu=>k384 p16 hu a8)
   let p18:=fun hu=>k270 p17 hu
   let p19:=nn (fun hu=>k63 p1 p18 hu)
   let p20:=fun hu=>k337 p19 hu
   let p21:=fun hu=>k430 hu p20 a2
   let p22:=fun hu=>k120 hu a0
   let p23:=nn (fun hu=>k9 p22 a4 hu)
   let p24:=fun hu=>k128 p23 hu
   let p25:=nn (fun hu=>k62 p21 hu p24)
   let p26:=fun hu=>k331 p25 hu
   let p27:=nn (fun hu=>k68 hu p26 a7)
   let p28:=fun hu=>k117 hu p27
   let p29:=fun hu=>k112 hu p23
   let p30:=nn (fun hu=>k6 p28 hu p29)
   let p31:=fun hu=>k115 p30 hu
   let p32:=fun hu=>k273 p17 hu
   let p33:=fun hu=>k284 hu p16
   let p34:=nn (fun hu=>k429 p27 hu p32 p33)
   let p35:=fun hu=>k291 p34 hu
   k46 p0 p31 p35
  have k434:c 56 ≠ 1 → c 35 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k428 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k173 hu p0
   let p2:=fun hu=>k222 hu a2
   let p3:=fun hu=>k56 a2 hu
   let p4:=fun hu=>k386 hu p2 p3
   let p5:=fun hu=>k387 hu p1 p4
   let p6:=fun hu=>k305 p0 hu
   let p7:=fun hu=>k255 hu p0
   let p8:=fun hu=>k124 hu p0
   let p9:=fun hu=>k138 hu a4
   let p10:=fun hu=>k433 hu p5 p6 p7 p8 a0 a2 a3 p9
   let p11:=fun hu=>k432 hu a0 a1 a2 a3 a4
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=nn (fun hu=>k368 p12 hu p8)
   let p14:=fun hu=>k8 hu p13
   let p15:=fun hu=>k122 hu p12
   let p16:=nn (fun hu=>k9 hu p8 p15)
   let p17:=fun hu=>k308 a2 hu
   let p18:=fun hu=>k87 hu a4
   k426 p14 p16 a0 a1 p17 p2 a3 p18
  have k435:c 42 = 2 → c 32 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=nn (fun hu=>k59 hu a3 p0)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k41 a1 hu p3)
   let p5:=fun hu=>k282 p4 hu
   k47 p2 p5 a2
  have k436:c 33 = 0 → c 47 ≠ 0 → c 42 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a5)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k435 hu p3 a3 a4
   let p5:=nn (fun hu=>k58 a2 hu p4)
   let p6:=fun hu=>k285 hu p5
   let p7:=nn (fun hu=>k41 p3 p6 hu)
   let p8:=fun hu=>k289 p7 hu
   let p9:=nn (fun hu=>k65 hu p2 p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k268 hu p5
   let p12:=fun hu=>k362 hu
   let p13:=nn (fun hu=>k421 a0 hu a1 p6 a5)
   let p14:=fun hu=>k336 hu p13
   let p15:=nn (fun hu=>k63 p12 p14 hu)
   let p16:=fun hu=>k271 hu p15
   k39 p10 p11 p16
  have k437:c 33 = 2 → c 42 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k214 hu a0
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k47 hu p3 a2)
   let p5:=fun hu=>k281 hu p4
   let p6:=fun hu=>k280 hu a0
   let p7:=nn (fun hu=>k41 p5 hu p6)
   let p8:=fun hu=>k435 hu p5 a2 a3
   let p9:=nn (fun hu=>k58 a1 hu p8)
   k285 p7 p9
  have k438:c 5 = 0 → c 42 ≠ 0 → c 49 ≠ 0 → c 35 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=fun hu=>k126 a0 hu
   let p2:=fun hu=>k308 a4 hu
   let p3:=fun hu=>k436 hu p1 a1 a3 p2 a5
   let p4:=fun hu=>k437 hu a1 a3 p2
   let p5:=nn (fun hu=>k43 p3 hu p4)
   let p6:=nn (fun hu=>k419 p5 hu a5)
   let p7:=fun hu=>k8 p6 hu
   let p8:=fun hu=>k10 a0 hu
   let p9:=fun hu=>k368 hu p7 p8
   let p10:=nn (fun hu=>k32 p0 hu p9)
   let p11:=fun hu=>k243 p10 hu
   let p12:=fun hu=>k123 a0 hu
   let p13:=fun hu=>k222 hu a4
   let p14:=fun hu=>k56 a4 hu
   let p15:=fun hu=>k386 hu p13 p14
   let p16:=fun hu=>k388 hu p15 a2 p13
   let p17:=fun hu=>k389 hu p16 p15 a2 p7
   let p18:=nn (fun hu=>k50 p12 p17 hu)
   let p19:=fun hu=>k256 hu p18
   let p20:=nn (fun hu=>k35 hu p11 p19)
   let p21:=nn (fun hu=>k427 a2 hu p10 a4)
   k257 p20 p21
  have k439:c 12 = 2 → c 54 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k19 hu a0
   let p1:=fun hu=>k387 hu p0 a2
   let p2:=fun hu=>k181 a0 hu
   k69 p1 a1 p2
  have k440:c 33 = 0 → c 55 ≠ 2 → c 42 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k436 a0 hu a2 a3 a4 a5)
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k278 hu a0
   let p3:=fun hu=>k435 hu p2 a3 a4
   let p4:=nn (fun hu=>k58 a2 hu p3)
   let p5:=fun hu=>k285 hu p4
   k418 p0 p1 p5 a2 a1 a5
  have k441:c 37 ≠ 1 → c 12 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k392 hu a1 a0
   let p1:=fun hu=>k440 hu p0 a3 a4 a5 a6
   let p2:=fun hu=>k437 hu a3 a4 a5
   let p3:=nn (fun hu=>k43 p1 hu p2)
   let p4:=nn (fun hu=>k419 p3 hu a6)
   let p5:=fun hu=>k111 p4 hu
   let p6:=nn (fun hu=>k9 a2 p5 hu)
   let p7:=fun hu=>k125 p6 hu
   let p8:=nn (fun hu=>k50 hu a0 p7)
   let p9:=fun hu=>k304 p8 hu
   let p10:=fun hu=>k279 hu p3
   let p11:=fun hu=>k418 hu p2 p10 a3 p0 a6
   let p12:=fun hu=>k128 p6 hu
   let p13:=nn (fun hu=>k62 p11 hu p12)
   let p14:=fun hu=>k334 p13 hu
   k71 p9 p14 p0
  have k442:c 39 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 hu a0
   let p1:=fun hu=>k56 a0 hu
   let p2:=fun hu=>k386 hu p0 p1
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k5 a1 p3 hu)
   let p5:=fun hu=>k106 p4 hu
   let p6:=fun hu=>k416 hu a1 a2
   let p7:=nn (fun hu=>k434 hu p5 a0 p6 a2)
   let p8:=fun hu=>k84 hu p7
   let p9:=fun hu=>k87 hu a2
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k80 p10 hu
   let p12:=fun hu=>k388 hu p2 p11 p0
   let p13:=fun hu=>k439 hu p12 p2
   let p14:=fun hu=>k135 hu p7
   let p15:=fun hu=>k138 hu a2
   let p16:=nn (fun hu=>k12 hu p14 p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k438 hu p17 p11 p5 a0 p6
   let p19:=fun hu=>k308 a0 hu
   let p20:=nn (fun hu=>k441 hu p13 p18 p17 p5 p19 p6)
   let p21:=nn (fun hu=>k389 p20 p12 p2 p11 hu)
   let p22:=fun hu=>k124 hu p20
   let p23:=nn (fun hu=>k9 p18 p22 hu)
   k112 p21 p23
  have k443:c 42 ≠ 0 → c 56 ≠ 2 → c 39 ≠ 2 → c 35 ≠ 2 → c 43 ≠ 1 → c 37 = 1 → c 53 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k138 hu a7
   let p1:=fun hu=>k395 hu a2 a4 a0 p0
   let p2:=fun hu=>k386 hu p1 a2
   let p3:=fun hu=>k397 hu a4 a0 p0
   let p4:=nn (fun hu=>k73 p3 hu a1)
   let p5:=fun hu=>k84 hu p4
   let p6:=fun hu=>k87 hu a7
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k80 p7 hu
   let p9:=fun hu=>k388 hu p2 p8 p1
   let p10:=nn (fun hu=>k389 a5 p9 p2 p8 hu)
   let p11:=fun hu=>k8 hu p10
   let p12:=fun hu=>k419 hu p11 a6
   let p13:=fun hu=>k437 hu a0 a3 a4
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k124 hu a5
   let p16:=fun hu=>k112 p10 hu
   let p17:=nn (fun hu=>k9 hu p15 p16)
   let p18:=fun hu=>k126 p17 hu
   k436 p14 p18 a0 a3 a4 a6
  have k444:c 23 = 2 → c 31 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=nn (fun hu=>k35 hu a2 p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k358 hu
   let p4:=fun hu=>k241 a0 hu
   let p5:=nn (fun hu=>k34 p3 hu p4)
   let p6:=fun hu=>k248 p5 hu
   k40 p2 p6 a1
  have k445:c 4 = 1 → c 50 ≠ 1 → c 32 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k46 p2 p3 hu)
   let p5:=fun hu=>k291 hu p4
   k429 p1 p5 a1 a2
  have k446:c 4 = 0 → c 47 ≠ 0 → c 5 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k331 hu p1
   let p3:=fun hu=>k110 a0 hu
   let p4:=nn (fun hu=>k9 p3 a2 hu)
   let p5:=fun hu=>k128 p4 hu
   k62 a1 p2 p5
  have k447:c 35 ≠ 2 → c 43 ≠ 1 → c 37 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k124 hu a2
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k442 hu a3 a4
   let p3:=fun hu=>k403 hu a0 a1 a3
   let p4:=nn (fun hu=>k55 hu p2 p3)
   let p5:=fun hu=>k307 p4 hu
   let p6:=nn (fun hu=>k59 p5 a1 hu)
   let p7:=fun hu=>k321 p6 hu
   let p8:=fun hu=>k416 hu a3 a4
   let p9:=nn (fun hu=>k443 hu p7 p3 a0 a1 a2 p8 a4)
   let p10:=fun hu=>k138 hu a4
   let p11:=nn (fun hu=>k384 p9 hu p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=nn (fun hu=>k63 p1 p12 hu)
   let p14:=fun hu=>k337 p13 hu
   let p15:=fun hu=>k305 a2 hu
   let p16:=fun hu=>k430 hu p14 p15
   let p17:=fun hu=>k446 hu p16 p0 p8
   let p18:=fun hu=>k273 p11 hu
   let p19:=fun hu=>k284 hu p9
   let p20:=fun hu=>k445 hu p18 p19 p8
   let p21:=nn (fun hu=>k6 p17 p20 hu)
   let p22:=fun hu=>k112 p21 hu
   let p23:=nn (fun hu=>k9 hu p0 p22)
   let p24:=fun hu=>k120 p23 hu
   let p25:=fun hu=>k353 hu
   let p26:=fun hu=>k114 p21 hu
   let p27:=nn (fun hu=>k25 p25 hu p26)
   let p28:=fun hu=>k210 p27 hu
   let p29:=fun hu=>k357 hu
   let p30:=fun hu=>k131 hu p9
   let p31:=nn (fun hu=>k12 p30 hu p10)
   let p32:=fun hu=>k135 p31 hu
   let p33:=nn (fun hu=>k73 hu p32 p7)
   let p34:=fun hu=>k83 hu p33
   let p35:=fun hu=>k87 hu a4
   let p36:=nn (fun hu=>k2 p34 hu p35)
   let p37:=fun hu=>k78 p36 hu
   let p38:=nn (fun hu=>k33 p29 p37 hu)
   let p39:=fun hu=>k246 p38 hu
   let p40:=fun hu=>k255 hu a2
   let p41:=fun hu=>k444 hu p39 p40
   k32 p24 p28 p41
  have k448:c 31 = 2 → c 39 = 2 → c 54 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k246 hu a0
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=nn (fun hu=>k2 hu p3 a3)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k277 a0 hu
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k349 hu
   let p9:=fun hu=>k91 hu a1
   let p10:=nn (fun hu=>k3 p8 hu p9)
   let p11:=fun hu=>k88 p10 hu
   let p12:=fun hu=>k223 hu a1
   let p13:=fun hu=>k406 hu p11 p12 p5
   let p14:=nn (fun hu=>k69 a2 hu p13)
   k339 p7 p14
  have k449:c 4 = 2 → c 23 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k9 hu a2 p0)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k353 hu
   let p4:=fun hu=>k114 a0 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k210 p5 hu
   k32 p2 p6 a1
  have k450:c 4 = 1 → c 33 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=fun hu=>k292 hu p1
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k115 a0 hu
   let p5:=nn (fun hu=>k46 p3 p4 hu)
   let p6:=fun hu=>k291 hu p5
   k43 p2 a1 p6
  have k451:c 43 ≠ 1 → c 54 ≠ 0 → c 37 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k447 hu a0 a2 a3 a4)
   let p1:=fun hu=>k298 p0 hu
   let p2:=nn (fun hu=>k59 hu a0 p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k354 hu
   let p5:=fun hu=>k216 hu p0
   let p6:=nn (fun hu=>k26 p4 hu p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=fun hu=>k416 hu a3 a4
   let p9:=fun hu=>k450 hu p7 p8
   let p10:=fun hu=>k307 hu p2
   let p11:=fun hu=>k442 hu a3 a4
   let p12:=nn (fun hu=>k55 p10 p11 hu)
   let p13:=fun hu=>k87 hu a4
   let p14:=fun hu=>k448 hu p12 a1 p13
   let p15:=fun hu=>k255 hu a2
   let p16:=fun hu=>k444 hu p14 p15
   let p17:=fun hu=>k124 hu a2
   let p18:=fun hu=>k449 hu p16 p17
   let p19:=nn (fun hu=>k6 hu p9 p18)
   let p20:=fun hu=>k117 p19 hu
   let p21:=nn (fun hu=>k68 p20 hu p8)
   let p22:=fun hu=>k345 hu p21
   let p23:=nn (fun hu=>k446 p19 hu p17 p8)
   let p24:=fun hu=>k305 a2 hu
   let p25:=nn (fun hu=>k430 p23 hu p24)
   let p26:=fun hu=>k343 hu p25
   let p27:=nn (fun hu=>k65 hu p22 p26)
   let p28:=fun hu=>k287 hu p27
   let p29:=fun hu=>k283 hu p0
   let p30:=nn (fun hu=>k41 p28 hu p29)
   let p31:=fun hu=>k285 p30 hu
   let p32:=fun hu=>k272 hu p27
   let p33:=fun hu=>k362 hu
   let p34:=fun hu=>k337 hu p25
   let p35:=nn (fun hu=>k63 p33 hu p34)
   let p36:=fun hu=>k270 hu p35
   let p37:=nn (fun hu=>k39 p32 p36 hu)
   let p38:=fun hu=>k269 p37 hu
   k58 p3 p31 p38
  have k452:c 4 = 0 → c 42 ≠ 1 → c 37 = 1 → c 53 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k124 hu a2
   let p4:=nn (fun hu=>k446 a0 hu p3 a3)
   let p5:=fun hu=>k305 a2 hu
   let p6:=nn (fun hu=>k430 p4 hu p5)
   let p7:=fun hu=>k343 hu p6
   let p8:=nn (fun hu=>k65 hu p2 p7)
   let p9:=fun hu=>k272 hu p8
   let p10:=fun hu=>k362 hu
   let p11:=fun hu=>k337 hu p6
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k270 hu p12
   let p14:=nn (fun hu=>k39 p9 p13 hu)
   let p15:=fun hu=>k384 hu p13 a4
   let p16:=nn (fun hu=>k58 p15 a1 hu)
   k269 p14 p16
  have k453:c 4 = 1 → c 43 = 1 → c 53 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=nn (fun hu=>k450 a0 hu a2)
   let p3:=fun hu=>k45 p2 hu
   let p4:=fun hu=>k297 hu a1
   let p5:=fun hu=>k279 hu p2
   let p6:=fun hu=>k376 hu p5 p3
   let p7:=nn (fun hu=>k47 hu p4 p6)
   let p8:=fun hu=>k281 hu p7
   let p9:=nn (fun hu=>k429 p1 p3 hu p8)
   let p10:=fun hu=>k273 hu p9
   let p11:=fun hu=>k384 hu p10 a3
   let p12:=fun hu=>k317 hu a1
   let p13:=nn (fun hu=>k41 p8 p5 hu)
   let p14:=fun hu=>k286 p13 hu
   k58 p11 p12 p14
  have k454:c 54 ≠ 0 → c 37 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k442 hu a2 a3
   let p1:=nn (fun hu=>k451 hu a0 a1 a2 a3)
   let p2:=fun hu=>k317 hu p1
   let p3:=fun hu=>k416 hu a2 a3
   let p4:=fun hu=>k138 hu a3
   let p5:=fun hu=>k452 hu p2 a1 p3 p4
   let p6:=fun hu=>k453 hu p1 p3 p4
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k124 hu a1
   let p9:=nn (fun hu=>k449 p7 hu p8)
   let p10:=fun hu=>k255 hu a1
   let p11:=nn (fun hu=>k444 p9 hu p10)
   let p12:=fun hu=>k87 hu a3
   let p13:=fun hu=>k448 p11 hu a0 p12
   let p14:=nn (fun hu=>k55 hu p0 p13)
   let p15:=fun hu=>k221 hu p14
   let p16:=fun hu=>k357 hu
   let p17:=fun hu=>k246 hu p11
   let p18:=nn (fun hu=>k33 p16 hu p17)
   let p19:=fun hu=>k78 hu p18
   let p20:=nn (fun hu=>k2 hu p19 p12)
   let p21:=fun hu=>k80 p20 hu
   let p22:=fun hu=>k320 p1 hu
   let p23:=fun hu=>k410 hu p21 p22 p12
   let p24:=nn (fun hu=>k27 p15 hu p23)
   let p25:=fun hu=>k277 p11 hu
   let p26:=nn (fun hu=>k64 p21 hu p25)
   k225 p24 p26
  have k455:c 4 = 0 → c 37 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k416 hu a2 a3
   let p1:=fun hu=>k138 hu a3
   let p2:=nn (fun hu=>k452 a0 hu a1 p0 p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=fun hu=>k317 p2 hu
   let p5:=nn (fun hu=>k447 hu p4 a1 a2 a3)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k41 hu p3 p6)
   let p8:=fun hu=>k117 a0 hu
   let p9:=nn (fun hu=>k68 p8 hu p0)
   let p10:=fun hu=>k345 hu p9
   let p11:=fun hu=>k124 hu a1
   let p12:=nn (fun hu=>k446 a0 hu p11 p0)
   let p13:=fun hu=>k305 a1 hu
   let p14:=nn (fun hu=>k430 p12 hu p13)
   let p15:=fun hu=>k343 hu p14
   let p16:=nn (fun hu=>k65 hu p10 p15)
   k287 p7 p16
  have k456:c 37 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k455 hu a0 a1 a2
   let p1:=nn (fun hu=>k454 hu a0 a1 a2)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k35 p2 p3 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k124 hu a0
   let p7:=fun hu=>k449 hu p5 p6
   let p8:=nn (fun hu=>k6 p0 hu p7)
   let p9:=fun hu=>k416 hu a1 a2
   let p10:=nn (fun hu=>k450 p8 hu p9)
   let p11:=fun hu=>k279 hu p10
   let p12:=fun hu=>k45 p10 hu
   let p13:=fun hu=>k376 hu p11 p12
   let p14:=fun hu=>k138 hu a2
   let p15:=fun hu=>k453 p8 hu p9 p14
   k447 p13 p15 a0 a1 a2
  have k457:c 42 = 0 → c 4 = 1 → c 53 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k384 a0 hu a3)
   let p1:=fun hu=>k284 hu a0
   let p2:=nn (fun hu=>k445 a1 hu p1 a2)
   k273 p0 p2
  have k458:c 54 = 0 → c 36 ≠ 2 → c 42 ≠ 0 → c 35 ≠ 2 → c 23 ≠ 2 → c 43 ≠ 1 → c 37 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k257 hu a0
   let p1:=fun hu=>k70 a0 hu
   let p2:=fun hu=>k439 hu p1 a1
   let p3:=nn (fun hu=>k441 a6 p2 hu a2 a3 a5 a7)
   let p4:=fun hu=>k120 p3 hu
   let p5:=nn (fun hu=>k32 p4 hu a4)
   let p6:=fun hu=>k243 p5 hu
   let p7:=fun hu=>k123 p3 hu
   let p8:=nn (fun hu=>k50 p7 a6 hu)
   let p9:=fun hu=>k256 hu p8
   k35 p0 p6 p9
  have k459:c 4 = 1 → c 4 ≠ 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k456 hu a2 a3
   let p1:=fun hu=>k442 hu a2 a3
   let p2:=fun hu=>k416 hu a2 a3
   let p3:=nn (fun hu=>k450 a0 hu p2)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k45 p3 hu
   let p6:=fun hu=>k376 hu p4 p5
   let p7:=fun hu=>k138 hu a3
   let p8:=fun hu=>k453 a0 hu p2 p7
   let p9:=fun hu=>k403 hu p6 p8 a2
   let p10:=nn (fun hu=>k55 hu p1 p9)
   let p11:=fun hu=>k221 hu p10
   let p12:=fun hu=>k457 hu a0 p2 p7
   let p13:=fun hu=>k395 hu p9 p8 p12 p7
   let p14:=nn (fun hu=>k27 p11 p13 hu)
   let p15:=fun hu=>k220 p14 hu
   let p16:=fun hu=>k397 hu p8 p12 p7
   let p17:=fun hu=>k229 p14 hu
   let p18:=nn (fun hu=>k73 p16 hu p17)
   let p19:=fun hu=>k84 hu p18
   let p20:=fun hu=>k87 hu a3
   let p21:=nn (fun hu=>k2 hu p19 p20)
   let p22:=fun hu=>k80 p21 hu
   let p23:=fun hu=>k388 hu p15 p22 p13
   let p24:=fun hu=>k439 hu p23 p15
   let p25:=nn (fun hu=>k441 p0 p24 hu p12 p6 p8 p2)
   let p26:=fun hu=>k120 p25 hu
   let p27:=fun hu=>k111 a0 hu
   let p28:=fun hu=>k368 hu a1 p27
   let p29:=fun hu=>k458 hu p15 p12 p6 p28 p8 p0 p2
   let p30:=nn (fun hu=>k69 p29 p23 hu)
   let p31:=fun hu=>k391 hu p30 p22
   k32 p26 p31 p28
  have k460:c 19 ≠ 1 → c 39 ≠ 2 → c 43 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k456 hu a4 a5
   let p1:=fun hu=>k386 hu a0 a1
   let p2:=fun hu=>k442 hu a4 a5
   let p3:=nn (fun hu=>k55 hu p2 a1)
   let p4:=fun hu=>k307 p3 hu
   let p5:=nn (fun hu=>k59 p4 a2 hu)
   let p6:=fun hu=>k298 hu p5
   let p7:=fun hu=>k416 hu a4 a5
   let p8:=nn (fun hu=>k423 a3 p0 hu p6 p1 a2 a0 p7 a5)
   let p9:=fun hu=>k84 hu p8
   let p10:=fun hu=>k87 hu a5
   let p11:=nn (fun hu=>k2 hu p9 p10)
   let p12:=fun hu=>k80 p11 hu
   let p13:=fun hu=>k388 hu p1 p12 a0
   let p14:=fun hu=>k439 hu p13 p1
   let p15:=fun hu=>k135 hu p8
   let p16:=fun hu=>k138 hu a5
   let p17:=nn (fun hu=>k12 hu p15 p16)
   let p18:=fun hu=>k131 p17 hu
   k441 p0 p14 a3 p18 p6 a2 p7
  have k461:c 39 ≠ 2 → c 43 ≠ 1 → c 4 = 0 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k110 a2 hu
   let p2:=nn (fun hu=>k460 hu a0 a1 p1 a3 a4)
   let p3:=fun hu=>k138 hu a4
   let p4:=nn (fun hu=>k395 p2 a0 a1 hu p3)
   let p5:=nn (fun hu=>k384 p4 hu p3)
   let p6:=fun hu=>k270 p5 hu
   let p7:=nn (fun hu=>k63 p0 p6 hu)
   let p8:=fun hu=>k337 p7 hu
   let p9:=fun hu=>k363 hu
   let p10:=fun hu=>k456 hu a3 a4
   let p11:=fun hu=>k87 hu a4
   let p12:=fun hu=>k228 p2 hu
   let p13:=fun hu=>k442 hu a3 a4
   let p14:=nn (fun hu=>k414 hu p10 p11 p1 p12 p13)
   let p15:=fun hu=>k178 p14 hu
   let p16:=nn (fun hu=>k66 p9 hu p15)
   let p17:=fun hu=>k347 p16 hu
   let p18:=fun hu=>k430 hu p8 p17
   let p19:=fun hu=>k117 a2 hu
   let p20:=fun hu=>k416 hu a3 a4
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k331 hu p21
   let p23:=fun hu=>k174 p14 hu
   let p24:=nn (fun hu=>k50 hu p10 p23)
   let p25:=fun hu=>k304 p24 hu
   let p26:=nn (fun hu=>k71 p25 p17 hu)
   let p27:=fun hu=>k335 hu p26
   k62 p18 p22 p27
  have k462:c 52 = 2 → c 42 ≠ 0 → c 32 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 hu a0
   let p1:=nn (fun hu=>k65 hu a3 p0)
   let p2:=fun hu=>k287 hu p1
   let p3:=nn (fun hu=>k41 p2 hu a2)
   let p4:=fun hu=>k285 p3 hu
   let p5:=fun hu=>k272 hu p1
   let p6:=fun hu=>k362 hu
   let p7:=fun hu=>k337 hu a0
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k270 hu p8
   let p10:=nn (fun hu=>k39 p5 p9 hu)
   let p11:=fun hu=>k269 p10 hu
   k58 a1 p4 p11
  have k463:c 12 ≠ 2 → c 39 = 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k414 a0 a3 a5 a2 hu a4)
   let p1:=fun hu=>k84 hu p0
   let p2:=nn (fun hu=>k2 hu p1 a5)
   let p3:=fun hu=>k80 p2 hu
   let p4:=fun hu=>k409 hu p3 a0 a3 a2
   let p5:=fun hu=>k349 hu
   let p6:=fun hu=>k91 hu a1
   let p7:=nn (fun hu=>k3 p5 hu p6)
   let p8:=fun hu=>k88 p7 hu
   let p9:=fun hu=>k223 hu a1
   let p10:=fun hu=>k406 hu p8 p9 p3
   let p11:=nn (fun hu=>k69 hu p4 p10)
   let p12:=fun hu=>k179 hu p11
   let p13:=nn (fun hu=>k18 p12 hu a0)
   let p14:=fun hu=>k361 hu
   let p15:=fun hu=>k228 hu p0
   let p16:=nn (fun hu=>k27 hu p15 p9)
   let p17:=nn (fun hu=>k411 p16 hu a4)
   let p18:=fun hu=>k300 p17 hu
   let p19:=nn (fun hu=>k61 p14 hu p18)
   k175 p13 p19
  have k464:c 43 ≠ 1 → c 4 = 0 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k461 hu a0 a1 a2 a3)
   let p1:=fun hu=>k309 p0 hu
   let p2:=nn (fun hu=>k59 hu a0 p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k403 p0 hu a0 a2)
   let p5:=fun hu=>k283 hu p4
   let p6:=fun hu=>k117 a1 hu
   let p7:=fun hu=>k416 hu a2 a3
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k345 hu p8
   let p10:=fun hu=>k462 hu p3 p5 p9
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k110 a1 hu
   let p13:=fun hu=>k456 hu a2 a3
   let p14:=fun hu=>k442 hu a2 a3
   let p15:=fun hu=>k87 hu a3
   let p16:=nn (fun hu=>k463 hu p0 p12 p13 p14 p15)
   let p17:=fun hu=>k178 p16 hu
   let p18:=nn (fun hu=>k66 p11 hu p17)
   let p19:=fun hu=>k347 p18 hu
   let p20:=fun hu=>k430 hu p10 p19
   let p21:=fun hu=>k331 hu p8
   let p22:=fun hu=>k174 p16 hu
   let p23:=nn (fun hu=>k50 hu p13 p22)
   let p24:=fun hu=>k304 p23 hu
   let p25:=nn (fun hu=>k71 p24 p19 hu)
   let p26:=fun hu=>k335 hu p25
   k62 p20 p21 p26
  have k465:c 4 = 0 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=fun hu=>k416 hu a1 a2
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k345 hu p2
   let p4:=fun hu=>k331 hu p2
   let p5:=fun hu=>k456 hu a1 a2
   let p6:=fun hu=>k87 hu a2
   let p7:=fun hu=>k110 a0 hu
   let p8:=nn (fun hu=>k464 hu a0 a1 a2)
   let p9:=fun hu=>k320 p8 hu
   let p10:=fun hu=>k442 hu a1 a2
   let p11:=nn (fun hu=>k414 hu p5 p6 p7 p9 p10)
   let p12:=fun hu=>k174 p11 hu
   let p13:=nn (fun hu=>k50 hu p5 p12)
   let p14:=fun hu=>k304 p13 hu
   let p15:=fun hu=>k363 hu
   let p16:=fun hu=>k178 p11 hu
   let p17:=nn (fun hu=>k66 p15 hu p16)
   let p18:=fun hu=>k347 p17 hu
   let p19:=nn (fun hu=>k71 p14 p18 hu)
   let p20:=fun hu=>k335 hu p19
   let p21:=nn (fun hu=>k62 hu p4 p20)
   let p22:=nn (fun hu=>k430 p21 hu p18)
   let p23:=fun hu=>k343 hu p22
   let p24:=nn (fun hu=>k65 hu p3 p23)
   let p25:=fun hu=>k272 hu p24
   let p26:=fun hu=>k362 hu
   let p27:=fun hu=>k337 hu p22
   let p28:=nn (fun hu=>k63 p26 hu p27)
   let p29:=fun hu=>k270 hu p28
   let p30:=nn (fun hu=>k39 p25 p29 hu)
   let p31:=fun hu=>k138 hu a2
   let p32:=fun hu=>k384 hu p29 p31
   let p33:=fun hu=>k317 hu p8
   let p34:=nn (fun hu=>k58 p32 p33 hu)
   k269 p30 p34
  have k466:c 5 ≠ 0 → c 43 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k465 hu a2 a3
   let p1:=fun hu=>k416 hu a2 a3
   let p2:=fun hu=>k138 hu a3
   let p3:=fun hu=>k453 hu a1 p1 p2
   let p4:=nn (fun hu=>k6 p0 p3 hu)
   let p5:=fun hu=>k112 p4 hu
   let p6:=nn (fun hu=>k9 a0 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k456 hu a2 a3
   let p9:=fun hu=>k87 hu a3
   let p10:=fun hu=>k320 a1 hu
   let p11:=fun hu=>k308 hu a1
   let p12:=nn (fun hu=>k414 hu p8 p9 a0 p10 p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=nn (fun hu=>k50 hu p8 p13)
   let p15:=fun hu=>k304 p14 hu
   let p16:=fun hu=>k363 hu
   let p17:=fun hu=>k178 p12 hu
   let p18:=nn (fun hu=>k66 p16 hu p17)
   let p19:=fun hu=>k347 p18 hu
   let p20:=nn (fun hu=>k71 p15 p19 hu)
   let p21:=fun hu=>k335 hu p20
   let p22:=nn (fun hu=>k62 hu p7 p21)
   let p23:=fun hu=>k330 p22 hu
   let p24:=nn (fun hu=>k68 p23 hu p1)
   let p25:=fun hu=>k345 hu p24
   let p26:=nn (fun hu=>k430 p22 hu p19)
   let p27:=fun hu=>k343 hu p26
   let p28:=nn (fun hu=>k65 hu p25 p27)
   let p29:=fun hu=>k272 hu p28
   let p30:=fun hu=>k362 hu
   let p31:=fun hu=>k337 hu p26
   let p32:=nn (fun hu=>k63 p30 hu p31)
   let p33:=fun hu=>k270 hu p32
   let p34:=nn (fun hu=>k39 p29 p33 hu)
   let p35:=fun hu=>k384 hu p33 p2
   let p36:=fun hu=>k317 hu a1
   let p37:=nn (fun hu=>k58 p35 p36 hu)
   k269 p34 p37
  have k467:c 39 = 2 → c 54 ≠ 0 → c 23 = 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k448 hu a0 a1 a3
   let p1:=nn (fun hu=>k444 a2 p0 hu)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k349 hu
   let p4:=fun hu=>k91 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k88 p5 hu
   let p7:=fun hu=>k223 hu a0
   let p8:=fun hu=>k358 hu
   let p9:=fun hu=>k241 a2 hu
   let p10:=nn (fun hu=>k34 p8 hu p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=nn (fun hu=>k40 hu p11 p0)
   let p13:=fun hu=>k275 p12 hu
   let p14:=fun hu=>k406 hu p6 p7 p13
   k69 a1 p2 p14
  have k468:c 49 = 0 → c 31 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k80 hu a0
   let p2:=nn (fun hu=>k2 p1 hu a2)
   let p3:=fun hu=>k78 p2 hu
   let p4:=fun hu=>k275 hu a0
   let p5:=nn (fun hu=>k40 p4 a1 hu)
   let p6:=fun hu=>k246 hu p5
   k33 p0 p3 p6
  have k469:c 54 ≠ 0 → c 19 ≠ 2 → c 23 = 2 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k241 a2 hu
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k248 p2 hu
   let p4:=fun hu=>k468 hu p3 a4
   let p5:=fun hu=>k467 hu a0 a2 a4
   let p6:=nn (fun hu=>k55 hu a3 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=nn (fun hu=>k27 p7 hu a1)
   let p9:=fun hu=>k225 p8 hu
   let p10:=nn (fun hu=>k64 p4 p9 hu)
   let p11:=fun hu=>k277 hu p10
   let p12:=fun hu=>k219 p8 hu
   let p13:=fun hu=>k406 hu p12 a1 p4
   let p14:=nn (fun hu=>k69 a0 hu p13)
   let p15:=fun hu=>k258 hu p14
   k444 a2 p11 p15
  have k470:c 43 = 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k465 hu a1 a2
   let p3:=fun hu=>k416 hu a1 a2
   let p4:=fun hu=>k138 hu a2
   let p5:=fun hu=>k453 hu a0 p3 p4
   let p6:=nn (fun hu=>k6 p2 p5 hu)
   let p7:=nn (fun hu=>k466 hu a0 a1 a2)
   let p8:=fun hu=>k10 p7 hu
   let p9:=nn (fun hu=>k449 p6 hu p8)
   let p10:=fun hu=>k241 p9 hu
   let p11:=nn (fun hu=>k34 p1 hu p10)
   let p12:=fun hu=>k248 p11 hu
   let p13:=fun hu=>k87 hu a2
   let p14:=fun hu=>k468 hu p12 p13
   let p15:=fun hu=>k320 a0 hu
   let p16:=fun hu=>k410 hu p14 p15 p13
   let p17:=fun hu=>k308 hu a0
   let p18:=nn (fun hu=>k469 hu p16 p9 p17 p13)
   let p19:=fun hu=>k179 hu p18
   let p20:=fun hu=>k123 p7 hu
   let p21:=fun hu=>k456 hu a1 a2
   let p22:=nn (fun hu=>k50 p20 p21 hu)
   let p23:=fun hu=>k174 hu p22
   let p24:=nn (fun hu=>k18 p19 hu p23)
   let p25:=fun hu=>k175 p24 hu
   let p26:=fun hu=>k70 p18 hu
   let p27:=nn (fun hu=>k412 hu p16 p26 p14 p17)
   let p28:=fun hu=>k300 p27 hu
   k61 p0 p25 p28
  have k471:c 4 ≠ 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k465 hu a1 a2
   let p1:=fun hu=>k459 hu a0 a1 a2
   k6 p0 p1 a0
  have k472:c 12 = 2 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k456 hu a1 a2
   let p1:=fun hu=>k174 a0 hu
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k471 hu a1 a2)
   let p5:=fun hu=>k112 p4 hu
   let p6:=nn (fun hu=>k9 p3 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k304 p2 hu
   let p9:=fun hu=>k363 hu
   let p10:=fun hu=>k178 a0 hu
   let p11:=nn (fun hu=>k66 p9 hu p10)
   let p12:=fun hu=>k347 p11 hu
   let p13:=nn (fun hu=>k71 p8 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=nn (fun hu=>k62 hu p7 p14)
   let p16:=nn (fun hu=>k430 p15 hu p12)
   let p17:=fun hu=>k362 hu
   let p18:=fun hu=>k337 hu p16
   let p19:=nn (fun hu=>k63 p17 hu p18)
   let p20:=fun hu=>k270 hu p19
   let p21:=fun hu=>k138 hu a2
   let p22:=fun hu=>k384 hu p20 p21
   let p23:=fun hu=>k330 p15 hu
   let p24:=fun hu=>k416 hu a1 a2
   let p25:=nn (fun hu=>k68 p23 hu p24)
   let p26:=fun hu=>k345 hu p25
   let p27:=nn (fun hu=>k462 p16 p22 hu p26)
   let p28:=fun hu=>k283 p27 hu
   let p29:=fun hu=>k470 hu a1 a2
   let p30:=fun hu=>k403 hu p28 p29 a1
   let p31:=nn (fun hu=>k460 hu p30 p29 p3 a1 a2)
   k395 p31 p30 p29 p22 p21
  have k473:c 5 ≠ 0 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k472 hu a1 a2
   let p1:=fun hu=>k456 hu a1 a2
   let p2:=fun hu=>k87 hu a2
   let p3:=fun hu=>k442 hu a1 a2
   let p4:=nn (fun hu=>k414 p0 p1 p2 a0 hu p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k463 p0 hu a0 p1 p3 p2
   let p7:=fun hu=>k470 hu a1 a2
   k460 p5 p6 p7 a0 a1 a2
  have k474:c 42 ≠ 0 → c 35 ≠ 2 → c 47 ≠ 0 → c 33 ≠ 1 → c 43 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k436 hu a2 a0 a1 a4 a5
   let p1:=fun hu=>k437 hu a0 a1 a4
   k43 p0 a3 p1
  have k475:c 56 ≠ 1 → c 49 ≠ 0 → c 54 ≠ 1 → c 23 = 2 → c 12 ≠ 2 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k410 hu a1 a0 a6
   let p1:=nn (fun hu=>k469 hu p0 a3 a5 a6)
   let p2:=fun hu=>k179 hu p1
   let p3:=nn (fun hu=>k18 p2 hu a4)
   let p4:=fun hu=>k361 hu
   let p5:=nn (fun hu=>k412 hu p0 a2 a1 a5)
   let p6:=fun hu=>k300 p5 hu
   let p7:=nn (fun hu=>k61 p4 hu p6)
   k175 p3 p7
  have k476:c 49 ≠ 0 → c 54 ≠ 1 → c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k470 hu a2 a3
   let p1:=nn (fun hu=>k471 hu a2 a3)
   let p2:=nn (fun hu=>k473 hu a2 a3)
   let p3:=fun hu=>k10 p2 hu
   let p4:=nn (fun hu=>k449 p1 hu p3)
   let p5:=fun hu=>k472 hu a2 a3
   let p6:=fun hu=>k442 hu a2 a3
   let p7:=fun hu=>k87 hu a3
   let p8:=nn (fun hu=>k475 hu a0 a1 p4 p5 p6 p7)
   let p9:=fun hu=>k135 hu p8
   let p10:=fun hu=>k138 hu a3
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k131 p11 hu
   let p13:=fun hu=>k126 p2 hu
   let p14:=fun hu=>k8 hu p1
   let p15:=fun hu=>k416 hu a2 a3
   let p16:=fun hu=>k419 hu p14 p15
   let p17:=nn (fun hu=>k474 p12 hu p13 p16 p0 p15)
   let p18:=fun hu=>k298 p17 hu
   let p19:=nn (fun hu=>k59 hu p0 p18)
   let p20:=fun hu=>k307 hu p19
   let p21:=nn (fun hu=>k55 p20 p6 hu)
   let p22:=nn (fun hu=>k467 p21 hu p4 p7)
   let p23:=fun hu=>k179 hu p22
   let p24:=nn (fun hu=>k18 p23 hu p5)
   let p25:=fun hu=>k361 hu
   let p26:=fun hu=>k223 hu p21
   let p27:=nn (fun hu=>k412 hu p26 a1 a0 p6)
   let p28:=fun hu=>k300 p27 hu
   let p29:=nn (fun hu=>k61 p25 hu p28)
   k175 p24 p29
  have k477:c 3 ≠ 0 → c 60 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k358 hu
   let p1:=nn (fun hu=>k471 hu a0 a1)
   let p2:=nn (fun hu=>k473 hu a0 a1)
   let p3:=fun hu=>k10 p2 hu
   let p4:=nn (fun hu=>k449 p1 hu p3)
   let p5:=fun hu=>k241 p4 hu
   let p6:=nn (fun hu=>k34 p0 hu p5)
   let p7:=fun hu=>k248 p6 hu
   let p8:=fun hu=>k87 hu a1
   let p9:=fun hu=>k468 hu p7 p8
   let p10:=nn (fun hu=>k476 p9 hu a0 a1)
   let p11:=fun hu=>k70 hu p10
   let p12:=fun hu=>k442 hu a0 a1
   let p13:=nn (fun hu=>k469 p11 hu p4 p12 p8)
   let p14:=fun hu=>k339 hu p10
   let p15:=nn (fun hu=>k64 p9 p14 hu)
   k226 p13 p15
  have k478:c 2 = 2 → c 14 ≠ 1 → c 15 ≠ 2 → c 40 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k369 a0 hu a1
   let p1:=nn (fun hu=>k54 a4 hu p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=nn (fun hu=>k22 hu p2 a2)
   let p4:=fun hu=>k147 hu p3
   let p5:=fun hu=>k98 a0 hu
   let p6:=nn (fun hu=>k21 hu a1 p5)
   let p7:=fun hu=>k197 p6 hu
   let p8:=nn (fun hu=>k57 p7 hu a3)
   let p9:=fun hu=>k154 hu p8
   let p10:=fun hu=>k191 p6 hu
   let p11:=fun hu=>k238 hu p1
   let p12:=nn (fun hu=>k31 p10 p11 hu)
   let p13:=fun hu=>k152 hu p12
   k15 p4 p9 p13
  have k479:c 58 = 2 → c 59 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k359 hu
   let p2:=fun hu=>k383 hu a0 a1
   let p3:=nn (fun hu=>k38 p1 p2 hu)
   let p4:=fun hu=>k266 p3 hu
   let p5:=nn (fun hu=>k74 hu p0 p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=fun hu=>k262 hu a1
   let p8:=nn (fun hu=>k36 p6 hu p7)
   let p9:=fun hu=>k163 hu p8
   let p10:=fun hu=>k166 hu p3
   let p11:=nn (fun hu=>k16 hu p9 p10)
   let p12:=fun hu=>k93 hu p11
   let p13:=fun hu=>k195 hu p8
   let p14:=fun hu=>k201 hu p3
   let p15:=fun hu=>k311 hu a1
   let p16:=fun hu=>k478 hu p13 p14 p15 a2
   let p17:=nn (fun hu=>k4 p12 hu p16)
   let p18:=fun hu=>k100 p17 hu
   let p19:=fun hu=>k103 p17 hu
   let p20:=fun hu=>k264 hu a0
   let p21:=nn (fun hu=>k37 hu p19 p20)
   let p22:=fun hu=>k235 hu p21
   let p23:=fun hu=>k356 hu
   let p24:=nn (fun hu=>k30 p22 p23 hu)
   let p25:=fun hu=>k206 hu p24
   let p26:=nn (fun hu=>k24 hu p18 p25)
   let p27:=fun hu=>k167 hu p26
   let p28:=fun hu=>k352 hu
   let p29:=nn (fun hu=>k382 p17 a2 hu p20 p15)
   let p30:=fun hu=>k147 p29 hu
   let p31:=nn (fun hu=>k22 p30 hu p14)
   let p32:=fun hu=>k203 p31 hu
   let p33:=nn (fun hu=>k54 a2 p32 hu)
   let p34:=fun hu=>k170 hu p33
   k17 p27 p28 p34
  have k480:c 15 = 1 → c 2 ≠ 2 → c 28 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k359 hu
   let p2:=fun hu=>k200 a0 hu
   let p3:=nn (fun hu=>k38 p1 p2 hu)
   let p4:=fun hu=>k266 p3 hu
   let p5:=nn (fun hu=>k74 hu p0 p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=nn (fun hu=>k36 p6 hu a3)
   let p8:=fun hu=>k163 hu p7
   let p9:=fun hu=>k166 hu p3
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k93 hu p10
   let p12:=nn (fun hu=>k4 p11 hu a1)
   let p13:=fun hu=>k103 p12 hu
   let p14:=fun hu=>k159 p10 hu
   let p15:=fun hu=>k183 hu a0
   let p16:=nn (fun hu=>k20 p14 p15 hu)
   let p17:=fun hu=>k187 p16 hu
   k37 a2 p13 p17
  have k481:c 9 = 0 → c 2 ≠ 2 → c 59 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=fun hu=>k311 hu a2
   let p2:=nn (fun hu=>k57 p0 hu p1)
   let p3:=fun hu=>k198 hu p2
   let p4:=fun hu=>k150 a0 hu
   let p5:=fun hu=>k147 a0 hu
   let p6:=fun hu=>k366 hu
   let p7:=fun hu=>k479 hu a2 a3
   let p8:=nn (fun hu=>k75 hu p6 p7)
   let p9:=fun hu=>k263 hu p8
   let p10:=fun hu=>k262 hu a2
   let p11:=fun hu=>k480 hu a1 p9 p10
   let p12:=nn (fun hu=>k22 p5 p11 hu)
   let p13:=fun hu=>k204 p12 hu
   let p14:=nn (fun hu=>k54 a3 hu p13)
   let p15:=fun hu=>k238 hu p14
   let p16:=nn (fun hu=>k31 p4 p15 hu)
   let p17:=fun hu=>k193 hu p16
   let p18:=nn (fun hu=>k21 hu p3 p17)
   let p19:=fun hu=>k96 hu p18
   let p20:=nn (fun hu=>k4 p19 hu a1)
   let p21:=fun hu=>k100 p20 hu
   let p22:=fun hu=>k209 hu p16
   let p23:=nn (fun hu=>k24 hu p21 p22)
   let p24:=fun hu=>k205 p23 hu
   let p25:=fun hu=>k356 hu
   let p26:=fun hu=>k103 p20 hu
   let p27:=nn (fun hu=>k37 p9 p26 hu)
   let p28:=fun hu=>k236 hu p27
   k30 p24 p25 p28
  have k482:c 9 = 1 → c 45 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k57 hu p0 a2)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k351 hu
   let p4:=fun hu=>k157 a0 hu
   let p5:=nn (fun hu=>k60 a1 p4 hu)
   let p6:=fun hu=>k146 hu p5
   k14 p2 p3 p6
  have k483:c 2 ≠ 2 → c 59 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k359 hu
   let p2:=fun hu=>k366 hu
   let p3:=fun hu=>k479 hu a1 a2
   let p4:=nn (fun hu=>k75 hu p2 p3)
   let p5:=fun hu=>k325 hu p4
   let p6:=fun hu=>k481 hu a0 a1 a2
   let p7:=fun hu=>k311 hu a1
   let p8:=fun hu=>k482 hu p5 p7
   let p9:=nn (fun hu=>k15 p6 p8 hu)
   let p10:=fun hu=>k158 p9 hu
   let p11:=nn (fun hu=>k60 p5 hu p10)
   let p12:=fun hu=>k263 hu p4
   let p13:=fun hu=>k262 hu a1
   let p14:=fun hu=>k480 hu a0 p12 p13
   let p15:=fun hu=>k149 p9 hu
   let p16:=nn (fun hu=>k22 hu p14 p15)
   let p17:=fun hu=>k182 hu p16
   let p18:=fun hu=>k189 hu p11
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k187 p19 hu
   let p21:=fun hu=>k377 p11 hu p20 a1
   let p22:=nn (fun hu=>k38 p1 p21 hu)
   let p23:=fun hu=>k266 p22 hu
   let p24:=nn (fun hu=>k74 hu p0 p23)
   let p25:=fun hu=>k260 hu p24
   let p26:=fun hu=>k382 hu a2 p6 p20 p7
   let p27:=nn (fun hu=>k4 hu p26 a0)
   let p28:=nn (fun hu=>k381 p27 p17 hu p20)
   let p29:=fun hu=>k163 p28 hu
   k36 p25 p29 p13
  have k484:c 9 = 2 → c 59 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k483 hu a1 a2)
   let p1:=fun hu=>k149 a0 hu
   let p2:=fun hu=>k155 a0 hu
   let p3:=nn (fun hu=>k478 p0 hu p1 p2 a2)
   let p4:=fun hu=>k195 p3 hu
   let p5:=fun hu=>k262 hu a1
   let p6:=nn (fun hu=>k36 hu p4 p5)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k365 hu
   let p9:=fun hu=>k359 hu
   let p10:=fun hu=>k366 hu
   let p11:=fun hu=>k479 hu a1 a2
   let p12:=nn (fun hu=>k75 hu p10 p11)
   let p13:=fun hu=>k325 hu p12
   let p14:=fun hu=>k158 a0 hu
   let p15:=nn (fun hu=>k60 p13 hu p14)
   let p16:=fun hu=>k375 p3 p15 hu a1
   let p17:=nn (fun hu=>k38 p9 p16 hu)
   let p18:=fun hu=>k266 p17 hu
   k74 p7 p8 p18
  have k485:c 59 = 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k479 hu a0 a1
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k263 hu p2
   let p4:=nn (fun hu=>k483 hu a0 a1)
   let p5:=fun hu=>k104 p4 hu
   let p6:=nn (fun hu=>k37 p3 hu p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k325 hu p2
   let p9:=fun hu=>k311 hu a0
   let p10:=fun hu=>k482 hu p8 p9
   let p11:=fun hu=>k484 hu a0 a1
   let p12:=nn (fun hu=>k15 hu p10 p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=nn (fun hu=>k57 p13 hu p9)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k478 p4 p15 hu p9 a1)
   let p17:=fun hu=>k184 hu p16
   let p18:=nn (fun hu=>k20 hu p7 p17)
   let p19:=fun hu=>k159 hu p18
   let p20:=fun hu=>k98 p4 hu
   let p21:=nn (fun hu=>k21 hu p15 p20)
   let p22:=fun hu=>k194 p21 hu
   let p23:=fun hu=>k262 hu a0
   let p24:=nn (fun hu=>k36 p22 hu p23)
   let p25:=fun hu=>k163 hu p24
   let p26:=fun hu=>k95 p4 hu
   k16 p19 p25 p26
  have k486:c 2 = 2 → c 40 ≠ 2 → c 45 ≠ 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k367 hu
   let p2:=fun hu=>k485 hu a3
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k57 p4 hu a1)
   let p6:=fun hu=>k198 hu p5
   let p7:=fun hu=>k359 hu
   let p8:=nn (fun hu=>k478 a0 p6 hu a1 a3)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k38 p7 hu p9)
   let p11:=fun hu=>k104 a0 hu
   let p12:=fun hu=>k374 p6 a3 hu p10 p11
   let p13:=nn (fun hu=>k60 a2 p12 hu)
   let p14:=fun hu=>k326 p13 hu
   let p15:=nn (fun hu=>k75 hu p0 p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=fun hu=>k165 hu p10
   let p18:=fun hu=>k95 a0 hu
   let p19:=nn (fun hu=>k16 hu p17 p18)
   let p20:=fun hu=>k159 p19 hu
   let p21:=fun hu=>k184 hu p8
   let p22:=nn (fun hu=>k20 p20 hu p21)
   let p23:=fun hu=>k186 p22 hu
   k37 p16 p23 p11
  have k487:c 15 = 2 → c 40 ≠ 2 → c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a2 hu
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k150 a2 hu
   let p4:=fun hu=>k204 a0 hu
   let p5:=nn (fun hu=>k54 a3 hu p4)
   let p6:=fun hu=>k238 hu p5
   let p7:=nn (fun hu=>k31 p3 p6 hu)
   let p8:=fun hu=>k193 hu p7
   let p9:=nn (fun hu=>k21 hu p2 p8)
   let p10:=fun hu=>k96 hu p9
   let p11:=fun hu=>k156 a2 hu
   let p12:=fun hu=>k486 hu a1 p11 a3
   let p13:=nn (fun hu=>k4 p10 hu p12)
   let p14:=fun hu=>k103 p13 hu
   let p15:=fun hu=>k100 p13 hu
   let p16:=fun hu=>k209 hu p7
   let p17:=nn (fun hu=>k24 hu p15 p16)
   let p18:=fun hu=>k205 p17 hu
   let p19:=fun hu=>k356 hu
   let p20:=nn (fun hu=>k30 p18 p19 hu)
   let p21:=fun hu=>k236 p20 hu
   let p22:=nn (fun hu=>k37 hu p14 p21)
   let p23:=fun hu=>k263 p22 hu
   let p24:=fun hu=>k366 hu
   let p25:=fun hu=>k23 hu a0
   let p26:=fun hu=>k373 p13 p16 p6 hu p25 p21
   let p27:=nn (fun hu=>k60 p11 p26 hu)
   let p28:=fun hu=>k326 p27 hu
   k75 p23 p24 p28
  have k488:c 40 ≠ 2 → c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k153 a1 hu
   let p1:=nn (fun hu=>k57 p0 hu a0)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k147 a1 hu
   let p4:=fun hu=>k487 hu a0 a1 a2
   let p5:=nn (fun hu=>k22 p3 hu p4)
   let p6:=fun hu=>k156 a1 hu
   let p7:=fun hu=>k486 hu a0 p6 a2
   let p8:=fun hu=>k356 hu
   let p9:=fun hu=>k352 hu
   let p10:=fun hu=>k203 p5 hu
   let p11:=nn (fun hu=>k54 a2 p10 hu)
   let p12:=fun hu=>k170 hu p11
   let p13:=nn (fun hu=>k17 hu p9 p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=fun hu=>k150 a1 hu
   let p16:=fun hu=>k239 hu p11
   let p17:=nn (fun hu=>k31 p15 hu p16)
   let p18:=fun hu=>k208 hu p17
   let p19:=nn (fun hu=>k24 p14 p18 hu)
   let p20:=fun hu=>k206 p19 hu
   let p21:=nn (fun hu=>k30 hu p8 p20)
   let p22:=fun hu=>k235 p21 hu
   let p23:=nn (fun hu=>k480 p5 p7 p22 hu)
   let p24:=fun hu=>k196 hu p23
   let p25:=nn (fun hu=>k21 hu p2 p24)
   let p26:=fun hu=>k96 hu p25
   let p27:=nn (fun hu=>k4 p26 hu p7)
   let p28:=fun hu=>k94 p27 hu
   let p29:=fun hu=>k359 hu
   let p30:=fun hu=>k200 p5 hu
   let p31:=nn (fun hu=>k38 p29 p30 hu)
   let p32:=fun hu=>k166 hu p31
   let p33:=nn (fun hu=>k16 hu p28 p32)
   let p34:=fun hu=>k159 p33 hu
   let p35:=fun hu=>k183 hu p5
   let p36:=fun hu=>k103 p27 hu
   let p37:=nn (fun hu=>k37 p22 p36 hu)
   let p38:=fun hu=>k187 hu p37
   k20 p34 p35 p38
  have k489:c 15 = 1 → c 2 ≠ 2 → c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a2 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=nn (fun hu=>k54 a3 p1 hu)
   let p3:=fun hu=>k239 hu p2
   let p4:=nn (fun hu=>k31 p0 hu p3)
   let p5:=fun hu=>k192 hu p4
   let p6:=nn (fun hu=>k488 hu a2 a3)
   let p7:=fun hu=>k199 hu p6
   let p8:=nn (fun hu=>k21 hu p5 p7)
   let p9:=fun hu=>k96 hu p8
   let p10:=nn (fun hu=>k4 p9 hu a1)
   let p11:=fun hu=>k94 p10 hu
   let p12:=fun hu=>k359 hu
   let p13:=fun hu=>k200 a0 hu
   let p14:=nn (fun hu=>k38 p12 p13 hu)
   let p15:=fun hu=>k166 hu p14
   let p16:=nn (fun hu=>k16 hu p11 p15)
   let p17:=fun hu=>k159 p16 hu
   let p18:=fun hu=>k183 hu a0
   let p19:=fun hu=>k356 hu
   let p20:=fun hu=>k352 hu
   let p21:=fun hu=>k170 hu p2
   let p22:=nn (fun hu=>k17 hu p20 p21)
   let p23:=fun hu=>k167 p22 hu
   let p24:=fun hu=>k208 hu p4
   let p25:=nn (fun hu=>k24 p23 p24 hu)
   let p26:=fun hu=>k206 p25 hu
   let p27:=nn (fun hu=>k30 hu p19 p26)
   let p28:=fun hu=>k235 p27 hu
   let p29:=fun hu=>k103 p10 hu
   let p30:=nn (fun hu=>k37 p28 p29 hu)
   let p31:=fun hu=>k187 hu p30
   k20 p17 p18 p31
  have k490:c 14 ≠ 1 → c 2 ≠ 2 → c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k488 hu a2 a3)
   let p1:=fun hu=>k199 hu p0
   let p2:=nn (fun hu=>k21 hu a0 p1)
   let p3:=fun hu=>k96 hu p2
   let p4:=nn (fun hu=>k4 p3 hu a1)
   let p5:=fun hu=>k103 p4 hu
   let p6:=fun hu=>k100 p4 hu
   let p7:=fun hu=>k150 a2 hu
   let p8:=fun hu=>k147 a2 hu
   let p9:=fun hu=>k489 hu a1 a2 a3
   let p10:=nn (fun hu=>k22 p8 p9 hu)
   let p11:=fun hu=>k204 p10 hu
   let p12:=nn (fun hu=>k54 a3 hu p11)
   let p13:=fun hu=>k238 hu p12
   let p14:=nn (fun hu=>k31 p7 p13 hu)
   let p15:=fun hu=>k209 hu p14
   let p16:=nn (fun hu=>k24 hu p6 p15)
   let p17:=fun hu=>k205 p16 hu
   let p18:=fun hu=>k356 hu
   let p19:=nn (fun hu=>k30 p17 p18 hu)
   let p20:=fun hu=>k236 p19 hu
   let p21:=nn (fun hu=>k37 hu p5 p20)
   let p22:=fun hu=>k263 p21 hu
   let p23:=fun hu=>k366 hu
   let p24:=fun hu=>k156 a2 hu
   let p25:=fun hu=>k373 p4 p15 p13 hu p9 p20
   let p26:=nn (fun hu=>k60 p24 p25 hu)
   let p27:=fun hu=>k326 p26 hu
   k75 p22 p23 p27
  have k491:c 2 ≠ 2 → c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k490 hu a0 a1 a2)
   let p1:=fun hu=>k97 hu p0
   let p2:=nn (fun hu=>k4 hu p1 a0)
   let p3:=fun hu=>k93 p2 hu
   let p4:=fun hu=>k359 hu
   let p5:=fun hu=>k147 a1 hu
   let p6:=fun hu=>k489 hu a0 a1 a2
   let p7:=nn (fun hu=>k22 p5 p6 hu)
   let p8:=fun hu=>k201 p7 hu
   let p9:=nn (fun hu=>k38 p4 hu p8)
   let p10:=fun hu=>k165 hu p9
   let p11:=fun hu=>k367 hu
   let p12:=fun hu=>k485 hu a2
   let p13:=nn (fun hu=>k76 hu p11 p12)
   let p14:=fun hu=>k261 hu p13
   let p15:=fun hu=>k195 p0 hu
   let p16:=nn (fun hu=>k36 p14 p15 hu)
   let p17:=fun hu=>k164 hu p16
   k16 p3 p10 p17
  have k492:c 13 = 1 → c 28 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k263 p1 hu
   let p3:=fun hu=>k366 hu
   let p4:=fun hu=>k189 a0 hu
   let p5:=nn (fun hu=>k60 a2 p4 hu)
   let p6:=fun hu=>k326 p5 hu
   k75 p2 p3 p6
  have k493:c 38 = 2 → c 2 = 2 → c 22 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k369 a1 a0 hu)
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k31 a2 hu p1)
   k192 p0 p2
  have k494:c 9 = 0 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k491 hu a0 a1)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k156 a0 hu
   let p3:=fun hu=>k492 hu p1 p2
   let p4:=fun hu=>k147 a0 hu
   let p5:=fun hu=>k150 a0 hu
   let p6:=fun hu=>k493 hu p0 p5
   let p7:=nn (fun hu=>k54 a1 hu p6)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k22 p4 p8 hu)
   let p10:=fun hu=>k184 hu p9
   let p11:=nn (fun hu=>k20 hu p3 p10)
   let p12:=fun hu=>k159 hu p11
   let p13:=fun hu=>k359 hu
   let p14:=fun hu=>k201 p9 hu
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k165 hu p15
   let p17:=fun hu=>k95 p0 hu
   k16 p12 p16 p17
  have k495:c 13 = 0 → c 15 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=nn (fun hu=>k16 p1 hu a2)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k182 a0 hu
   let p5:=nn (fun hu=>k22 p4 a1 hu)
   let p6:=fun hu=>k201 p5 hu
   k38 p0 p3 p6
  have k496:c 40 ≠ 2 → c 2 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k494 hu a2
   let p1:=fun hu=>k367 hu
   let p2:=fun hu=>k485 hu a2
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k57 p4 hu a0)
   let p6:=fun hu=>k154 hu p5
   let p7:=nn (fun hu=>k15 p0 p6 hu)
   let p8:=fun hu=>k198 hu p5
   let p9:=nn (fun hu=>k478 a1 p8 hu a0 a2)
   k149 p7 p9
  have k497:c 2 = 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k494 hu a1
   let p1:=nn (fun hu=>k496 hu a0 a1)
   let p2:=fun hu=>k155 hu p1
   let p3:=nn (fun hu=>k15 p0 hu p2)
   let p4:=fun hu=>k148 p3 hu
   let p5:=fun hu=>k95 a0 hu
   let p6:=fun hu=>k495 hu p4 p5
   let p7:=fun hu=>k104 a0 hu
   let p8:=fun hu=>k351 hu
   let p9:=fun hu=>k143 hu p1
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k145 p10 hu
   let p12:=fun hu=>k492 hu p7 p11
   let p13:=nn (fun hu=>k20 p6 p12 hu)
   let p14:=fun hu=>k157 p3 hu
   let p15:=nn (fun hu=>k60 p11 p14 hu)
   k190 p13 p15
  have k498:c 14 = 0 → c 28 ≠ 0 → c 22 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a3)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k191 a0 hu
   let p4:=nn (fun hu=>k31 p3 a2 hu)
   let p5:=fun hu=>k209 hu p4
   let p6:=nn (fun hu=>k24 hu p2 p5)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k356 hu
   let p9:=fun hu=>k103 p1 hu
   let p10:=nn (fun hu=>k37 a1 p9 hu)
   let p11:=fun hu=>k236 hu p10
   k30 p7 p8 p11
  have k499:c 40 = 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k351 hu
   let p2:=fun hu=>k143 hu a0
   let p3:=nn (fun hu=>k14 hu p1 p2)
   let p4:=fun hu=>k145 p3 hu
   let p5:=fun hu=>k494 hu a1
   let p6:=fun hu=>k155 hu a0
   let p7:=nn (fun hu=>k15 p5 hu p6)
   let p8:=fun hu=>k157 p7 hu
   let p9:=nn (fun hu=>k60 p4 p8 hu)
   let p10:=fun hu=>k326 p9 hu
   let p11:=nn (fun hu=>k75 hu p0 p10)
   let p12:=fun hu=>k263 hu p11
   let p13:=fun hu=>k151 p7 hu
   let p14:=fun hu=>k497 hu a1
   let p15:=fun hu=>k498 hu p12 p13 p14
   let p16:=fun hu=>k199 hu a0
   let p17:=nn (fun hu=>k21 p15 hu p16)
   let p18:=fun hu=>k97 hu p17
   let p19:=nn (fun hu=>k4 hu p18 p14)
   let p20:=fun hu=>k93 p19 hu
   let p21:=fun hu=>k367 hu
   let p22:=fun hu=>k311 a0 hu
   let p23:=nn (fun hu=>k76 hu p21 p22)
   let p24:=fun hu=>k261 hu p23
   let p25:=fun hu=>k195 p17 hu
   let p26:=nn (fun hu=>k36 p24 p25 hu)
   let p27:=fun hu=>k164 hu p26
   let p28:=nn (fun hu=>k16 p20 hu p27)
   let p29:=fun hu=>k148 p7 hu
   let p30:=fun hu=>k495 hu p29 p27
   let p31:=fun hu=>k190 hu p9
   let p32:=nn (fun hu=>k20 p30 hu p31)
   k160 p28 p32
  have k500:c 28 ≠ 2 → c 13 ≠ 0 → c 10 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu a1 a2 a0
   let p1:=fun hu=>k497 hu a3
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k494 hu a3
   let p4:=fun hu=>k499 hu a3
   k382 p2 a3 p3 a0 p4
  have k501:c 13 ≠ 0 → c 10 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k494 hu a2
   let p1:=fun hu=>k367 hu
   let p2:=fun hu=>k485 hu a2
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k499 hu a2
   let p6:=nn (fun hu=>k57 p4 hu p5)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k15 p0 p7 hu)
   let p9:=fun hu=>k366 hu
   let p10:=nn (fun hu=>k500 hu a0 a1 a2)
   let p11:=fun hu=>k264 p10 hu
   let p12:=nn (fun hu=>k75 hu p9 p11)
   let p13:=fun hu=>k325 hu p12
   let p14:=fun hu=>k187 hu p10
   let p15:=nn (fun hu=>k20 a0 hu p14)
   let p16:=fun hu=>k189 p15 hu
   let p17:=nn (fun hu=>k60 p13 p16 hu)
   k158 p8 p17
  have k502:c 27 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k485 hu a1
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=nn (fun hu=>k36 p3 hu a0)
   let p5:=fun hu=>k163 hu p4
   let p6:=nn (fun hu=>k501 hu p5 a1)
   let p7:=fun hu=>k182 p6 hu
   let p8:=fun hu=>k497 hu a1
   let p9:=fun hu=>k185 p6 hu
   let p10:=fun hu=>k480 hu p8 p9 a0
   let p11:=fun hu=>k494 hu a1
   let p12:=fun hu=>k310 hu p2
   let p13:=fun hu=>k499 hu a1
   let p14:=nn (fun hu=>k57 p12 hu p13)
   let p15:=fun hu=>k154 hu p14
   let p16:=nn (fun hu=>k15 p11 p15 hu)
   let p17:=fun hu=>k149 p16 hu
   k22 p7 p10 p17
  have k503:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k485 hu a0
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k310 hu p2
   let p4:=fun hu=>k499 hu a0
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k198 hu p5
   let p7:=nn (fun hu=>k502 hu a0)
   let p8:=fun hu=>k196 hu p7
   let p9:=nn (fun hu=>k21 hu p6 p8)
   let p10:=fun hu=>k96 hu p9
   let p11:=fun hu=>k497 hu a0
   let p12:=nn (fun hu=>k4 p10 hu p11)
   let p13:=fun hu=>k94 p12 hu
   let p14:=fun hu=>k164 hu p7
   let p15:=nn (fun hu=>k16 hu p13 p14)
   let p16:=nn (fun hu=>k501 hu p13 a0)
   k159 p15 p16
  have k504:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   k503 p0
  have k505:c 60 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k477 hu a0)
   k504 p0
  have k506:c 60 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k505 hu
   k77 p0 a0 p1
  have k507:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k86 a0 hu
   k506 p0
  have k508:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k137 a0 hu
   k506 p0
  have k509:c 56 = 1 → c 4 = 1 → c 47 ≠ 0 → c 54 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k388 a3 hu a4 p0)
   let p2:=nn (fun hu=>k386 p1 p0 hu)
   let p3:=fun hu=>k320 hu a0
   let p4:=fun hu=>k504 hu
   let p5:=nn (fun hu=>k403 p2 hu p3 p4)
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k115 a1 hu
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=fun hu=>k291 hu p8
   let p10:=nn (fun hu=>k376 p5 hu p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=fun hu=>k42 hu p10
   let p13:=nn (fun hu=>k445 a1 p11 p12 hu)
   let p14:=fun hu=>k332 hu p13
   let p15:=nn (fun hu=>k62 a2 hu p14)
   let p16:=fun hu=>k328 p15 hu
   let p17:=fun hu=>k298 p5 hu
   let p18:=nn (fun hu=>k59 hu p3 p17)
   let p19:=fun hu=>k316 hu p18
   let p20:=fun hu=>k346 hu p13
   let p21:=nn (fun hu=>k65 hu p11 p20)
   let p22:=fun hu=>k341 p21 hu
   let p23:=fun hu=>k272 hu p21
   let p24:=fun hu=>k285 p10 hu
   let p25:=nn (fun hu=>k58 p19 p24 hu)
   let p26:=fun hu=>k133 hu p25
   k404 p16 a4 p3 p19 p22 p23 p13 p4 p26
  have k510:c 35 = 2 → c 42 ≠ 0 → c 4 = 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k115 a2 hu
   let p2:=nn (fun hu=>k46 p0 p1 hu)
   let p3:=fun hu=>k291 hu p2
   let p4:=nn (fun hu=>k376 a0 hu p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=fun hu=>k354 hu
   let p7:=fun hu=>k216 hu a0
   let p8:=nn (fun hu=>k26 p6 hu p7)
   let p9:=fun hu=>k213 p8 hu
   let p10:=nn (fun hu=>k450 a2 p9 hu)
   let p11:=fun hu=>k346 hu p10
   let p12:=nn (fun hu=>k65 hu p5 p11)
   let p13:=fun hu=>k341 p12 hu
   let p14:=fun hu=>k332 hu p10
   let p15:=nn (fun hu=>k62 a3 hu p14)
   let p16:=fun hu=>k328 p15 hu
   let p17:=fun hu=>k283 hu a0
   let p18:=fun hu=>k462 hu a1 p17 p5
   k67 p13 p16 p18
  have k511:c 43 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k59 hu a0 a2)
   let p1:=fun hu=>k307 hu p0
   let p2:=nn (fun hu=>k55 p1 a3 hu)
   let p3:=fun hu=>k504 hu
   k403 p2 a1 a0 p3
  have k512:c 5 = 0 → c 4 ≠ 2 → c 54 = 1 → c 39 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k508 hu
   let p1:=fun hu=>k83 a4 hu
   let p2:=fun hu=>k110 hu a0
   let p3:=nn (fun hu=>k6 p2 hu a1)
   let p4:=fun hu=>k126 a0 hu
   let p5:=fun hu=>k80 a4 hu
   let p6:=fun hu=>k509 hu p3 p4 a2 p5
   let p7:=nn (fun hu=>k73 p1 p6 hu)
   let p8:=fun hu=>k136 hu p7
   let p9:=nn (fun hu=>k12 hu p0 p8)
   let p10:=fun hu=>k131 p9 hu
   let p11:=fun hu=>k510 hu p10 p3 p4
   let p12:=fun hu=>k321 hu p7
   let p13:=nn (fun hu=>k511 hu p11 p12 a3)
   let p14:=fun hu=>k297 hu p13
   let p15:=nn (fun hu=>k47 hu p14 p11)
   let p16:=fun hu=>k281 hu p15
   let p17:=fun hu=>k317 hu p13
   let p18:=nn (fun hu=>k58 p10 p17 hu)
   let p19:=fun hu=>k286 hu p18
   let p20:=nn (fun hu=>k41 p16 hu p19)
   let p21:=fun hu=>k288 p20 hu
   let p22:=nn (fun hu=>k453 p3 p13 hu p8)
   let p23:=fun hu=>k346 hu p22
   let p24:=nn (fun hu=>k65 hu p21 p23)
   let p25:=fun hu=>k332 hu p22
   let p26:=nn (fun hu=>k62 p4 hu p25)
   let p27:=fun hu=>k328 p26 hu
   let p28:=fun hu=>k462 hu p10 p19 p21
   let p29:=nn (fun hu=>k67 hu p27 p28)
   k341 p24 p29
  have k513:c 32 = 1 → c 52 ≠ 1 → c 47 ≠ 0 → c 32 ≠ 2 → c 42 ≠ 0 → c 4 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=fun hu=>k462 hu a4 a3 p0
   let p2:=nn (fun hu=>k67 hu a1 p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=nn (fun hu=>k65 p3 p0 hu)
   let p5:=fun hu=>k346 p4 hu
   let p6:=fun hu=>k446 hu a2 a6 p5
   let p7:=fun hu=>k42 hu a0
   let p8:=fun hu=>k445 hu p0 p7 p5
   k6 p6 p8 a5
  have k514:c 47 ≠ 0 → c 32 ≠ 2 → c 42 ≠ 0 → c 35 ≠ 1 → c 47 ≠ 2 → c 4 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k62 a0 hu a4)
   let p1:=fun hu=>k328 p0 hu
   let p2:=fun hu=>k513 hu p1 a0 a1 a2 a5 a6
   let p3:=nn (fun hu=>k41 hu p2 a1)
   let p4:=fun hu=>k281 p3 hu
   let p5:=nn (fun hu=>k47 p4 a3 hu)
   let p6:=fun hu=>k510 p5 a2 hu a0
   let p7:=nn (fun hu=>k6 hu p6 a5)
   let p8:=nn (fun hu=>k376 p5 p2 hu)
   let p9:=fun hu=>k294 p8 hu
   k446 p7 a0 a6 p9
  have k515:c 55 = 1 → c 5 ≠ 0 → c 54 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k409 a2 a3 hu p0 a1)
   let p2:=fun hu=>k363 hu
   let p3:=fun hu=>k347 hu a0
   let p4:=nn (fun hu=>k66 p2 p3 hu)
   k178 p1 p4
  have k516:c 43 = 1 → c 55 ≠ 1 → c 47 ≠ 2 → c 4 ≠ 2 → c 5 ≠ 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k508 hu
   let p1:=fun hu=>k320 a0 hu
   let p2:=nn (fun hu=>k73 a5 p1 hu)
   let p3:=fun hu=>k136 hu p2
   let p4:=nn (fun hu=>k12 hu p0 p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k317 hu a0
   let p7:=nn (fun hu=>k58 p5 p6 hu)
   let p8:=fun hu=>k286 hu p7
   let p9:=fun hu=>k297 hu a0
   let p10:=nn (fun hu=>k514 hu p8 p5 p9 a2 a3 a4)
   let p11:=nn (fun hu=>k430 p10 hu a1)
   let p12:=nn (fun hu=>k462 p11 p5 p8 hu)
   let p13:=fun hu=>k288 hu p12
   let p14:=nn (fun hu=>k41 hu p13 p8)
   let p15:=fun hu=>k281 p14 hu
   let p16:=fun hu=>k330 p10 hu
   let p17:=fun hu=>k345 p12 hu
   let p18:=nn (fun hu=>k68 p16 p17 hu)
   let p19:=fun hu=>k294 hu p18
   let p20:=fun hu=>k376 hu p13 p19
   k47 p15 p9 p20
  have k517:c 35 ≠ 2 → c 43 ≠ 1 → c 19 ≠ 2 → c 39 ≠ 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k511 a1 a0 hu a3)
   let p1:=fun hu=>k309 hu p0
   let p2:=nn (fun hu=>k55 hu a3 p1)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k321 p0 hu
   let p5:=nn (fun hu=>k73 a4 hu p4)
   let p6:=fun hu=>k228 hu p5
   k27 p3 p6 a2
  have k518:c 50 = 1 → c 53 ≠ 0 → c 35 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k376 a2 p0 hu)
   let p2:=fun hu=>k345 a0 hu
   let p3:=nn (fun hu=>k68 a1 p2 hu)
   k294 p1 p3
  have k519:c 47 = 0 → c 42 ≠ 0 → c 35 = 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k430 a0 hu a3)
   let p1:=fun hu=>k283 hu a2
   let p2:=nn (fun hu=>k462 p0 a1 p1 hu)
   let p3:=fun hu=>k330 a0 hu
   k518 p2 p3 a2
  have k520:c 5 ≠ 1 → c 23 ≠ 2 → c 54 = 1 → c 39 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k449 hu a1 a0
   let p1:=fun hu=>k512 hu p0 a2 a3 a4
   let p2:=fun hu=>k80 a4 hu
   let p3:=fun hu=>k515 hu p1 a2 p2
   let p4:=nn (fun hu=>k9 p1 a0 hu)
   let p5:=fun hu=>k128 p4 hu
   let p6:=fun hu=>k83 a4 hu
   let p7:=fun hu=>k516 hu p3 p5 p0 a0 p6
   let p8:=fun hu=>k339 hu a2
   let p9:=nn (fun hu=>k64 p2 p8 hu)
   let p10:=fun hu=>k226 hu p9
   let p11:=nn (fun hu=>k517 hu p7 p10 a3 p6)
   let p12:=fun hu=>k283 hu p11
   let p13:=fun hu=>k298 p11 hu
   let p14:=nn (fun hu=>k59 hu p7 p13)
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k48 hu p11
   let p17:=nn (fun hu=>k514 hu p12 p15 p16 p5 p0 a0)
   k519 p17 p15 p11 p3
  have k521:c 43 ≠ 1 → c 47 = 0 → c 55 ≠ 1 → c 19 ≠ 2 → c 39 ≠ 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k517 hu a0 a3 a4 a5)
   let p1:=nn (fun hu=>k519 a1 hu p0 a2)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k298 p0 hu
   k59 p2 a0 p3
  have k522:c 54 = 1 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k507 hu
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k80 p1 hu
   let p3:=fun hu=>k339 hu a0
   let p4:=nn (fun hu=>k64 p2 p3 hu)
   let p5:=fun hu=>k277 hu p4
   let p6:=fun hu=>k258 hu a0
   let p7:=fun hu=>k444 hu p5 p6
   let p8:=nn (fun hu=>k520 hu p7 a0 a1 p1)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k124 p8 hu
   let p11:=fun hu=>k10 hu p8
   let p12:=nn (fun hu=>k407 p10 a0 hu p11 p2)
   let p13:=fun hu=>k304 p12 hu
   let p14:=fun hu=>k515 hu p11 a0 p2
   let p15:=nn (fun hu=>k71 p13 p14 hu)
   let p16:=fun hu=>k335 hu p15
   let p17:=nn (fun hu=>k62 hu p9 p16)
   let p18:=fun hu=>k226 hu p4
   let p19:=fun hu=>k83 p1 hu
   let p20:=nn (fun hu=>k521 hu p17 p14 p18 a1 p19)
   let p21:=fun hu=>k297 hu p20
   let p22:=fun hu=>k362 hu
   let p23:=nn (fun hu=>k430 p17 hu p14)
   let p24:=fun hu=>k337 hu p23
   let p25:=nn (fun hu=>k63 p22 hu p24)
   let p26:=fun hu=>k270 hu p25
   let p27:=fun hu=>k320 p20 hu
   let p28:=nn (fun hu=>k73 p19 p27 hu)
   let p29:=fun hu=>k136 hu p28
   let p30:=fun hu=>k384 hu p26 p29
   let p31:=fun hu=>k519 p17 p30 hu p14
   let p32:=nn (fun hu=>k47 hu p21 p31)
   let p33:=fun hu=>k281 hu p32
   let p34:=fun hu=>k317 hu p20
   let p35:=nn (fun hu=>k58 p30 p34 hu)
   let p36:=fun hu=>k286 hu p35
   let p37:=nn (fun hu=>k41 p33 hu p36)
   let p38:=nn (fun hu=>k462 p23 p30 p36 hu)
   k288 p37 p38
  have k523:c 47 ≠ 2 → c 5 ≠ 0 → c 47 ≠ 0 → c 55 ≠ 1 → c 43 = 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k62 a2 hu a0)
   let p1:=fun hu=>k127 hu p0
   let p2:=nn (fun hu=>k516 a4 a3 a0 hu p1 a5)
   let p3:=nn (fun hu=>k9 a1 p1 hu)
   k112 p2 p3
  have k524:c 5 ≠ 0 → c 47 ≠ 0 → c 55 ≠ 1 → c 37 ≠ 2 → c 43 = 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k523 hu a0 a1 a2 a4 a5)
   let p1:=fun hu=>k335 p0 hu
   let p2:=nn (fun hu=>k71 hu a2 p1)
   let p3:=fun hu=>k304 hu p2
   let p4:=fun hu=>k128 hu p0
   let p5:=nn (fun hu=>k9 a0 hu p4)
   let p6:=fun hu=>k124 p5 hu
   k50 p3 p6 a3
  have k525:c 5 = 0 → c 55 ≠ 1 → c 37 ≠ 2 → c 26 ≠ 0 → c 43 = 1 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 hu a0
   let p1:=fun hu=>k123 a0 hu
   let p2:=nn (fun hu=>k50 p1 hu a2)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k35 a3 p3 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k10 a0 hu
   let p7:=fun hu=>k449 hu p5 p6
   let p8:=nn (fun hu=>k6 p0 hu p7)
   let p9:=nn (fun hu=>k516 a4 a1 hu p7 p6 a5)
   let p10:=fun hu=>k332 p9 hu
   let p11:=fun hu=>k320 a4 hu
   let p12:=nn (fun hu=>k73 a5 p11 hu)
   let p13:=fun hu=>k136 hu p12
   k453 p8 a4 p10 p13
  have k526:c 43 = 1 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k522 hu a1 a2
   let p3:=fun hu=>k507 hu
   let p4:=nn (fun hu=>k2 hu p3 a2)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k320 a0 hu
   let p7:=fun hu=>k410 hu p5 p6 a2
   let p8:=nn (fun hu=>k412 hu p7 p2 p5 a1)
   let p9:=fun hu=>k303 p8 hu
   let p10:=nn (fun hu=>k69 hu p2 p9)
   let p11:=fun hu=>k179 hu p10
   let p12:=fun hu=>k361 hu
   let p13:=fun hu=>k300 p8 hu
   let p14:=nn (fun hu=>k61 p12 hu p13)
   let p15:=fun hu=>k175 hu p14
   let p16:=nn (fun hu=>k18 p11 p15 hu)
   let p17:=fun hu=>k178 p16 hu
   let p18:=nn (fun hu=>k66 p1 hu p17)
   let p19:=fun hu=>k347 p18 hu
   let p20:=fun hu=>k174 p16 hu
   let p21:=fun hu=>k257 hu p10
   let p22:=fun hu=>k83 p4 hu
   let p23:=fun hu=>k525 hu p19 p20 p21 a0 p22
   let p24:=nn (fun hu=>k524 p23 hu p19 p20 a0 p22)
   let p25:=nn (fun hu=>k430 p24 hu p19)
   let p26:=fun hu=>k508 hu
   let p27:=nn (fun hu=>k73 p22 p6 hu)
   let p28:=fun hu=>k136 hu p27
   let p29:=nn (fun hu=>k12 hu p26 p28)
   let p30:=fun hu=>k131 p29 hu
   let p31:=fun hu=>k317 hu a0
   let p32:=nn (fun hu=>k58 p30 p31 hu)
   let p33:=fun hu=>k286 hu p32
   let p34:=nn (fun hu=>k462 p25 p30 p33 hu)
   let p35:=fun hu=>k330 p24 hu
   let p36:=fun hu=>k518 p34 p35 hu
   let p37:=nn (fun hu=>k47 hu p0 p36)
   let p38:=fun hu=>k281 hu p37
   let p39:=fun hu=>k288 hu p34
   k41 p38 p39 p33
  have k527:c 55 ≠ 1 → c 47 = 0 → c 43 ≠ 1 → c 54 ≠ 1 → c 39 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k333 a1 hu
   let p1:=nn (fun hu=>k71 p0 a0 hu)
   let p2:=fun hu=>k83 a5 hu
   let p3:=nn (fun hu=>k521 a2 a1 a0 hu a4 p2)
   let p4:=fun hu=>k220 p3 hu
   let p5:=fun hu=>k439 hu a3 p4
   let p6:=nn (fun hu=>k392 p1 p5 hu)
   let p7:=fun hu=>k80 a5 hu
   let p8:=nn (fun hu=>k389 p6 a3 p4 p7 hu)
   let p9:=fun hu=>k126 hu a1
   let p10:=fun hu=>k124 hu p6
   let p11:=nn (fun hu=>k9 p9 p10 hu)
   k112 p8 p11
  have k528:c 42 = 0 → c 30 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k267 hu a0
   let p2:=nn (fun hu=>k39 p1 hu a1)
   let p3:=fun hu=>k139 hu p2
   let p4:=fun hu=>k131 hu a0
   let p5:=fun hu=>k508 hu
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k130 p6 hu
   k13 p0 p3 p7
  have k529:c 47 = 0 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k526 hu a1 a2
   let p2:=fun hu=>k522 hu a1 a2
   let p3:=fun hu=>k507 hu
   let p4:=nn (fun hu=>k2 hu p3 a2)
   let p5:=nn (fun hu=>k527 hu a0 p1 p2 a1 p4)
   let p6:=fun hu=>k72 p5 hu
   let p7:=nn (fun hu=>k390 a0 p6 hu)
   let p8:=fun hu=>k336 hu p7
   let p9:=nn (fun hu=>k63 p0 p8 hu)
   let p10:=fun hu=>k271 hu p9
   let p11:=fun hu=>k528 hu p10
   let p12:=fun hu=>k363 hu
   let p13:=fun hu=>k347 hu p5
   let p14:=nn (fun hu=>k66 p12 p13 hu)
   let p15:=fun hu=>k178 hu p14
   let p16:=fun hu=>k126 hu a0
   let p17:=fun hu=>k305 hu p5
   let p18:=fun hu=>k463 p15 hu p16 p17 a1 a2
   let p19:=nn (fun hu=>k55 hu a1 p18)
   let p20:=fun hu=>k307 p19 hu
   let p21:=nn (fun hu=>k59 p20 p1 hu)
   let p22:=fun hu=>k318 hu p21
   let p23:=nn (fun hu=>k58 p11 hu p22)
   let p24:=fun hu=>k268 hu p23
   let p25:=nn (fun hu=>k39 hu p24 p10)
   let p26:=fun hu=>k342 hu p7
   let p27:=fun hu=>k298 hu p21
   let p28:=nn (fun hu=>k441 p17 p15 p16 p11 p27 p1 hu)
   let p29:=fun hu=>k346 hu p28
   let p30:=nn (fun hu=>k65 hu p26 p29)
   k272 p25 p30
  have k530:c 4 = 1 → c 5 ≠ 2 → c 37 ≠ 1 → c 54 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k9 hu p0 a1)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k8 a0 hu
   let p4:=fun hu=>k368 hu p3 p0
   let p5:=nn (fun hu=>k32 p2 hu p4)
   let p6:=fun hu=>k243 p5 hu
   let p7:=fun hu=>k123 p1 hu
   let p8:=nn (fun hu=>k50 p7 a2 hu)
   let p9:=fun hu=>k256 hu p8
   let p10:=nn (fun hu=>k35 hu p6 p9)
   let p11:=fun hu=>k391 p5 hu a4
   let p12:=nn (fun hu=>k69 hu a3 p11)
   k257 p10 p12
  have k531:c 42 = 0 → c 33 ≠ 1 → c 53 ≠ 2 → c 52 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k284 hu a0
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k528 a0 hu)
   let p3:=fun hu=>k271 p2 hu
   let p4:=nn (fun hu=>k63 p1 hu p3)
   let p5:=fun hu=>k336 p4 hu
   let p6:=nn (fun hu=>k67 hu p5 a3)
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k274 p2 hu
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k288 hu p9
   let p11:=nn (fun hu=>k41 p0 p10 hu)
   let p12:=fun hu=>k421 hu p5 a4 p10 a2
   let p13:=nn (fun hu=>k43 p12 a1 hu)
   k280 p11 p13
  have k532:c 55 = 1 → c 47 ≠ 0 → c 43 ≠ 1 → c 54 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k62 a1 p0 hu)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k305 hu a0
   let p4:=fun hu=>k530 hu p2 p3 a3 a5
   let p5:=fun hu=>k332 p1 hu
   let p6:=fun hu=>k419 hu p4 p5
   let p7:=fun hu=>k355 hu
   let p8:=fun hu=>k233 hu a0
   let p9:=nn (fun hu=>k29 p7 p8 hu)
   let p10:=fun hu=>k232 p9 hu
   let p11:=fun hu=>k531 hu p6 p5 p10 a1
   let p12:=nn (fun hu=>k474 p11 hu a1 p6 a2 p5)
   let p13:=fun hu=>k298 p12 hu
   let p14:=nn (fun hu=>k59 hu a2 p13)
   let p15:=fun hu=>k307 hu p14
   let p16:=nn (fun hu=>k55 p15 a4 hu)
   let p17:=fun hu=>k223 hu p16
   let p18:=nn (fun hu=>k412 hu p17 a3 a5 a4)
   let p19:=fun hu=>k303 p18 hu
   let p20:=nn (fun hu=>k69 hu a3 p19)
   let p21:=fun hu=>k179 hu p20
   let p22:=fun hu=>k361 hu
   let p23:=fun hu=>k300 p18 hu
   let p24:=nn (fun hu=>k61 p22 hu p23)
   let p25:=fun hu=>k175 hu p24
   let p26:=fun hu=>k363 hu
   let p27:=fun hu=>k347 hu a0
   let p28:=nn (fun hu=>k66 p26 p27 hu)
   let p29:=fun hu=>k178 hu p28
   k18 p21 p25 p29
  have k533:c 47 = 2 → c 4 ≠ 1 → c 53 ≠ 2 → c 47 ≠ 0 → c 43 ≠ 1 → c 54 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k532 hu a3 a4 a5 a6 a7
   let p1:=fun hu=>k335 a0 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k304 hu p2
   let p4:=fun hu=>k419 hu a1 a2
   let p5:=fun hu=>k329 a0 hu
   let p6:=fun hu=>k531 hu p4 a2 p5 a3
   let p7:=nn (fun hu=>k474 p6 hu a3 p4 a4 a2)
   let p8:=fun hu=>k298 p7 hu
   let p9:=nn (fun hu=>k59 hu a4 p8)
   let p10:=fun hu=>k307 hu p9
   let p11:=nn (fun hu=>k55 p10 a6 hu)
   let p12:=fun hu=>k223 hu p11
   let p13:=nn (fun hu=>k412 hu p12 a5 a7 a6)
   let p14:=fun hu=>k303 p13 hu
   let p15:=nn (fun hu=>k69 hu a5 p14)
   let p16:=fun hu=>k179 hu p15
   let p17:=fun hu=>k361 hu
   let p18:=fun hu=>k300 p13 hu
   let p19:=nn (fun hu=>k61 p17 hu p18)
   let p20:=fun hu=>k175 hu p19
   let p21:=nn (fun hu=>k18 p16 p20 hu)
   let p22:=fun hu=>k174 p21 hu
   let p23:=nn (fun hu=>k50 p3 hu p22)
   let p24:=fun hu=>k124 hu p23
   let p25:=fun hu=>k446 hu a3 p24 a2
   let p26:=nn (fun hu=>k6 p25 a1 hu)
   let p27:=fun hu=>k257 hu p15
   let p28:=fun hu=>k255 hu p23
   let p29:=nn (fun hu=>k35 p27 p28 hu)
   let p30:=fun hu=>k244 hu p29
   k449 p26 p30 p24
  have k534:c 39 = 2 → c 37 ≠ 0 → c 23 = 2 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k467 a0 hu a2 a4)
   let p1:=fun hu=>k179 hu p0
   let p2:=fun hu=>k361 hu
   let p3:=fun hu=>k223 hu a0
   let p4:=fun hu=>k522 hu a3 a4
   let p5:=fun hu=>k507 hu
   let p6:=nn (fun hu=>k2 hu p5 a4)
   let p7:=fun hu=>k80 p6 hu
   let p8:=nn (fun hu=>k412 hu p3 p4 p7 a3)
   let p9:=fun hu=>k300 p8 hu
   let p10:=nn (fun hu=>k61 p2 hu p9)
   let p11:=fun hu=>k175 hu p10
   let p12:=fun hu=>k257 hu p0
   let p13:=fun hu=>k244 a2 hu
   let p14:=nn (fun hu=>k35 p12 hu p13)
   let p15:=fun hu=>k255 p14 hu
   let p16:=nn (fun hu=>k50 a1 p15 hu)
   let p17:=fun hu=>k174 hu p16
   k18 p1 p11 p17
  have k535:c 4 ≠ 1 → c 53 ≠ 2 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k529 hu a2 a3
   let p2:=fun hu=>k526 hu a2 a3
   let p3:=fun hu=>k522 hu a2 a3
   let p4:=fun hu=>k507 hu
   let p5:=nn (fun hu=>k2 hu p4 a3)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k533 hu a0 a1 p1 p2 p3 a2 p6
   let p8:=nn (fun hu=>k62 p1 hu p7)
   let p9:=fun hu=>k331 p8 hu
   let p10:=nn (fun hu=>k68 hu p9 a1)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k419 hu a0 a1
   let p13:=nn (fun hu=>k43 p11 p12 hu)
   let p14:=fun hu=>k214 hu p13
   let p15:=nn (fun hu=>k26 p0 hu p14)
   let p16:=fun hu=>k215 p15 hu
   let p17:=fun hu=>k127 hu p8
   let p18:=fun hu=>k446 hu p1 p17 a1
   let p19:=nn (fun hu=>k6 p18 a0 hu)
   let p20:=fun hu=>k112 p19 hu
   let p21:=nn (fun hu=>k9 hu p17 p20)
   let p22:=fun hu=>k123 p21 hu
   let p23:=nn (fun hu=>k449 p19 hu p17)
   let p24:=fun hu=>k534 hu p22 p23 a2 a3
   let p25:=nn (fun hu=>k55 hu a2 p24)
   let p26:=fun hu=>k307 p25 hu
   let p27:=nn (fun hu=>k59 p26 p2 hu)
   let p28:=fun hu=>k298 hu p27
   let p29:=nn (fun hu=>k47 hu p16 p28)
   let p30:=fun hu=>k281 hu p29
   let p31:=fun hu=>k280 hu p13
   let p32:=nn (fun hu=>k41 p30 hu p31)
   let p33:=fun hu=>k344 hu p10
   let p34:=nn (fun hu=>k437 p13 hu p28 p2)
   let p35:=nn (fun hu=>k528 p34 hu)
   let p36:=fun hu=>k274 p35 hu
   let p37:=nn (fun hu=>k65 p33 hu p36)
   k288 p32 p37
  have k536:c 53 ≠ 2 → c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k522 hu a1 a2
   let p1:=nn (fun hu=>k535 hu a0 a1 a2)
   let p2:=nn (fun hu=>k450 p1 hu a0)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k45 p2 hu
   let p5:=fun hu=>k376 hu p3 p4
   let p6:=fun hu=>k526 hu a1 a2
   let p7:=fun hu=>k507 hu
   let p8:=nn (fun hu=>k2 hu p7 a2)
   let p9:=fun hu=>k83 p8 hu
   let p10:=nn (fun hu=>k517 p5 p6 hu a1 p9)
   let p11:=fun hu=>k220 p10 hu
   let p12:=fun hu=>k80 p8 hu
   let p13:=fun hu=>k8 p1 hu
   let p14:=fun hu=>k389 hu p0 p11 p12 p13
   let p15:=nn (fun hu=>k530 p1 hu p14 p0 p12)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k50 hu p14 p16)
   let p18:=fun hu=>k529 hu a1 a2
   let p19:=fun hu=>k532 hu p18 p6 p0 a1 p12
   let p20:=fun hu=>k439 hu p0 p11
   let p21:=fun hu=>k392 hu p20 p14
   let p22:=nn (fun hu=>k71 hu p19 p21)
   k304 p17 p22
  have k537:c 19 = 2 → c 52 ≠ 1 → c 53 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=fun hu=>k28 hu a0
   k398 a3 p0 p1 a1 a2
  have k538:c 39 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k526 hu a0 a1
   let p1:=fun hu=>k529 hu a0 a1
   let p2:=nn (fun hu=>k536 hu a0 a1)
   let p3:=fun hu=>k332 hu p2
   let p4:=nn (fun hu=>k62 p1 hu p3)
   let p5:=fun hu=>k328 p4 hu
   let p6:=fun hu=>k507 hu
   let p7:=nn (fun hu=>k2 hu p6 a1)
   let p8:=fun hu=>k80 p7 hu
   let p9:=fun hu=>k537 hu p5 p2 p8
   let p10:=fun hu=>k83 p7 hu
   let p11:=nn (fun hu=>k517 hu p0 p9 a0 p10)
   let p12:=fun hu=>k294 hu p2
   let p13:=nn (fun hu=>k376 p11 hu p12)
   let p14:=fun hu=>k283 hu p11
   let p15:=fun hu=>k119 hu p2
   let p16:=fun hu=>k127 hu p4
   let p17:=nn (fun hu=>k513 p13 p5 p1 p14 hu p15 p16)
   let p18:=fun hu=>k298 p11 hu
   let p19:=nn (fun hu=>k59 hu p0 p18)
   k316 p17 p19
  have k539:c 53 = 2 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k507 hu
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k80 p1 hu
   let p3:=nn (fun hu=>k538 hu a1)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k56 p3 hu
   let p6:=fun hu=>k386 hu p4 p5
   let p7:=nn (fun hu=>k398 p2 p6 p4 hu a0)
   let p8:=fun hu=>k342 hu p7
   let p9:=fun hu=>k346 hu a0
   let p10:=nn (fun hu=>k65 hu p8 p9)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k362 hu
   let p13:=fun hu=>k336 hu p7
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k39 p11 hu p15)
   let p17:=fun hu=>k528 hu p15
   let p18:=fun hu=>k287 hu p10
   let p19:=fun hu=>k504 hu
   let p20:=fun hu=>k108 hu p3
   let p21:=nn (fun hu=>k5 p19 p20 hu)
   let p22:=fun hu=>k106 p21 hu
   let p23:=fun hu=>k308 p3 hu
   let p24:=fun hu=>k435 hu p18 p22 p23
   let p25:=nn (fun hu=>k58 p17 hu p24)
   k268 p16 p25
  have k540:c 52 = 1 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k336 hu a0
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k271 hu p2
   let p4:=fun hu=>k528 hu p3
   let p5:=fun hu=>k504 hu
   let p6:=nn (fun hu=>k538 hu a1)
   let p7:=fun hu=>k108 hu p6
   let p8:=nn (fun hu=>k5 p5 p7 hu)
   let p9:=fun hu=>k106 p8 hu
   let p10:=fun hu=>k308 p6 hu
   let p11:=fun hu=>k437 hu p4 p9 p10
   let p12:=fun hu=>k355 hu
   let p13:=fun hu=>k231 hu a0
   let p14:=nn (fun hu=>k29 p12 p13 hu)
   let p15:=fun hu=>k234 p14 hu
   let p16:=fun hu=>k539 hu a1
   let p17:=fun hu=>k440 hu p15 p4 p9 p10 p16
   let p18:=nn (fun hu=>k43 p17 hu p11)
   let p19:=fun hu=>k279 hu p18
   let p20:=fun hu=>k418 hu p11 p19 p4 p15 p16
   let p21:=fun hu=>k507 hu
   let p22:=nn (fun hu=>k2 hu p21 a1)
   let p23:=fun hu=>k80 p22 hu
   let p24:=fun hu=>k438 hu p4 p23 p9 p6 p16
   k420 a0 p20 p11 p19 p4 p24 p16
  have k541:c 42 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k538 hu a1)
   let p1:=fun hu=>k222 hu p0
   let p2:=fun hu=>k56 p0 hu
   let p3:=fun hu=>k386 hu p1 p2
   let p4:=fun hu=>k507 hu
   let p5:=nn (fun hu=>k2 hu p4 a1)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k388 hu p3 p6 p1
   let p8:=fun hu=>k439 hu p7 p3
   let p9:=fun hu=>k504 hu
   let p10:=fun hu=>k108 hu p0
   let p11:=nn (fun hu=>k5 p9 p10 hu)
   let p12:=fun hu=>k106 p11 hu
   let p13:=fun hu=>k539 hu a1
   let p14:=fun hu=>k438 hu a0 p6 p12 p0 p13
   let p15:=fun hu=>k308 p0 hu
   let p16:=nn (fun hu=>k441 hu p8 p14 a0 p12 p15 p13)
   let p17:=nn (fun hu=>k389 p16 p7 p3 p6 hu)
   let p18:=fun hu=>k124 hu p16
   let p19:=nn (fun hu=>k9 p14 p18 hu)
   k112 p17 p19
  have k542:c 4 = 2 → c 5 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k538 hu a2)
   let p1:=fun hu=>k222 hu p0
   let p2:=fun hu=>k56 p0 hu
   let p3:=fun hu=>k386 hu p1 p2
   let p4:=fun hu=>k507 hu
   let p5:=nn (fun hu=>k2 hu p4 a2)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k388 hu p3 p6 p1
   let p8:=fun hu=>k439 hu p7 p3
   let p9:=fun hu=>k112 a0 hu
   let p10:=nn (fun hu=>k9 a1 hu p9)
   let p11:=fun hu=>k124 p10 hu
   let p12:=fun hu=>k392 hu p8 p11
   let p13:=fun hu=>k540 hu a2
   let p14:=fun hu=>k390 hu p12 p13
   let p15:=fun hu=>k127 p10 hu
   let p16:=nn (fun hu=>k62 p14 p15 hu)
   let p17:=nn (fun hu=>k541 hu a2)
   let p18:=fun hu=>k8 hu a0
   let p19:=fun hu=>k119 a0 hu
   let p20:=fun hu=>k419 hu p18 p19
   let p21:=nn (fun hu=>k531 p17 p20 p19 hu p14)
   k329 p16 p21
  have k543:c 5 = 1 → c 47 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k541 hu a2)
   let p1:=fun hu=>k111 hu a0
   let p2:=fun hu=>k539 hu a2
   let p3:=fun hu=>k419 hu p1 p2
   let p4:=fun hu=>k127 a0 hu
   let p5:=nn (fun hu=>k62 a1 p4 hu)
   let p6:=fun hu=>k329 p5 hu
   k531 p0 p3 p2 p6 a1
  have k544:c 5 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k538 hu a1)
   let p1:=fun hu=>k222 hu p0
   let p2:=fun hu=>k56 p0 hu
   let p3:=fun hu=>k386 hu p1 p2
   let p4:=fun hu=>k507 hu
   let p5:=nn (fun hu=>k2 hu p4 a1)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k388 hu p3 p6 p1
   let p8:=fun hu=>k542 hu a0 a1
   let p9:=fun hu=>k389 hu p7 p3 p6 p8
   let p10:=fun hu=>k439 hu p7 p3
   let p11:=fun hu=>k392 hu p10 p9
   let p12:=fun hu=>k540 hu a1
   let p13:=fun hu=>k390 hu p11 p12
   let p14:=fun hu=>k543 hu p13 a1
   let p15:=nn (fun hu=>k9 a0 p14 hu)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k50 hu p9 p16)
   let p18:=fun hu=>k304 p17 hu
   let p19:=fun hu=>k128 p15 hu
   let p20:=nn (fun hu=>k62 p13 hu p19)
   let p21:=fun hu=>k334 p20 hu
   k71 p18 p21 p11
  have k545:c 4 = 1 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k544 hu a1)
   let p1:=fun hu=>k11 p0 hu
   let p2:=nn (fun hu=>k538 hu a1)
   let p3:=fun hu=>k222 hu p2
   let p4:=fun hu=>k56 p2 hu
   let p5:=fun hu=>k386 hu p3 p4
   let p6:=fun hu=>k507 hu
   let p7:=nn (fun hu=>k2 hu p6 a1)
   let p8:=fun hu=>k80 p7 hu
   let p9:=fun hu=>k388 hu p5 p8 p3
   let p10:=fun hu=>k8 a0 hu
   let p11:=fun hu=>k389 hu p9 p5 p8 p10
   k530 a0 p1 p11 p9 p8
  have k546:c 0 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k541 hu a0)
   let p1:=fun hu=>k284 hu p0
   let p2:=nn (fun hu=>k544 hu a0)
   let p3:=fun hu=>k126 p2 hu
   let p4:=fun hu=>k545 hu a0
   let p5:=fun hu=>k539 hu a0
   let p6:=fun hu=>k419 hu p4 p5
   let p7:=nn (fun hu=>k531 p0 p6 p5 hu p3)
   let p8:=fun hu=>k329 hu p7
   let p9:=nn (fun hu=>k62 p3 hu p8)
   let p10:=fun hu=>k331 p9 hu
   let p11:=nn (fun hu=>k68 hu p10 p5)
   let p12:=fun hu=>k344 hu p11
   let p13:=nn (fun hu=>k528 p0 hu)
   let p14:=fun hu=>k274 p13 hu
   let p15:=nn (fun hu=>k65 p12 hu p14)
   let p16:=fun hu=>k288 hu p15
   let p17:=fun hu=>k292 hu p11
   let p18:=nn (fun hu=>k43 p17 p6 hu)
   let p19:=fun hu=>k280 hu p18
   k41 p1 p16 p19
  have k547:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k79 hu a0
   k546 p0
  have k548:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k82 hu a0
   k546 p0
  have k549:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k85 hu a0
   k546 p0
  have k550:c 24 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k547 hu
   k33 p0 a0 p1
  have k551:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k245 hu a0
   k550 p0
  have k552:c 42 = 0 → c 32 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a1)
   let p2:=fun hu=>k288 p1 hu
   let p3:=nn (fun hu=>k528 a0 hu)
   let p4:=fun hu=>k274 p3 hu
   k65 a2 p2 p4
  have k553:c 43 ≠ 1 → c 42 ≠ 0 → c 33 = 2 → c 36 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k548 hu
   let p1:=nn (fun hu=>k64 a4 hu p0)
   let p2:=fun hu=>k339 p1 hu
   let p3:=fun hu=>k504 hu
   let p4:=nn (fun hu=>k437 a2 a1 hu a0)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k5 p3 hu p5)
   let p7:=fun hu=>k108 p6 hu
   let p8:=nn (fun hu=>k412 a3 hu p2 a4 p7)
   let p9:=fun hu=>k298 p4 hu
   let p10:=nn (fun hu=>k59 hu a0 p9)
   let p11:=fun hu=>k307 hu p10
   let p12:=nn (fun hu=>k55 p11 p7 hu)
   k223 p8 p12
  have k554:c 42 ≠ 0 → c 33 = 2 → c 49 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k553 hu a0 a1 a3 a2)
   let p1:=fun hu=>k320 p0 hu
   let p2:=fun hu=>k549 hu
   let p3:=nn (fun hu=>k73 hu p1 p2)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k508 hu
   let p6:=fun hu=>k317 hu p0
   let p7:=nn (fun hu=>k58 a0 p6 hu)
   let p8:=fun hu=>k133 hu p7
   k12 p4 p5 p8
  have k555:c 53 = 0 → c 36 ≠ 2 → c 49 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k43 p0 a3 hu)
   let p2:=fun hu=>k280 hu p1
   let p3:=fun hu=>k344 hu a0
   let p4:=fun hu=>k552 hu p2 p3
   k554 p4 p1 a2 a1
  have k556:c 43 ≠ 1 → c 47 = 2 → c 49 ≠ 0 → c 47 ≠ 0 → c 4 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k504 hu
   let p1:=fun hu=>k8 hu a4
   let p2:=fun hu=>k119 a4 hu
   let p3:=fun hu=>k548 hu
   let p4:=nn (fun hu=>k64 a2 hu p3)
   let p5:=fun hu=>k339 p4 hu
   let p6:=nn (fun hu=>k533 a1 p1 p2 a3 a0 p5 hu a2)
   let p7:=fun hu=>k108 hu p6
   let p8:=fun hu=>k419 hu p1 p2
   let p9:=fun hu=>k329 a1 hu
   let p10:=fun hu=>k531 hu p8 p2 p9 a3
   let p11:=nn (fun hu=>k474 p10 hu a3 p8 a0 p2)
   let p12:=fun hu=>k106 hu p11
   k5 p0 p7 p12
  have k557:c 49 ≠ 0 → c 37 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k124 hu a1
   let p1:=fun hu=>k112 a2 hu
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k126 p2 hu
   let p4:=fun hu=>k255 hu a1
   let p5:=nn (fun hu=>k449 a2 hu p0)
   let p6:=fun hu=>k244 p5 hu
   let p7:=nn (fun hu=>k35 hu p4 p6)
   let p8:=fun hu=>k257 p7 hu
   let p9:=fun hu=>k548 hu
   let p10:=nn (fun hu=>k64 a0 hu p9)
   let p11:=fun hu=>k339 p10 hu
   let p12:=nn (fun hu=>k69 p8 p11 hu)
   let p13:=fun hu=>k303 hu p12
   let p14:=fun hu=>k8 hu a2
   let p15:=fun hu=>k119 a2 hu
   let p16:=fun hu=>k419 hu p14 p15
   let p17:=fun hu=>k555 hu p13 a0 p16
   let p18:=nn (fun hu=>k68 p17 hu p15)
   let p19:=fun hu=>k331 hu p18
   let p20:=nn (fun hu=>k62 p3 p19 hu)
   let p21:=nn (fun hu=>k556 hu p20 a0 p3 a2)
   let p22:=fun hu=>k320 p21 hu
   let p23:=fun hu=>k549 hu
   let p24:=nn (fun hu=>k73 hu p22 p23)
   let p25:=fun hu=>k134 hu p24
   let p26:=fun hu=>k508 hu
   let p27:=fun hu=>k329 p20 hu
   let p28:=fun hu=>k531 hu p16 p15 p27 p3
   let p29:=fun hu=>k317 hu p21
   let p30:=nn (fun hu=>k58 p28 p29 hu)
   let p31:=fun hu=>k133 hu p30
   k12 p25 p26 p31
  have k558:c 43 = 1 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k549 hu
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=fun hu=>k508 hu
   let p5:=fun hu=>k317 hu a0
   let p6:=nn (fun hu=>k58 a1 p5 hu)
   let p7:=fun hu=>k133 hu p6
   k12 p3 p4 p7
  have k559:c 42 ≠ 0 → c 37 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k557 hu a1 a2)
   let p1:=fun hu=>k224 hu p0
   let p2:=fun hu=>k558 hu a0
   let p3:=fun hu=>k124 hu a1
   let p4:=fun hu=>k112 a2 hu
   let p5:=nn (fun hu=>k9 hu p3 p4)
   let p6:=fun hu=>k126 p5 hu
   let p7:=fun hu=>k8 hu a2
   let p8:=fun hu=>k119 a2 hu
   let p9:=fun hu=>k419 hu p7 p8
   let p10:=nn (fun hu=>k474 a0 hu p6 p9 p2 p8)
   let p11:=fun hu=>k298 p10 hu
   let p12:=nn (fun hu=>k59 hu p2 p11)
   let p13:=fun hu=>k319 p12 hu
   let p14:=fun hu=>k549 hu
   let p15:=nn (fun hu=>k73 p13 hu p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=fun hu=>k307 hu p12
   let p18:=fun hu=>k504 hu
   let p19:=fun hu=>k106 hu p10
   let p20:=nn (fun hu=>k5 p18 hu p19)
   let p21:=fun hu=>k108 p20 hu
   let p22:=nn (fun hu=>k55 p17 p21 hu)
   let p23:=fun hu=>k223 hu p22
   k27 p1 p16 p23
  have k560:c 42 = 0 → c 47 ≠ 0 → c 53 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k531 a0 a3 a2 hu a1)
   let p1:=fun hu=>k329 hu p0
   let p2:=nn (fun hu=>k62 a1 hu p1)
   let p3:=fun hu=>k331 p2 hu
   let p4:=nn (fun hu=>k68 hu p3 a2)
   let p5:=fun hu=>k344 hu p4
   let p6:=nn (fun hu=>k552 a0 hu p5)
   let p7:=fun hu=>k292 hu p4
   let p8:=nn (fun hu=>k43 p7 a3 hu)
   k280 p6 p8
  have k561:c 37 = 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k124 hu a0
   let p1:=fun hu=>k112 a1 hu
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=nn (fun hu=>k559 hu a0 a1)
   let p4:=fun hu=>k119 a1 hu
   let p5:=fun hu=>k8 hu a1
   let p6:=fun hu=>k419 hu p5 p4
   let p7:=nn (fun hu=>k560 p3 hu p4 p6)
   k126 p2 p7
  have k562:c 19 ≠ 1 → c 39 ≠ 2 → c 26 ≠ 0 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 hu a0 a1
   let p1:=nn (fun hu=>k439 a3 hu p0)
   let p2:=nn (fun hu=>k388 p1 p0 hu a0)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k551 hu
   let p5:=fun hu=>k258 hu p1
   let p6:=nn (fun hu=>k35 a2 p5 hu)
   let p7:=fun hu=>k253 p6 hu
   k40 p3 p4 p7
  have k563:c 49 = 0 → c 26 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a2)
   let p2:=fun hu=>k258 hu p1
   let p3:=fun hu=>k275 hu a0
   let p4:=fun hu=>k551 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k253 hu p5
   k35 a1 p2 p6
  have k564:c 42 = 0 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k561 hu a1
   let p1:=fun hu=>k119 a1 hu
   let p2:=fun hu=>k8 hu a1
   let p3:=fun hu=>k419 hu p2 p1
   let p4:=nn (fun hu=>k560 a0 hu p1 p3)
   let p5:=fun hu=>k362 hu
   let p6:=nn (fun hu=>k528 a0 hu)
   let p7:=fun hu=>k271 p6 hu
   let p8:=nn (fun hu=>k63 p5 hu p7)
   let p9:=fun hu=>k336 p8 hu
   let p10:=nn (fun hu=>k390 p4 hu p9)
   let p11:=nn (fun hu=>k392 p10 hu p0)
   let p12:=fun hu=>k174 p11 hu
   let p13:=nn (fun hu=>k50 hu p0 p12)
   let p14:=fun hu=>k254 hu p13
   let p15:=fun hu=>k181 p11 hu
   let p16:=fun hu=>k563 hu p14 p15
   let p17:=fun hu=>k548 hu
   let p18:=nn (fun hu=>k64 p16 hu p17)
   let p19:=fun hu=>k225 hu p18
   let p20:=fun hu=>k339 p18 hu
   let p21:=nn (fun hu=>k439 p11 p20 hu)
   let p22:=fun hu=>k220 hu p21
   let p23:=nn (fun hu=>k27 hu p19 p22)
   let p24:=fun hu=>k227 p23 hu
   let p25:=fun hu=>k316 a0 hu
   let p26:=nn (fun hu=>k562 p19 hu p14 p11)
   let p27:=fun hu=>k309 p26 hu
   let p28:=nn (fun hu=>k59 p25 hu p27)
   let p29:=fun hu=>k320 p28 hu
   let p30:=fun hu=>k549 hu
   k73 p24 p29 p30
  have k565:c 12 = 2 → c 49 = 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k564 hu a2
   let p1:=fun hu=>k339 a1 hu
   let p2:=nn (fun hu=>k439 a0 p1 hu)
   let p3:=fun hu=>k225 hu a1
   let p4:=nn (fun hu=>k386 p2 p3 hu)
   let p5:=fun hu=>k558 hu p0
   let p6:=fun hu=>k504 hu
   let p7:=nn (fun hu=>k403 p4 hu p5 p6)
   let p8:=fun hu=>k363 hu
   let p9:=fun hu=>k178 a0 hu
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k347 p10 hu
   let p12:=fun hu=>k519 hu p0 p7 p11
   let p13:=fun hu=>k561 hu a2
   let p14:=fun hu=>k174 a0 hu
   let p15:=nn (fun hu=>k50 hu p13 p14)
   let p16:=fun hu=>k123 hu p15
   let p17:=fun hu=>k112 a2 hu
   let p18:=nn (fun hu=>k9 p16 hu p17)
   let p19:=fun hu=>k127 p18 hu
   let p20:=fun hu=>k304 p15 hu
   let p21:=nn (fun hu=>k71 p20 p11 hu)
   let p22:=fun hu=>k335 hu p21
   k62 p12 p19 p22
  have k566:c 37 = 0 → c 49 ≠ 0 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k172 hu a0
   let p2:=fun hu=>k548 hu
   let p3:=nn (fun hu=>k64 a1 hu p2)
   let p4:=fun hu=>k565 hu p3 a2
   let p5:=nn (fun hu=>k18 p1 hu p4)
   let p6:=fun hu=>k175 p5 hu
   let p7:=nn (fun hu=>k61 p0 p6 hu)
   let p8:=fun hu=>k300 hu p7
   let p9:=fun hu=>k339 p3 hu
   let p10:=fun hu=>k504 hu
   let p11:=fun hu=>k51 a0 hu
   let p12:=fun hu=>k123 hu a0
   let p13:=fun hu=>k564 hu a2
   let p14:=fun hu=>k558 hu p13
   let p15:=fun hu=>k119 a2 hu
   let p16:=nn (fun hu=>k441 p11 p4 p12 p13 hu p14 p15)
   let p17:=fun hu=>k106 hu p16
   let p18:=nn (fun hu=>k5 p10 hu p17)
   let p19:=fun hu=>k108 p18 hu
   let p20:=nn (fun hu=>k412 p8 hu p9 a1 p19)
   let p21:=fun hu=>k298 p16 hu
   let p22:=nn (fun hu=>k59 hu p14 p21)
   let p23:=fun hu=>k307 hu p22
   let p24:=nn (fun hu=>k55 p23 p19 hu)
   k223 p20 p24
  have k567:c 36 = 2 → c 12 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k69 hu a2 p0)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k361 hu
   let p4:=fun hu=>k300 a0 hu
   let p5:=nn (fun hu=>k61 p3 hu p4)
   let p6:=fun hu=>k175 hu p5
   k18 p2 p6 a1
  have k568:c 49 ≠ 0 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k566 hu a0 a1
   let p1:=fun hu=>k561 hu a1
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k548 hu
   let p5:=nn (fun hu=>k64 a0 hu p4)
   let p6:=fun hu=>k339 p5 hu
   let p7:=fun hu=>k567 hu p3 p6
   let p8:=fun hu=>k504 hu
   let p9:=fun hu=>k8 hu a1
   let p10:=fun hu=>k119 a1 hu
   let p11:=fun hu=>k419 hu p9 p10
   let p12:=fun hu=>k564 hu a1
   let p13:=fun hu=>k554 p12 hu a0 p7
   let p14:=nn (fun hu=>k43 hu p11 p13)
   let p15:=fun hu=>k306 p2 hu
   let p16:=fun hu=>k558 hu p12
   let p17:=nn (fun hu=>k440 p14 p15 p12 hu p16 p10)
   let p18:=fun hu=>k106 hu p17
   let p19:=nn (fun hu=>k5 p8 hu p18)
   let p20:=fun hu=>k108 p19 hu
   let p21:=nn (fun hu=>k412 p7 hu p6 a0 p20)
   let p22:=fun hu=>k298 p17 hu
   let p23:=nn (fun hu=>k59 hu p16 p22)
   let p24:=fun hu=>k307 hu p23
   let p25:=nn (fun hu=>k55 p24 p20 hu)
   k223 p21 p25
  have k569:c 35 ≠ 2 → c 12 ≠ 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k561 hu a2
   let p1:=fun hu=>k392 hu a1 p0
   let p2:=fun hu=>k564 hu a2
   let p3:=fun hu=>k558 hu p2
   let p4:=fun hu=>k119 a2 hu
   let p5:=fun hu=>k440 hu p1 p2 a0 p3 p4
   let p6:=fun hu=>k8 hu a2
   let p7:=fun hu=>k419 hu p6 p4
   let p8:=fun hu=>k437 hu p2 a0 p3
   k43 p5 p7 p8
  have k570:c 35 = 2 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k568 hu a1)
   let p1:=fun hu=>k224 hu p0
   let p2:=fun hu=>k564 hu a1
   let p3:=fun hu=>k558 hu p2
   let p4:=fun hu=>k298 a0 hu
   let p5:=nn (fun hu=>k59 hu p3 p4)
   let p6:=fun hu=>k319 p5 hu
   let p7:=fun hu=>k549 hu
   let p8:=nn (fun hu=>k73 p6 hu p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k307 hu p5
   let p11:=fun hu=>k504 hu
   let p12:=fun hu=>k106 hu a0
   let p13:=nn (fun hu=>k5 p11 hu p12)
   let p14:=fun hu=>k108 p13 hu
   let p15:=nn (fun hu=>k55 p10 p14 hu)
   let p16:=fun hu=>k223 hu p15
   k27 p1 p9 p16
  have k571:c 4 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k568 hu a0)
   let p1:=fun hu=>k570 hu a0
   let p2:=nn (fun hu=>k569 p1 hu a0)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k563 p0 hu p3)
   let p5:=fun hu=>k561 hu a0
   let p6:=fun hu=>k174 p2 hu
   let p7:=nn (fun hu=>k50 hu p5 p6)
   k254 p4 p7
  have k572:c 26 = 0 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k571 hu
   let p2:=fun hu=>k254 a0 hu
   let p3:=nn (fun hu=>k50 p2 hu a1)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k368 hu p1 p4
   let p6:=nn (fun hu=>k32 p0 hu p5)
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k251 a0 hu
   let p9:=fun hu=>k551 hu
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=fun hu=>k249 hu p10
   let p12:=nn (fun hu=>k34 p7 hu p11)
   k240 p6 p12
  have k573:c 5 ≠ 1 → c 4 = 0 → c 47 ≠ 0 → c 42 ≠ 0 → c 32 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 a1 hu
   let p1:=nn (fun hu=>k9 p0 a0 hu)
   let p2:=fun hu=>k7 a1 hu
   let p3:=nn (fun hu=>k514 a2 a4 a3 a5 hu p2 a0)
   k128 p1 p3
  have k574:c 43 ≠ 1 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k174 a1 hu
   let p1:=fun hu=>k572 hu p0
   let p2:=fun hu=>k181 a1 hu
   let p3:=fun hu=>k563 hu p1 p2
   let p4:=fun hu=>k548 hu
   let p5:=nn (fun hu=>k64 p3 hu p4)
   let p6:=fun hu=>k225 hu p5
   let p7:=nn (fun hu=>k562 p6 hu p1 a1)
   let p8:=fun hu=>k309 p7 hu
   let p9:=nn (fun hu=>k59 hu a0 p8)
   let p10:=fun hu=>k316 hu p9
   let p11:=fun hu=>k504 hu
   let p12:=nn (fun hu=>k403 p7 hu a0 p11)
   let p13:=fun hu=>k363 hu
   let p14:=fun hu=>k178 a1 hu
   let p15:=nn (fun hu=>k66 p13 hu p14)
   let p16:=fun hu=>k347 p15 hu
   let p17:=fun hu=>k519 hu p10 p12 p16
   let p18:=fun hu=>k510 p12 p10 hu p17
   let p19:=fun hu=>k571 hu
   let p20:=nn (fun hu=>k6 hu p18 p19)
   let p21:=fun hu=>k283 hu p12
   let p22:=fun hu=>k48 hu p12
   let p23:=nn (fun hu=>k573 hu p20 p17 p10 p21 p22)
   let p24:=fun hu=>k127 p23 hu
   let p25:=nn (fun hu=>k62 p17 p24 hu)
   let p26:=fun hu=>k332 p25 hu
   let p27:=fun hu=>k339 p5 hu
   let p28:=fun hu=>k56 hu p7
   k533 p25 p18 p26 p17 a0 p27 p28 p3
  have k575:c 19 ≠ 1 → c 12 = 2 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k562 a0 hu a2 a1)
   let p1:=fun hu=>k223 hu p0
   let p2:=nn (fun hu=>k27 hu a0 p1)
   let p3:=nn (fun hu=>k574 hu a1)
   let p4:=fun hu=>k320 p3 hu
   let p5:=fun hu=>k549 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   k227 p2 p6
  have k576:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k572 hu p0
   let p2:=fun hu=>k181 a0 hu
   let p3:=fun hu=>k563 hu p1 p2
   let p4:=nn (fun hu=>k575 hu a0 p1)
   let p5:=fun hu=>k225 p4 hu
   let p6:=fun hu=>k548 hu
   k64 p3 p5 p6
  have k577:c 5 = 1 → c 47 ≠ 0 → c 42 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=nn (fun hu=>k62 a1 p0 hu)
   let p2:=fun hu=>k332 p1 hu
   let p3:=fun hu=>k111 hu a0
   let p4:=fun hu=>k419 hu p3 p2
   k560 a2 a1 p2 p4
  have k578:c 37 ≠ 1 → c 23 ≠ 1 → c 42 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k564 a2 hu
   let p1:=fun hu=>k576 hu
   let p2:=fun hu=>k392 hu p1 a0
   let p3:=fun hu=>k362 hu
   let p4:=nn (fun hu=>k528 a2 hu)
   let p5:=fun hu=>k271 p4 hu
   let p6:=nn (fun hu=>k63 p3 hu p5)
   let p7:=fun hu=>k336 p6 hu
   let p8:=fun hu=>k390 hu p2 p7
   let p9:=fun hu=>k577 hu p8 a2
   let p10:=fun hu=>k368 hu p0 p9
   let p11:=nn (fun hu=>k32 hu a1 p10)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k9 p12 p9 hu)
   let p14:=fun hu=>k125 p13 hu
   let p15:=nn (fun hu=>k50 hu a0 p14)
   let p16:=fun hu=>k304 p15 hu
   let p17:=fun hu=>k128 p13 hu
   let p18:=nn (fun hu=>k62 p8 hu p17)
   let p19:=fun hu=>k334 p18 hu
   k71 p16 p19 p2
  have k579:c 31 = 2 → c 42 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k249 hu a0
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k578 hu p3 a1)
   let p5:=fun hu=>k53 p4 hu
   let p6:=fun hu=>k572 hu p5
   let p7:=fun hu=>k255 hu p4
   let p8:=fun hu=>k253 hu a0
   k35 p6 p7 p8
  have k580:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k576 hu
   let p1:=fun hu=>k551 hu
   let p2:=nn (fun hu=>k558 a0 hu)
   let p3:=fun hu=>k579 hu p2
   let p4:=nn (fun hu=>k40 hu p1 p3)
   let p5:=fun hu=>k275 p4 hu
   let p6:=fun hu=>k548 hu
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k339 p7 hu
   let p9:=fun hu=>k567 hu p0 p8
   let p10:=fun hu=>k564 p2 hu
   let p11:=fun hu=>k389 hu p8 p9 p5 p10
   let p12:=fun hu=>k392 hu p0 p11
   let p13:=fun hu=>k362 hu
   let p14:=nn (fun hu=>k528 p2 hu)
   let p15:=fun hu=>k271 p14 hu
   let p16:=nn (fun hu=>k63 p13 hu p15)
   let p17:=fun hu=>k336 p16 hu
   let p18:=fun hu=>k390 hu p12 p17
   let p19:=nn (fun hu=>k578 p11 hu p2)
   let p20:=fun hu=>k121 hu p19
   let p21:=fun hu=>k225 hu p7
   let p22:=fun hu=>k398 p5 p9 p21 p17 hu
   let p23:=fun hu=>k446 hu p18 p20 p22
   let p24:=nn (fun hu=>k6 p23 hu p10)
   let p25:=nn (fun hu=>k530 p24 hu p11 p8 p5)
   let p26:=fun hu=>k128 p25 hu
   let p27:=nn (fun hu=>k62 p18 hu p26)
   let p28:=fun hu=>k251 hu p4
   let p29:=fun hu=>k243 p19 hu
   let p30:=nn (fun hu=>k35 p28 p29 hu)
   let p31:=fun hu=>k256 p30 hu
   let p32:=nn (fun hu=>k50 hu p11 p31)
   let p33:=fun hu=>k304 p32 hu
   let p34:=nn (fun hu=>k71 p33 hu p12)
   k334 p27 p34
  have k581:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k576 hu
   let p1:=fun hu=>k551 hu
   let p2:=fun hu=>k579 hu a0
   let p3:=nn (fun hu=>k40 hu p1 p2)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k548 hu
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k339 p6 hu
   let p8:=fun hu=>k225 hu p6
   let p9:=fun hu=>k316 a0 hu
   let p10:=fun hu=>k580 hu
   let p11:=nn (fun hu=>k59 p9 p10 hu)
   let p12:=fun hu=>k309 hu p11
   let p13:=fun hu=>k386 hu p8 p12
   let p14:=fun hu=>k564 a0 hu
   let p15:=fun hu=>k389 hu p7 p13 p4 p14
   let p16:=fun hu=>k392 hu p0 p15
   let p17:=fun hu=>k362 hu
   let p18:=nn (fun hu=>k528 a0 hu)
   let p19:=fun hu=>k271 p18 hu
   let p20:=nn (fun hu=>k63 p17 hu p19)
   let p21:=fun hu=>k336 p20 hu
   let p22:=fun hu=>k390 hu p16 p21
   let p23:=nn (fun hu=>k578 p15 hu a0)
   let p24:=fun hu=>k121 hu p23
   let p25:=fun hu=>k398 p4 p13 p8 p21 hu
   let p26:=fun hu=>k446 hu p22 p24 p25
   let p27:=nn (fun hu=>k6 p26 hu p14)
   let p28:=nn (fun hu=>k530 p27 hu p15 p7 p4)
   let p29:=fun hu=>k128 p28 hu
   let p30:=nn (fun hu=>k62 p22 hu p29)
   let p31:=fun hu=>k251 hu p3
   let p32:=fun hu=>k243 p23 hu
   let p33:=nn (fun hu=>k35 p31 p32 hu)
   let p34:=fun hu=>k256 p33 hu
   let p35:=nn (fun hu=>k50 hu p15 p34)
   let p36:=fun hu=>k304 p35 hu
   let p37:=nn (fun hu=>k71 p36 hu p16)
   k334 p30 p37
  have k582:c 35 = 2 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k580 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k307 hu p2
   let p4:=fun hu=>k504 hu
   let p5:=fun hu=>k106 hu a0
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k108 p6 hu
   k55 p3 p7 a1
  have k583:c 35 ≠ 2 → c 52 = 1 → c 5 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu a1
   let p1:=fun hu=>k576 hu
   let p2:=fun hu=>k581 hu
   let p3:=fun hu=>k580 hu
   let p4:=nn (fun hu=>k441 a3 p1 a2 p2 a0 p3 hu)
   let p5:=fun hu=>k346 hu p4
   let p6:=nn (fun hu=>k65 hu p0 p5)
   let p7:=fun hu=>k272 hu p6
   let p8:=fun hu=>k362 hu
   let p9:=fun hu=>k336 hu a1
   let p10:=nn (fun hu=>k63 p8 p9 hu)
   let p11:=fun hu=>k271 hu p10
   let p12:=nn (fun hu=>k39 p7 hu p11)
   let p13:=fun hu=>k287 hu p6
   let p14:=fun hu=>k435 hu p13 a0 p3
   let p15:=nn (fun hu=>k58 p2 hu p14)
   k268 p12 p15
  have k584:c 35 = 2 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k582 a0 hu)
   let p1:=fun hu=>k56 hu p0
   let p2:=fun hu=>k411 hu a1 p1
   let p3:=fun hu=>k223 hu p0
   let p4:=nn (fun hu=>k27 p2 hu p3)
   let p5:=fun hu=>k580 hu
   let p6:=fun hu=>k298 a0 hu
   let p7:=nn (fun hu=>k59 hu p5 p6)
   let p8:=fun hu=>k319 p7 hu
   let p9:=fun hu=>k549 hu
   let p10:=nn (fun hu=>k73 p8 hu p9)
   k228 p4 p10
  have k585:c 37 = 0 → c 37 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k576 hu
   let p1:=fun hu=>k392 hu p0 a1
   let p2:=fun hu=>k172 hu a0
   let p3:=nn (fun hu=>k18 p2 hu p0)
   let p4:=fun hu=>k180 p3 hu
   let p5:=fun hu=>k567 hu p0 p4
   let p6:=fun hu=>k584 hu p5
   let p7:=fun hu=>k123 hu a0
   let p8:=fun hu=>k583 p6 hu p7 a1
   let p9:=fun hu=>k390 hu p1 p8
   let p10:=fun hu=>k304 a0 hu
   let p11:=nn (fun hu=>k71 p10 hu p1)
   let p12:=fun hu=>k334 hu p11
   let p13:=fun hu=>k581 hu
   let p14:=fun hu=>k580 hu
   let p15:=nn (fun hu=>k441 a1 p0 p7 p13 p6 p14 hu)
   let p16:=fun hu=>k332 hu p15
   k62 p9 p12 p16
  have k586:c 5 ≠ 0 → c 35 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k585 hu a2
   let p1:=nn (fun hu=>k50 p0 a2 hu)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k583 a1 hu a0 a2
   let p4:=fun hu=>k390 hu p2 p3
   let p5:=fun hu=>k125 hu p1
   let p6:=nn (fun hu=>k9 a0 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k576 hu
   let p9:=fun hu=>k581 hu
   let p10:=fun hu=>k580 hu
   let p11:=nn (fun hu=>k441 a2 p8 a0 p9 a1 p10 hu)
   let p12:=fun hu=>k332 hu p11
   k62 p4 p7 p12
  have k587:c 23 = 1 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k35 hu p0 a1)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k551 hu
   let p4:=fun hu=>k358 hu
   let p5:=fun hu=>k240 a0 hu
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k249 p6 hu
   k40 p2 p3 p7
  have k588:c 5 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k580 hu
   let p1:=nn (fun hu=>k586 a0 hu a1)
   let p2:=fun hu=>k298 p1 hu
   let p3:=nn (fun hu=>k59 hu p0 p2)
   let p4:=fun hu=>k319 p3 hu
   let p5:=fun hu=>k549 hu
   let p6:=nn (fun hu=>k73 p4 hu p5)
   let p7:=fun hu=>k228 hu p6
   let p8:=nn (fun hu=>k584 p1 hu)
   let p9:=fun hu=>k220 hu p8
   let p10:=nn (fun hu=>k27 hu p7 p9)
   let p11:=fun hu=>k576 hu
   let p12:=nn (fun hu=>k567 p8 p11 hu)
   let p13:=fun hu=>k585 hu a1
   let p14:=nn (fun hu=>k50 p13 a1 hu)
   let p15:=fun hu=>k256 hu p14
   let p16:=nn (fun hu=>k405 p12 p15 a0 a1 hu)
   k224 p10 p16
  have k589:c 37 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k588 hu a1)
   let p1:=fun hu=>k120 p0 hu
   let p2:=nn (fun hu=>k50 a0 a1 hu)
   let p3:=fun hu=>k256 hu p2
   let p4:=fun hu=>k587 hu p3
   let p5:=fun hu=>k571 hu
   let p6:=fun hu=>k10 p0 hu
   let p7:=fun hu=>k368 hu p5 p6
   k32 p1 p4 p7
  have k590:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k52 hu a0
   let p1:=fun hu=>k53 hu a0
   k589 p0 p1
  have k591:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k585 hu p0
   k589 p1 p0
  have k592:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=fun hu=>k585 hu p0
   k589 p1 p0
  have k593:c 26 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k572 a0 hu)
   k590 p0
  have k594:c 12 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k591 hu
   let p1:=fun hu=>k576 hu
   k18 a0 p0 p1
  have k595:c 26 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k593 hu
   let p1:=fun hu=>k592 hu
   k35 p0 p1 a0
  have k596:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k594 p0
  have k597:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k253 hu a0
   k595 p0
  have k598:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k259 hu a0
   k595 p0
  have k599:c 31 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k551 hu
   let p1:=fun hu=>k597 hu
   k40 a0 p0 p1
  have k600:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k275 hu a0
   k599 p0
  have k601:c 54 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k596 hu
   let p1:=fun hu=>k598 hu
   k69 p0 a0 p1
  have k602:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k600 hu
   let p1:=fun hu=>k548 hu
   k64 p0 a0 p1
  have k603:False :=
   let p0:=nn (fun hu=>k602 hu)
   let p1:=nn (fun hu=>k601 hu)
   k339 p0 p1
  exact k603
